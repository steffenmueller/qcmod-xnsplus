// Bases phase. Replaces the N=29 NodalOrder probe and the balancing stage.
// The balanced integral basis b_1..b_16 is supplied as a multiplication table
// (model/algebra.m), certified exactly by algebra_check.m. This body expresses
// it in powers of y and writes the record that efr_model_bases restores
// (curve_geometry/model_precompute.m, stage "balanced_bases"):
//   <W0,Winf,W0^-1,Winf^-1,W,compactQ>.
// W0^-1 is polynomial (coordinates of y^(i-1) in the basis). W0 is found by
// evaluation/interpolation modulo word-size primes and rational
// reconstruction, and is accepted only after W0^-1*W0=1 is checked exactly
// over Q[x]. No step depends on p-adic precision or on floating point.

cpu0:=Cputime(); wall0:=Realtime();
procedure BenchStart(name)
  printf "EF_BENCH stage=%o event=start\n",name;
end procedure;
procedure BenchEnd(name,tcpu,twall,notes)
  printf "EF_BENCH stage=%o event=end cpu=%o wall=%o\n",name,Cputime()-tcpu,Realtime()-twall;
  printf "G28_STAGE name=%o cpu=%o wall=%o total_cpu=%o mem_now_MB=%o mem_peak_MB=%o %o\n",
    name,Cputime()-tcpu,Realtime()-twall,Cputime()-cpu0,
    GetMemoryUsage() div 2^20,GetMaximumMemoryUsage() div 2^20,notes;
end procedure;
qb:=func<q | q eq 0 select 0 else Ilog2(Abs(Numerator(q)))+1+Ilog2(Denominator(q))+1>;
matstats:=function(W)
  tot:=0; mx:=0; md:=0; mdd:=0; nz:=0;
  for c in Eltseq(W) do
    if c eq 0 then continue; end if;
    nz+:=1; nu:=Numerator(c); de:=Denominator(c);
    md:=Max(md,Degree(nu)); mdd:=Max(mdd,Degree(de));
    for q in Coefficients(nu) cat Coefficients(de) do
      b:=qb(q); tot+:=b; mx:=Max(mx,b);
    end for;
  end for;
  return Sprintf("nonzero=%o total_bits=%o max_coeff_bits=%o max_num_deg=%o max_den_deg=%o",nz,tot,mx,md,mdd);
end function;

// Inverse of a polynomial matrix V over Q[x] whose determinant is a constant
// times a polynomial of degree nd: returns P (over Z[x]) and N (over Z[x], up
// to one common integer scale) with V^-1=P/N, or false. Not a proof: the
// caller must check V*P=N exactly.
G28PolynomialInverse:=function(V,extra:maxprimes:=2000)
  R:=BaseRing(V); n:=Nrows(V);
  vdeg:=Max([Degree(c):c in Eltseq(V)|c ne 0]);
  vden:=LCM([Denominator(c):c in &cat[Coefficients(e):e in Eltseq(V)|e ne 0]]);
  l:=2^59; npts:=0; nd:=-1; pd:=-1; modulus:=1; res:=[Integers()|]; used:=0; batch:=10;
  while used lt maxprimes do
    l:=PreviousPrime(l); if vden mod l eq 0 then continue; end if;
    k:=GF(l);
    coeffs:=Matrix(k,n^2,vdeg+1,&cat[[k!Coefficient(e,i):i in [0..vdeg]]:e in Eltseq(V)]);
    // First pass: a generous number of points fixes the degrees; afterwards
    // exactly as many points as needed are used.
    want:=npts eq 0 select extra else npts;
    xs:=[]; dets:=[]; invs:=[]; a:=0;
    while #xs lt want do
      pts:=[k!i:i in [a+1..a+want-#xs]]; a+:=#pts;
      vals:=coeffs*Matrix(k,vdeg+1,#pts,[[pt^i:pt in pts]:i in [0..vdeg]]);
      for s in [1..#pts] do
        A:=Matrix(k,n,n,[vals[t,s]:t in [1..n^2]]); d:=Determinant(A);
        if d eq 0 then continue; end if;
        Append(~xs,pts[s]); Append(~dets,d); Append(~invs,A^-1);
      end for;
    end while;
    m:=#xs;
    // rows: points; columns: n^2 entries of det*V^-1, then det.
    Y:=Matrix(k,m,n^2+1,[Eltseq(dets[s]*invs[s]) cat [dets[s]]:s in [1..m]]);
    C:=Matrix(k,m,m,[[xs[s]^i:i in [0..m-1]]:s in [1..m]])^-1*Y;
    top:=[Max([0] cat [i:i in [1..m]|C[i,j] ne 0]):j in [1..n^2+1]];
    if npts eq 0 then
      nd:=top[n^2+1]-1; pd:=Max(top)-1;
      if pd+8 gt m then return false,0,0,0; end if;
      npts:=pd+8;
      printf "G28_W0 degree_N=%o degree_P=%o points=%o\n",nd,pd,npts;
    elif top[n^2+1]-1 ne nd or Max(top)-1 ne pd then
      continue;  // unlucky prime
    end if;
    s:=C[nd+1,n^2+1]^-1;
    image:=[Integers()!(s*c):c in Eltseq(RowSubmatrix(C,1,pd+1))];  // row-major: (i-1)*(n^2+1)+j
    if used eq 0 then res:=image; modulus:=l;
    else
      u:=InverseMod(modulus,l);
      res:=[res[i]+modulus*(((image[i]-res[i])*u) mod l):i in [1..#res]];
      modulus*:=l;
    end if;
    used+:=1;
    if used mod batch ne 0 then continue; end if;
    // Common denominator by reconstruction of successive entries.
    Z:=Integers(modulus); den:=1; ok:=true; bound:=Isqrt(modulus div 8);
    for c in res do
      w:=Integers()!(Z!(den*c)); if 2*w gt modulus then w-:=modulus; end if;
      if Abs(w) lt bound then continue; end if;
      good,q:=RationalReconstruction(Z!(den*c));
      if not good then ok:=false; break; end if;
      den*:=Denominator(q);
      if den gt bound then ok:=false; break; end if;
    end for;
    if not ok then printf "G28_W0 primes=%o reconstructed=false\n",used; continue; end if;
    nums:=[]; mx:=0;
    for c in res do
      w:=Integers()!(Z!(den*c)); if 2*w gt modulus then w-:=modulus; end if;
      mx:=Max(mx,Abs(w)); Append(~nums,w);
    end for;
    // Require slack before handing the candidate to the exact check.
    if mx*2^64 gt modulus then printf "G28_W0 primes=%o slack=false\n",used; continue; end if;
    printf "G28_W0 primes=%o reconstructed=true denominator_bits=%o max_numerator_bits=%o\n",
      used,Ilog2(den)+1,Ilog2(mx)+1;
    w:=pd+1;
    P:=Matrix(R,n,n,[R![Rationals()!nums[(i-1)*(n^2+1)+j]:i in [1..w]]:j in [1..n^2]]);
    Nx:=R![Rationals()!nums[(i-1)*(n^2+1)+n^2+1]:i in [1..w]];
    return true,P,Nx,used;
  end while;
  return false,0,0,0;
end function;

g28_bases_done:=false;
try
  assert algebra_check_ok;   // set by algebra_check.m as its last statement
  K:=FieldOfFractions(Qx); n:=Degree(Q);
  BenchStart("compact_equation"); t:=Cputime(); w:=Realtime();
  fc:=efr_compact_equation(Q);
  assert Degree(LeadingCoefficient(fc)) eq 0;  // y is integral over Q[x]
  BenchEnd("compact_equation",t,w,Sprintf("leading=%o",LeadingCoefficient(fc)));

  BenchStart("powers_of_y"); t:=Cputime(); w:=Realtime();
  V:=ZeroMatrix(Qx,n,n); v:=Matrix(Qx,1,n,[Qx|1] cat [Qx|0:i in [2..n]]);
  for i in [1..n] do
    for k in [1..n] do V[i,k]:=v[1,k]; end for;
    v:=v*algMY;
  end for;
  // y^n reduces by Q (Cayley-Hamilton; rechecked on this row).
  assert v eq -&+[Coefficient(Q,j)*RowSubmatrix(V,j+1,1):j in [0..n-1]];
  BenchEnd("powers_of_y",t,w,matstats(ChangeRing(V,K)));

  BenchStart("modular_inverse"); t:=Cputime(); w:=Realtime();
  inv_ok,P,Nx,inv_primes:=G28PolynomialInverse(V,400);
  assert inv_ok;
  BenchEnd("modular_inverse",t,w,Sprintf("primes=%o degree_N=%o",inv_primes,Degree(Nx)));

  BenchStart("exact_inverse_certificate"); t:=Cputime(); w:=Realtime();
  assert Nx ne 0 and V*P eq ScalarMatrix(Qx,n,Nx);
  // The finite denominators are the node factor of disc_y(Q) only.
  nodefactor:=[a[1]:a in algsf|a[2] eq 2]; assert #nodefactor eq 1;
  assert Nx/LeadingCoefficient(Nx) eq nodefactor[1]/LeadingCoefficient(nodefactor[1]);
  BenchEnd("exact_inverse_certificate",t,w,"");

  BenchStart("bases"); t:=Cputime(); w:=Realtime();
  W0:=Matrix(K,n,n,[(K!c)/(K!Nx):c in Eltseq(P)]); delete P;
  W0inv:=ChangeRing(V,K);
  assert Eltseq(W0[1]) eq [K!1] cat [K!0:i in [2..n]];
  Wdiag:=DiagonalMatrix(K,[K.1^-a:a in AlgebraPoles]);
  Wdiaginv:=DiagonalMatrix(K,[K.1^a:a in AlgebraPoles]);
  Winf:=Wdiag*W0; Winfinv:=W0inv*Wdiaginv;
  BenchEnd("bases",t,w,"");
  printf "G28_BASES W0: %o\n",matstats(W0);
  printf "G28_BASES W0^-1: %o\n",matstats(W0inv);

  BenchStart("integrality_at_p"); t:=Cputime(); w:=Realtime();
  integral:=&and[GaussValuation(c,pp) ge 0:c in Eltseq(W0) cat Eltseq(W0inv) cat Eltseq(Winf) cat Eltseq(Winfinv)];
  printf "G28_INTEGRAL_AT_P p=%o integral=%o method=certified-algebra\n",pp,integral;
  assert integral;
  BenchEnd("integrality_at_p",t,w,"");

  assert #CheckpointPrefix gt 0;
  BenchStart("write_balanced_bases"); t:=Cputime(); w:=Realtime();
  g28_context:=<"qcmod-v2-model-v2",Q,pp,true,true>;
  efr_prepare_write(CheckpointPrefix cat "_model","balanced_bases",g28_context,
    <W0,Winf,W0inv,Winfinv,Wdiag,fc>);
  bal_ok,bal:=efr_prepare_read(CheckpointPrefix cat "_model","balanced_bases",g28_context);
  assert bal_ok and #bal eq 6;
  assert bal[1] eq W0 and bal[2] eq Winf and bal[3] eq W0inv and bal[4] eq Winfinv;
  assert bal[5] eq Wdiag and bal[6] eq fc;
  delete bal;
  print "G28_BALANCED_CHECKPOINT_PASS";
  BenchEnd("write_balanced_bases",t,w,"readback=exact");
  printf "G28_BASES_DONE total_cpu=%o total_wall=%o mem_peak_MB=%o\n",
    Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20;
  g28_bases_done:=true;
catch e
  printf "G28_BASES_ERROR total_cpu=%o total_wall=%o mem_peak_MB=%o\n%o\n",
    Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20,e`Object;
end try;
