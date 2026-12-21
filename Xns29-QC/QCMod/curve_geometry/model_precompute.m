/* Model-dependent preparation, with no curve tables or saved input bases.

   The public driver needs the monic equation Q and the prime p, just as QCMod
   does. The fast normalization is an optional certified construction; general
   singularities use Magma's MaximalOrderFinite. Basis changes are accepted only
   when they preserve both integral orders and are integral at p.
*/
load "curve_geometry/nodal_order.m";
load "curve_geometry/fast_jordan.m";

efr_compact_equation := function(Q)
  R:=BaseRing(Parent(Q)); S:=Parent(Q); n:=Degree(Q);
  assert LeadingCoefficient(Q) eq 1;
  entries:=[R|Coefficient(Q,j):j in [0..n-2]|Coefficient(Q,j) ne 0];
  L:=R!1;
  if #entries gt 0 then
    common:=GCD(entries);
    for pair in Factorization(common) do
      h:=pair[1];
      exponent:=Minimum([Valuation(Coefficient(Q,j),h) div (n-1-j):
        j in [0..n-2]|Coefficient(Q,j) ne 0]);
      L*:=h^exponent;
    end for;
  end if;
  // A primitive integer leading coefficient avoids gratuitous denominators.
  L*:=LCM([Denominator(c):c in Coefficients(L)]);
  L/:=GCD([Integers()!c:c in Coefficients(L)]);
  f:=S![ExactQuotient(Coefficient(Q,j),L^(n-1-j)):j in [0..n-1]]+L*S.1^n;
  assert Q eq S![Coefficient(f,j)*L^(n-1-j):j in [0..n-1]]+S.1^n;
  total_f:=Maximum([Degree(Coefficient(f,j))+j:j in [0..n]|Coefficient(f,j) ne 0]);
  total_Q:=Maximum([Degree(Coefficient(Q,j))+j:j in [0..n]|Coefficient(Q,j) ne 0]);
  return total_f lt total_Q select f else Q;
end function;

efr_polynomial_product := function(A,B)
  // Clear denominators by row on the left and column on the right. A single
  // global denominator can be orders of magnitude larger than any entry.
  R:=BaseRing(A); Zt:=PolynomialRing(Integers());
  da:=[LCM([Denominator(q):q in &cat[Coefficients(c):c in Eltseq(A[i])]]):i in [1..Nrows(A)]];
  db:=[LCM([Denominator(q):q in &cat[Coefficients(B[i,j]):i in [1..Nrows(B)]]]):j in [1..Ncols(B)]];
  AZ:=Matrix(Zt,Nrows(A),Ncols(A),[Zt!(da[i]*A[i,j]):j in [1..Ncols(A)],i in [1..Nrows(A)]]);
  BZ:=Matrix(Zt,Nrows(B),Ncols(B),[Zt!(db[j]*B[i,j]):j in [1..Ncols(B)],i in [1..Nrows(B)]]);
  C:=AZ*BZ;
  return Matrix(R,Nrows(C),Ncols(C),[R!C[i,j]/(da[i]*db[j]):j in [1..Ncols(C)],i in [1..Nrows(C)]]);
end function;

efr_polynomial_inverse_certificate := function(A,B : profile:=false)
  // Deterministic certificate for A*B=I over Q[x]. After denominator clearing,
  // the coefficient bound below is rigorous. Congruences whose product exceeds
  // twice that bound prove equality over Z; this is not a probabilistic check.
  n:=Nrows(A);assert Ncols(A) eq n and Nrows(B) eq n and Ncols(B) eq n;
  Zt:=PolynomialRing(Integers());
  da:=[LCM([Denominator(q):q in &cat[Coefficients(c):c in Eltseq(A[i])]]):i in [1..n]];
  db:=[LCM([Denominator(q):q in &cat[Coefficients(B[i,j]):i in [1..n]]]):j in [1..n]];
  AZ:=Matrix(Zt,n,n,[Zt!(da[i]*A[i,j]):j in [1..n],i in [1..n]]);
  BZ:=Matrix(Zt,n,n,[Zt!(db[j]*B[i,j]):j in [1..n],i in [1..n]]);
  // Entrywise convolution bounds: |coeff(a*b)| <= min(||a||1 ||b||inf,
  // ||a||inf ||b||1). Summing over the matrix inner index is rigorous.
  norm1:=func<f|&+[Integers()|Abs(c):c in Coefficients(f)]>;
  norminf:=func<f|Maximum([Integers()|0] cat [Abs(c):c in Coefficients(f)])>;
  aa:=[[norm1(AZ[i,k]),norminf(AZ[i,k])]:k in [1..n],i in [1..n]];
  bb:=[[norm1(BZ[k,j]),norminf(BZ[k,j])]:j in [1..n],k in [1..n]];
  bound:=Maximum([&+[Minimum(aa[(i-1)*n+k][1]*bb[(k-1)*n+j][2],
    aa[(i-1)*n+k][2]*bb[(k-1)*n+j][1]):k in [1..n]]
    +(i eq j select da[i]*db[i] else 0):j in [1..n],i in [1..n]]);
  // Kronecker evaluation is also a deterministic zero certificate: if every
  // coefficient of F has absolute value < B/2, F(B)=0 implies F=0 by
  // successive reduction modulo B. Large-integer multiplication replaces
  // hundreds of repeated modular polynomial matrix multiplications.
  bits:=1;while 2^bits le 2*bound do bits+:=1;end while;
  degree:=Maximum([Degree(c):c in Eltseq(AZ)])+Maximum([Degree(c):c in Eltseq(BZ)]);
  if bits*Maximum(1,degree) le 4000000 then
    started:=coho_profile_start("basis_inverse_certificate_kronecker",profile);
    base:=2^bits;
    AE:=Matrix(Integers(),n,n,[Evaluate(c,base):c in Eltseq(AZ)]);
    BE:=Matrix(Integers(),n,n,[Evaluate(c,base):c in Eltseq(BZ)]);
    valid:=AE*BE eq DiagonalMatrix(Integers(),[da[i]*db[i]:i in [1..n]]);
    coho_profile_end("basis_inverse_certificate_kronecker",started,profile);
    if profile then printf "EFR_POLYNOMIAL_INVERSE certified=%o method=kronecker bits=%o degree=%o\n",valid,bits,degree;end if;
    return valid;
  end if;
  modulus:=Integers()!1;q:=8388593;count:=0;
  while modulus le 2*bound do
    F:=GF(q);Ft:=PolynomialRing(F);
    target:=DiagonalMatrix(Ft,[Ft!(F!(da[i]*db[i])):i in [1..n]]);
    if ChangeRing(AZ,Ft)*ChangeRing(BZ,Ft) ne target then return false;end if;
    modulus*:=q;q:=NextPrime(q);count+:=1;
  end while;
  if profile then printf "EFR_POLYNOMIAL_INVERSE certified=true primes=%o\n",count;end if;
  return true;
end function;

/* v15: certified multimodular kernel for the balancing loop (review item B1).
   Nullspace over Q of the n x n leading-coefficient matrix was 52-73% of
   every genus-24 balancing step. The kernel is computed modulo 62-bit primes
   and reconstructed by CRT and rational reconstruction. It is returned only
   after three exact checks:
     (i)   C is in reduced row echelon form, so its k rows are independent;
     (ii)  C*LM = 0 over Q, so rowspace(C) lies in ker(LM);
     (iii) every prime used has rank_q(Z) = n-k for the column-scaled integer
           matrix Z, so rank_Q(LM) >= n-k and dim ker(LM) <= k.
   Hence rowspace(C) = ker(LM). The RREF basis of a subspace is unique and
   Magma stores subspace bases echelonized, so C = BasisMatrix(Nullspace(LM))
   and the balancing path is unchanged. A wrong reconstruction can only fail
   (ii); more primes are then used. An unlucky prime (larger kernel or later
   pivots) is discarded. The caller predicts the prime count from the previous
   step's reconstruction size (5/4 of it); a failed check doubles the count,
   and past max_primes the native Nullspace is used. */
V15CRTTree := function(residues,moduli)
  // Product-tree CRT of equal-length integer sequences (Magma's CRT on a
  // long list is quadratic). Residues stay in [0,modulus).
  R:=residues; Mo:=moduli;
  while #Mo gt 1 do
    R2:=[]; M2:=[];
    for l in [1..#Mo div 2] do
      m1:=Mo[2*l-1]; m2:=Mo[2*l]; inv:=InverseMod(m1 mod m2,m2);
      r1:=R[2*l-1]; r2:=R[2*l];
      Append(~R2,[r1[t]+m1*(((r2[t]-r1[t])*inv) mod m2):t in [1..#r1]]);
      Append(~M2,m1*m2);
    end for;
    if IsOdd(#Mo) then Append(~R2,R[#Mo]); Append(~M2,Mo[#Mo]); end if;
    R:=R2; Mo:=M2;
  end while;
  return R[1],Mo[1];
end function;

V15LexLess := function(a,b)
  for i in [1..Minimum(#a,#b)] do
    if a[i] lt b[i] then return true; end if;
    if a[i] gt b[i] then return false; end if;
  end for;
  return #a lt #b;
end function;

V15IsRREF := function(C)
  // Structural check, independent of EchelonForm.
  k:=Nrows(C); pivots:=[Depth(C[i]):i in [1..k]];
  for i in [1..k] do
    if pivots[i] eq 0 then return false; end if;
    if i gt 1 and pivots[i] le pivots[i-1] then return false; end if;
    if C[i,pivots[i]] ne 1 then return false; end if;
    for l in [1..k] do
      if l ne i and C[l,pivots[i]] ne 0 then return false; end if;
    end for;
  end for;
  return true;
end function;

V15LeftKernelRREF := function(LM,primes : target:=64,max_primes:=131072)
  // RREF basis of {v : v*LM = 0}. Returns the basis, the auxiliary prime
  // list (extended in place across calls), and <primes used, attempts,
  // reconstruction bits, native fallback> for the next prediction.
  n:=Nrows(LM);
  Z:=efr_integer_columns(LM); // column scaling preserves the left kernel
  k:=-1; pivots:=[]; free:=[]; used:=[]; residues:=[]; index:=0; attempts:=0;
  target:=Minimum(max_primes,Maximum(1,target));
  while true do
    while #used lt target do
      index+:=1;
      if index gt #primes then
        Append(~primes,PreviousPrime(#primes eq 0 select 2^62 else primes[#primes]));
      end if;
      q:=primes[index];
      E:=EchelonForm(BasisMatrix(Nullspace(ChangeRing(Z,GF(q)))));
      kk:=Nrows(E);
      if kk eq 0 then
        // rank_q(Z) = n implies rank_Q(LM) = n: the kernel is trivial.
        return ZeroMatrix(Rationals(),0,n),primes,<index,attempts,0,false>;
      end if;
      pv:=[Depth(E[i]):i in [1..kk]];
      if k eq -1 or kk lt k or (kk eq k and V15LexLess(pv,pivots)) then
        k:=kk; pivots:=pv; used:=[]; residues:=[];
        free:=[];
        for i in [1..k] do
          for j in [pivots[i]+1..n] do
            if j notin pivots then Append(~free,<i,j>); end if;
          end for;
        end for;
      elif kk gt k or pv ne pivots then
        continue; // unlucky prime
      end if;
      Append(~used,q); Append(~residues,[Integers()|E[f[1],f[2]]:f in free]);
    end while;
    attempts+:=1;
    C:=ZeroMatrix(Rationals(),k,n);
    for i in [1..k] do C[i,pivots[i]]:=1; end for;
    ok:=true; bits:=0;
    if #free gt 0 then
      values,modulus:=V15CRTTree(residues,used);
      Zm:=Integers(modulus);
      for t in [1..#free] do
        good,value:=RationalReconstruction(Zm!values[t]);
        if not good then ok:=false; break; end if;
        C[free[t][1],free[t][2]]:=value;
        if value ne 0 then
          bits:=Maximum(bits,2+2*Maximum(Ilog2(Abs(Numerator(value))),Ilog2(Denominator(value))));
        end if;
      end for;
    end if;
    if ok and V15IsRREF(C) and IsZero(C*LM) then
      return C,primes,<index,attempts,bits,false>;
    end if;
    if #used ge max_primes then
      // Performance fallback only: the native kernel is the v14 computation.
      return BasisMatrix(Nullspace(LM)),primes,<index,attempts,0,true>;
    end if;
    target:=Minimum(max_primes,2*#used); // too few primes: double
  end while;
end function;

V15PSaturatedRows := function(CL,selected,p)
  // v15 (review item A2): choose rows of CL, in LLL order, whose constant
  // blocks on the selected rows form a Z_(p)-basis of the Z_(p)-span of all
  // such blocks. By Nakayama this is a basis exactly when the coordinates
  // are independent mod p, and then v_p(det P) is the least value over all
  // choices: minus the p-saturation index of the window in that block.
  s:=#selected; N:=Nrows(CL);
  P:=Matrix(Rationals(),N,s,[Rationals()!CL[i,selected[j]]:j in [1..s],i in [1..N]]);
  D:=LCM([Integers()|Denominator(c):c in Eltseq(P)]);
  G:=Matrix(Integers(),N,s,[Integers()!(D*c):c in Eltseq(P)]);
  H:=RowSubmatrix(HermiteForm(G),[1..s]);
  X:=ChangeRing(G,Rationals())*ChangeRing(H,Rationals())^-1;
  assert &and[Denominator(c) eq 1:c in Eltseq(X)];
  Xp:=Matrix(GF(p),N,s,[GF(p)!Integers()!c:c in Eltseq(X)]);
  chosen:=[]; S:=ZeroMatrix(GF(p),0,s);
  for i in [1..N] do
    T:=VerticalJoin(S,RowSubmatrix(Xp,[i]));
    if Rank(T) gt Nrows(S) then Append(~chosen,i); S:=T; end if;
    if #chosen eq s then break; end if;
  end for;
  assert #chosen eq s;
  return chosen;
end function;

efr_reduce_basis_heights := function(M,p,poles,den_degree : profile:=false,
    defect:=0,p_saturate:=false,test_skip_saturation:=false)
  // LLL on successive pole filtrations, allowing lower-pole polynomial terms.
  // Saturation removes artificial integer content before lattice reduction.
  // v15: defect is e = v_p(det) of the transformation so far and is
  // returned updated. p_saturate is set only when e <> 0 and W0 is
  // p-unimodular, i.e. only when v14 would certainly fall back. Then rows are
  // chosen by p-saturation and U is accepted when v_p(det U) <= 0. Since
  // det U = det P for the constant block P, this is "the defect does not
  // increase". Otherwise the v14 choice and test run unchanged; there every
  // accepted U is p-unimodular, so e is unchanged.
  // v15: test_skip_saturation is a test hook only: it also skips each
  // p-saturated U with v_p(det U) < 0, so the defect is not lowered.
  R:=BaseRing(M); x:=R.1; K:=FieldOfFractions(R); n:=Nrows(M);
  Uall:=IdentityMatrix(R,n);Uallinv:=Uall;
  levels:=Sort(Setseq(Seqset(poles)));
  for m in levels do
    selected:=[i:i in [2..n]|poles[i] eq m];
    if #selected eq 0 then continue; end if;
    inds:=[i:i in [1..n]|poles[i] le m];
    // v15: timers only (review item B3); they do not change any value.
    timer:=coho_profile_start(Sprintf("v15_basis_height_window_pole%o",m),profile);
    C:=Matrix(R,[Eltseq(x^j*IdentityMatrix(R,n)[i]):j in [0..m-poles[i]],i in inds]);
    B:=efr_polynomial_product(C,M); degree:=den_degree+m;
    V:=Matrix(Rationals(),[[Coefficient(c,j):j in [0..degree],c in Eltseq(B[i])]:i in [1..Nrows(B)]]);
    coho_profile_end(Sprintf("v15_basis_height_window_pole%o",m),timer,profile);
    timer:=coho_profile_start(Sprintf("basis_height_lattice_pole%o",m),profile);
    VL:=efr_short_lattice(V:profile:=profile,label:=Sprintf("basis_pole%o",m));
    coho_profile_end(Sprintf("basis_height_lattice_pole%o",m),timer,profile);
    timer:=coho_profile_start(Sprintf("v15_basis_height_coordinates_pole%o",m),profile);
    TL:=efr_row_coordinates(ChangeRing(VL,Rationals()),V);
    CL:=ChangeRing(TL,R)*C;
    coho_profile_end(Sprintf("v15_basis_height_coordinates_pole%o",m),timer,profile);
    timer:=coho_profile_start(Sprintf("v15_basis_height_selection_pole%o",m),profile);
    saturating:=p_saturate and defect ne 0;
    if saturating then
      chosen:=V15PSaturatedRows(CL,selected,p);
    else
      P:=ZeroMatrix(Rationals(),0,#selected); chosen:=[];
      for i in [1..Nrows(CL)] do
        vv:=Vector(Rationals(),[Rationals()!CL[i,j]:j in selected]);
        if Rank(VerticalJoin(P,Matrix([vv]))) gt Nrows(P) then
          Append(~chosen,i);P:=VerticalJoin(P,Matrix([vv]));
        end if;
        if #chosen eq #selected then break;end if;
      end for;
    end if;
    coho_profile_end(Sprintf("v15_basis_height_selection_pole%o",m),timer,profile);
    assert #chosen eq #selected;
    U:=IdentityMatrix(R,n);
    for i in [1..#selected],j in [1..n] do U[selected[i],j]:=CL[chosen[i],j];end for;
    timer:=coho_profile_start(Sprintf("v15_basis_height_inverse_pole%o",m),profile);
    Ui:=Matrix(K,U)^-1;
    coho_profile_end(Sprintf("v15_basis_height_inverse_pole%o",m),timer,profile);
    assert &and[Degree(Denominator(c)) eq 0:c in Eltseq(Ui)];
    if saturating then
      // U is the identity outside the selected rows, so det U = det P.
      dp:=Valuation(Determinant(Matrix(Rationals(),#selected,#selected,
        [Rationals()!CL[chosen[i],selected[j]]:j in [1..#selected],i in [1..#selected]])),p);
      if profile then printf "V15_HEIGHT_REDUCTION pole=%o p_saturated=true vp_det=%o defect=%o\n",m,dp,defect+dp;end if;
      if dp gt 0 then
        printf "EFR_HEIGHT_REDUCTION pole=%o skipped=defect_increase\n",m;
        continue;
      end if;
      if test_skip_saturation and dp lt 0 then
        // v15: test hook (see above); never set in production.
        printf "EFR_HEIGHT_REDUCTION pole=%o skipped=test_skip_saturation\n",m;
        continue;
      end if;
      defect+:=dp;
    elif not &and[GaussValuation(c,p) ge 0:c in Eltseq(U) cat Eltseq(Ui)] then
      printf "EFR_HEIGHT_REDUCTION pole=%o skipped=nonintegral_change_at_p\n",m;
      continue;
    end if;
    timer:=coho_profile_start(Sprintf("v15_basis_height_products_pole%o",m),profile);
    M:=efr_polynomial_product(U,M);Uall:=efr_polynomial_product(U,Uall);
    Uallinv:=efr_polynomial_product(Uallinv,Matrix(R,Ui));
    coho_profile_end(Sprintf("v15_basis_height_products_pole%o",m),timer,profile);
  end for;
  return M,Uall,Uallinv,defect;
end function;

efr_balance_bases := function(W0,Winf,p : reduce_heights:=true,profile:=false,
    W0inv:=0,Winfinv:=0,multimodular_kernel:=true,repair_defect:=true,unit_pivot_retry:=true,
    test_skip_saturation:=false)
  K:=BaseRing(W0); R<x>:=PolynomialRing(Rationals()); n:=Nrows(W0);
  // v15: reuse inverses already computed by the caller (same exact values).
  timer:=coho_profile_start("v15_balance_inverses",profile);
  oldinv:=W0inv cmpeq 0 select W0^-1 else W0inv;
  oldinfinv:=Winfinv cmpeq 0 select Winf^-1 else Winfinv;
  coho_profile_end("v15_balance_inverses",timer,profile);
  timer:=coho_profile_start("basis_balance_elimination",profile);
  A:=W0*oldinfinv; den:=LCM([Denominator(c):c in Eltseq(A)]);
  assert #Terms(den) eq 1;
  M:=Matrix(R,A*den); TP:=IdentityMatrix(R,n); TIP:=TP; count:=0;
  ds:=[Maximum([Degree(c):c in Eltseq(M[i])]):i in [1..n]];
  LM:=Matrix(Rationals(),n,n,[Coefficient(M[i,j],ds[i]):j in [1..n],i in [1..n]]);
  /* v15 (review item A): e = v_p(det TP) is tracked exactly. Each step
     multiplies det TP by scale*v[pivot], and a height reduction by det U.
     If W0 is in GL_n(O), O the Gauss-valuation ring at p, then V0 = TP*W0 is
     in GL_n(O) only if e = 0, so for e <> 0 the p-integrality assertion
     below must fail and v14 falls back. Only in that case does v15 change
     anything: a p-saturated height reduction, then one rerun from the first
     step where the pivot rule passed over a p-unit candidate, preferring
     p-unit pivots, then an early fallback. v15: runs that certify in v14
     (there e = 0, or W0 is not p-unimodular) may still take a snapshot,
     when a p-unit pivot was passed over, but never use it; they make the
     same pivot choices and return identical bases. repair_defect:=false and
     multimodular_kernel:=false give exactly the v14 computation.
     test_skip_saturation is a test hook for the rerun path (first pass
     only; see efr_reduce_basis_heights). */
  e:=0; unit_rule:=false; have_snapshot:=false; snapshot:=0; w0_unimodular:=-1;
  primes:=[Integers()|]; kernel_target:=64; kernel_primes:=0;
  // M = TP*Minitial throughout, so a snapshot needs only TP and TIP; the
  // large M is rebuilt on the (rare) rerun. Minitial is the small input.
  // v15: both are released as soon as no rerun can follow.
  if repair_defect and unit_pivot_retry then Minitial:=M; end if;
  while true do
   while true do
    step_timer:=coho_profile_start(Sprintf("v9_balance_step_%o",count+1),profile);
    if multimodular_kernel then
      // v15 (B1): certified multimodular kernel, equal to Basis(Nullspace(LM)).
      kernel,primes,info:=V15LeftKernelRREF(LM,primes:target:=kernel_target);
      kernel_primes:=info[1];
      if info[3] gt 0 then kernel_target:=Ceiling((5*info[3] div 4+256)/61); end if;
      if profile and info[4] then printf "V15_KERNEL step=%o fallback=native\n",count+1;end if;
    else
      kernel:=BasisMatrix(Nullspace(LM));
    end if;
    if Nrows(kernel) eq 0 then
      coho_profile_end(Sprintf("v9_balance_step_%o",count+1),step_timer,profile);break;
    end if;
    v:=kernel[1];v*:=LCM([Denominator(c):c in Eltseq(v)]);
    ids:=[i:i in [1..n]|v[i] ne 0];mx:=Maximum([ds[i]:i in ids]);
    candidates:=[i:i in ids|ds[i] eq mx];pivot:=candidates[1];
    vpivot:=Valuation(v[pivot],p);
    if repair_defect and unit_pivot_retry and vpivot gt 0 then
      units:=[i:i in candidates|Valuation(v[i],p) eq 0];
      if #units gt 0 then
        if unit_rule then
          pivot:=units[1];vpivot:=0;
        elif not have_snapshot then
          // First step where a p-unit pivot was available but not taken.
          have_snapshot:=true;snapshot:=<TP,TIP,ds,count,e,kernel_target>;
        end if;
      end if;
    end if;
    row:=&+[v[i]*x^(mx-ds[i])*M[i]:i in ids];
    vals:=&cat[Coefficients(c):c in Eltseq(row)];
    denominator:=LCM([Denominator(c):c in vals]);
    content:=GCD([Integers()!(c*denominator):c in vals]);
    scale:=denominator/content;
    e+:=Valuation(scale,p)+vpivot;
    tr:=&+[v[i]*x^(mx-ds[i])*TP[i]:i in ids];
    for j in [1..n] do M[pivot,j]:=scale*row[j];TP[pivot,j]:=scale*tr[j];end for;
    column:=[TIP[j,pivot]:j in [1..n]];
    for i in ids do
      if i ne pivot then
        for j in [1..n] do TIP[j,i]-:=(v[i]/v[pivot])*x^(mx-ds[i])*column[j];end for;
      end if;
    end for;
    for j in [1..n] do TIP[j,pivot]:=column[j]/(scale*v[pivot]);end for;
    // Only the pivot row changes. Reuse every other row's degree and
    // leading coefficient, with exactly the same pivot/nullspace policy.
    ds[pivot]:=Maximum([Degree(c):c in Eltseq(M[pivot])]);
    for j in [1..n] do LM[pivot,j]:=Coefficient(M[pivot,j],ds[pivot]);end for;
    count+:=1;
    coho_profile_end(Sprintf("v9_balance_step_%o",count),step_timer,profile);
    if profile and count mod 10 eq 0 then
      printf "EFR_BALANCE step=%o degree_sum=%o\n",count,&+ds;
      if multimodular_kernel then printf "V15_KERNEL step=%o primes=%o\n",count,kernel_primes;end if;
    end if;
   end while;
   poles:=[Maximum([Degree(c):c in Eltseq(M[i])])-Degree(den):i in [1..n]];
   assert Minimum(poles) eq 0;
   coho_profile_end("basis_balance_elimination",timer,profile);
   if repair_defect and e ne 0 and w0_unimodular cmpeq -1 then
     // Computed only when needed, so certifying runs do no extra work.
     w0_unimodular:=&and[GaussValuation(c,p) ge 0:c in Eltseq(W0) cat Eltseq(oldinv)];
   end if;
   repair:=repair_defect and e ne 0 and w0_unimodular cmpeq true;
   if profile and e ne 0 then
     printf "V15_BALANCE_DEFECT stage=elimination e=%o steps=%o unit_rule=%o w0_unimodular=%o\n",e,count,unit_rule,w0_unimodular;
   end if;
   if not (repair and have_snapshot and not unit_rule) then
     // v15: no rerun can follow; free the snapshot before the height reduction.
     snapshot:=0; Minitial:=0;
   end if;
   if reduce_heights then
     M,U,Ui,e:=efr_reduce_basis_heights(M,p,poles,Degree(den):profile:=profile,
       defect:=e,p_saturate:=repair,test_skip_saturation:=test_skip_saturation and not unit_rule);
     timer:=coho_profile_start("v15_basis_balance_transforms",profile);
     TP:=efr_polynomial_product(U,TP);
     TIP:=efr_polynomial_product(TIP,Ui);
     coho_profile_end("v15_basis_balance_transforms",timer,profile);
   end if;
   if not repair then break; end if;
   if profile then printf "V15_BALANCE_DEFECT stage=height_reduction e=%o unit_rule=%o\n",e,unit_rule;end if;
   if e eq 0 then snapshot:=0; Minitial:=0; break; end if; // v15: repaired
   if unit_rule or not have_snapshot then
     // e <> 0 and W0 in GL_n(O): the certificate below cannot pass.
     error Sprintf("V15 balance defect e=%o after height reduction (W0 p-unimodular, so V0 cannot be p-unimodular)",e);
   end if;
   unit_rule:=true;
   TP,TIP,ds,count,e,kernel_target:=Explode(snapshot);snapshot:=0;
   M:=efr_polynomial_product(TP,Minitial);
   Minitial:=0; // v15: unit_rule is set, so there is no further rerun
   assert ds eq [Maximum([Degree(c):c in Eltseq(M[i])]):i in [1..n]];
   LM:=Matrix(Rationals(),n,n,[Coefficient(M[i,j],ds[i]):j in [1..n],i in [1..n]]);
   if profile then printf "V15_BALANCE_RETRY rule=p_unit_pivot from_step=%o\n",count+1;end if;
   timer:=coho_profile_start("basis_balance_elimination",profile);
  end while;
  timer:=coho_profile_start("v15_basis_inverse_certificate",profile);
  certified:=efr_polynomial_inverse_certificate(TP,TIP:profile:=profile);
  coho_profile_end("v15_basis_inverse_certificate",timer,profile);
  assert certified;
  timer:=coho_profile_start("basis_balance_reconstruct",profile);
  d0:=LCM([Denominator(c):c in Eltseq(W0)]);
  di:=LCM([Denominator(c):c in Eltseq(oldinv)]);
  V0:=Matrix(K,efr_polynomial_product(TP,Matrix(R,d0*W0)))/d0;
  V0inv:=Matrix(K,efr_polynomial_product(Matrix(R,di*oldinv),TIP))/di;
  assert Eltseq(V0[1]) eq [K!1] cat [K!0:i in [2..n]];
  W:=DiagonalMatrix(K,[K.1^-a:a in poles]);
  Vinf:=W*V0; Vinfinv:=V0inv*W^-1;
  // Certify that the new infinity basis spans exactly the old order:
  // transition and inverse must be polynomial in 1/x.
  transition:=W*Matrix(K,M)/(K!den);
  // Reuse the tracked inverse instead of inverting the dense transition.
  dinf:=LCM([Denominator(c):c in Eltseq(Winf)]);
  div0:=LCM([Denominator(c):c in Eltseq(V0inv)]);
  inverse:=Matrix(K,efr_polynomial_product(Matrix(R,dinf*Winf),Matrix(R,div0*V0inv)))/(dinf*div0)*W^-1;
  assert &and[Degree(Denominator(Evaluate(c,1/K.1))) eq 0:c in Eltseq(transition) cat Eltseq(inverse)];
  assert &and[GaussValuation(c,p) ge 0:c in Eltseq(V0) cat Eltseq(V0inv) cat Eltseq(Vinf) cat Eltseq(Vinfinv)];
  coho_profile_end("basis_balance_reconstruct",timer,profile);
  if profile then printf "EFR_BALANCE certified=true poles=%o steps=%o\n",poles,count;end if;
  return V0,Vinf,V0inv,Vinfinv,W;
end function;

// Small, typed preparation checkpoints are optional. The equation, prime,
// options and schema are checked before reuse; a partial file is a cache miss.
efr_prepare_read := function(prefix,stage,context)
  if #prefix eq 0 then return false,0;end if;
  try
    file:=Open(prefix cat "_" cat stage cat ".bin","r");
    value:=ReadObject(file);delete file;
    if value[1] eq context then return true,value[2];end if;
  catch err
    if assigned file then delete file;end if;
  end try;
  return false,0;
end function;

// POSIX atomic publication: write a sibling first, then rename after close.
// Quote every character-sensitive path; never interpolate model text in a shell.
efr_shell_quote:=function(path)
  out:="'";
  for c in Eltseq(path) do
    out cat:=c eq "'" select "'\"'\"'" else c;
  end for;
  return out cat "'";
end function;
efr_atomic_write:=procedure(path,value)
  partial:=path cat ".partial";
  file:=Open(partial,"w");WriteObject(file,value);delete file;
  System("mv -f -- " cat efr_shell_quote(partial) cat " " cat efr_shell_quote(path));
end procedure;

// Magma can serialize each of these rings separately but cannot reliably
// deserialize their shared-parent graph in one heterogeneous tuple. Store
// fields as independent objects in one atomically renamed file instead.
procedure efr6_atomic_write_fields(path,values)
  partial:=path cat ".partial";
  file:=Open(partial,"w");
  WriteObject(file,<"QCMod-independent-fields-v1",#values>);
  for value in values do WriteObject(file,value);end for;
  delete file;
  System("mv -f -- " cat efr_shell_quote(partial) cat " " cat efr_shell_quote(path));
end procedure;

// v15: fields 1-15 are common to all versions. v6/v8 records end with the
// full basis (field 16); v15 records end with #basis and Hash(basis) (fields
// 16-17), the digest the v14 Hodge identity uses. The form itself (index and
// basis[index], fields 9-10) is still compared exactly in every version.
function QC_read_completed_form(path,setup,N,Nmax,index)
  file:=Open(path,"r");header:=ReadObject(file);
  assert Type(header) eq Tup and #header eq 2 and
    header[1] cmpeq "QCMod-independent-fields-v1" and header[2] in {16,17};
  values:=[* ReadObject(file):j in [1..header[2]] *];delete file;
  assert (#values eq 16 and values[1] in
    {"qcmod-v6-completed-form","qcmod-v8-completed-form"}) or
    (#values eq 17 and values[1] cmpeq "qcmod-v15-completed-form");
  assert values[2] eq setup`Q and values[3] eq setup`p;
  assert values[4] eq N and values[5] eq Nmax and values[6] eq setup`r;
  assert values[7] eq setup`W0 and values[8] eq setup`Winf;
  assert values[9] eq index and values[10] eq setup`basis[index];
  if #values eq 16 then
    assert values[16] eq setup`basis;
  else
    assert values[16] eq #setup`basis and values[17] eq Hash(setup`basis);
  end if;
  assert #Eltseq(values[11]) eq #setup`basis;
  d:=Degree(setup`Q);
  assert &and[#Eltseq(values[j]) eq d:j in [12..14]];
  // Only v6 dropped the images of the boundary forms 2g+1..#basis.
  assert #values[15] eq ((values[1] ne "qcmod-v6-completed-form" or index le 2*setup`g) select d else 0);
  return values;
end function;

efr_prepare_write := procedure(prefix,stage,context,value)
  if #prefix eq 0 then return;end if;
  timer:=coho_profile_start("checkpoint_prepare_" cat stage,true);
  efr_atomic_write(prefix cat "_" cat stage cat ".bin",<context,value>);
  coho_profile_end("checkpoint_prepare_" cat stage,timer,true);
end procedure;

efr_model_bases := function(Q,p : balance:=true,reduce_heights:=true,profile:=false,checkpoint_prefix:="",
    balance_repair:=true,multimodular_kernel:=true)
  context:=<"qcmod-v2-model-v2",Q,p,balance,reduce_heights>;
  // v15: balance_repair:=false is the v14 balancing (repair_defect and
  // unit_pivot_retry off). The two differ only where v14 fell back, and v14
  // saved no balanced bases there, so the default keeps the v14 context and
  // reuses v14 records; false gets its own context and never restores bases
  // that v15 repaired. multimodular_kernel changes no value (not in context).
  balanced_context:=balance_repair select context else
    <"qcmod-v2-model-v2",Q,p,balance,reduce_heights,"v15-balance-repair-false">;
  restored,value:=efr_prepare_read(checkpoint_prefix,"balanced_bases",balanced_context);
  if restored then
    if profile then print "EFR_PREPARATION restored=balanced_bases";end if;
    return Explode(value);
  end if;
  t:=Cputime();f:=efr_compact_equation(Q);L:=LeadingCoefficient(f);n:=Degree(f);
  R:=BaseRing(Parent(f));x:=R.1;
  restored,value:=efr_prepare_read(checkpoint_prefix,"raw_bases",context);
  // v15: 0 means "not yet inverted"; see the nodal branch below.
  W0inv:=0;Winfinv:=0;
  if restored then
    W0,Winf:=Explode(value);
    if profile then print "EFR_PREPARATION restored=raw_bases";end if;
  else
   try
    Wc,disc:=NodalOrder(f);K:=BaseRing(Wc);
    W0:=Wc*DiagonalMatrix(K,[(K!L)^(-j):j in [0..n-1]]);
    D:=Maximum([Degree(Coefficient(f,j))+j:j in [0..n]|Coefficient(f,j) ne 0]);
    finf:=Parent(f)![&+[R|Coefficient(Coefficient(f,j),i)*x^(D-i-j):i in [0..Degree(Coefficient(f,j))]]:j in [0..n]];
    Wi,disci:=NodalOrder(finf);
    Winf:=Evaluate(Wi,1/K.1)*DiagonalMatrix(K,[(1/(K.1*(K!L)))^j:j in [0..n-1]]);
    // v15: IntegralMatrixPair(W,p), with each inverse computed once and
    // reused by balancing and by the fallback (v14 inverted both twice).
    timer:=coho_profile_start("v15_orders_inverses",profile);
    W0inv:=W0^-1;Winfinv:=Winf^-1;
    coho_profile_end("v15_orders_inverses",timer,profile);
    timer:=coho_profile_start("v15_orders_integrality",profile);
    assert &and[GaussValuation(c,p) ge 0:c in Eltseq(W0)] and &and[GaussValuation(c,p) ge 0:c in Eltseq(W0inv)]
      and &and[GaussValuation(c,p) ge 0:c in Eltseq(Winf)] and &and[GaussValuation(c,p) ge 0:c in Eltseq(Winfinv)];
    coho_profile_end("v15_orders_integrality",timer,profile);
    if profile then printf "EFR_ORDERS method=nodal certified=true cpu=%o\n",Cputime(t);end if;
  catch err
    if profile then print "EFR_ORDERS method=Magma reason=nodal_certificate_unavailable";end if;
    W0:=mat_W0(Q);Winf:=mat_Winf(Q);W0inv:=0;Winfinv:=0;
   end try;
   efr_prepare_write(checkpoint_prefix,"raw_bases",context,<W0,Winf>);
  end if;
  if balance then
    try
      A,B,Ai,Bi,W:=efr_balance_bases(W0,Winf,p:reduce_heights:=reduce_heights,profile:=profile,
        W0inv:=W0inv,Winfinv:=Winfinv,multimodular_kernel:=multimodular_kernel,
        repair_defect:=balance_repair,unit_pivot_retry:=balance_repair);
      efr_prepare_write(checkpoint_prefix,"balanced_bases",balanced_context,<A,B,Ai,Bi,W,f>);
      return A,B,Ai,Bi,W,f;
    catch err
      if profile then print "EFR_BALANCE fallback=original_bases reason=balance_certificate_unavailable",err`Object;end if;
    end try;
  end if;
  // v15: reuse the inverses of the nodal branch when present (same values).
  Ai:=W0inv cmpeq 0 select W0^-1 else W0inv;
  Bi:=Winfinv cmpeq 0 select Winf^-1 else Winfinv;
  return W0,Winf,Ai,Bi,Winf*Ai,f;
end function;
