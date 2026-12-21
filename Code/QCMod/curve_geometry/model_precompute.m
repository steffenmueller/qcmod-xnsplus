/* Model-dependent preparation, with no curve tables or saved input bases.

   The public driver needs the monic equation Q and the prime p, just as QCMod
   does. The fast normalization is an optional certified construction; general
   singularities use Magma's MaximalOrderFinite. Basis changes are accepted only
   when they preserve both integral orders and are integral at p.
*/
load "nodal_order.m";
load "fast_jordan.m";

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

efr_reduce_basis_heights := function(M,p,poles,den_degree : profile:=false)
  // LLL on successive pole filtrations, allowing lower-pole polynomial terms.
  // Saturation removes artificial integer content before lattice reduction.
  R:=BaseRing(M); x:=R.1; K:=FieldOfFractions(R); n:=Nrows(M);
  Uall:=IdentityMatrix(R,n);Uallinv:=Uall;
  levels:=Sort(Setseq(Seqset(poles)));
  for m in levels do
    selected:=[i:i in [2..n]|poles[i] eq m];
    if #selected eq 0 then continue; end if;
    inds:=[i:i in [1..n]|poles[i] le m];
    C:=Matrix(R,[Eltseq(x^j*IdentityMatrix(R,n)[i]):j in [0..m-poles[i]],i in inds]);
    B:=efr_polynomial_product(C,M); degree:=den_degree+m;
    V:=Matrix(Rationals(),[[Coefficient(c,j):j in [0..degree],c in Eltseq(B[i])]:i in [1..Nrows(B)]]);
    timer:=coho_profile_start(Sprintf("basis_height_lattice_pole%o",m),profile);
    VL:=efr_short_lattice(V:profile:=profile,label:=Sprintf("basis_pole%o",m));
    coho_profile_end(Sprintf("basis_height_lattice_pole%o",m),timer,profile);
    TL:=efr_row_coordinates(ChangeRing(VL,Rationals()),V);
    CL:=ChangeRing(TL,R)*C;
    P:=ZeroMatrix(Rationals(),0,#selected); chosen:=[];
    for i in [1..Nrows(CL)] do
      vv:=Vector(Rationals(),[Rationals()!CL[i,j]:j in selected]);
      if Rank(VerticalJoin(P,Matrix([vv]))) gt Nrows(P) then
        Append(~chosen,i);P:=VerticalJoin(P,Matrix([vv]));
      end if;
      if #chosen eq #selected then break;end if;
    end for;
    assert #chosen eq #selected;
    U:=IdentityMatrix(R,n);
    for i in [1..#selected],j in [1..n] do U[selected[i],j]:=CL[chosen[i],j];end for;
    Ui:=Matrix(K,U)^-1;
    assert &and[Degree(Denominator(c)) eq 0:c in Eltseq(Ui)];
    if not &and[GaussValuation(c,p) ge 0:c in Eltseq(U) cat Eltseq(Ui)] then
      printf "EFR_HEIGHT_REDUCTION pole=%o skipped=nonintegral_change_at_p\n",m;
      continue;
    end if;
    M:=efr_polynomial_product(U,M);Uall:=efr_polynomial_product(U,Uall);
    Uallinv:=efr_polynomial_product(Uallinv,Matrix(R,Ui));
  end for;
  return M,Uall,Uallinv;
end function;

efr_balance_bases := function(W0,Winf,p : reduce_heights:=true,profile:=false)
  K:=BaseRing(W0); R<x>:=PolynomialRing(Rationals()); n:=Nrows(W0);
  oldinv:=W0^-1;oldinfinv:=Winf^-1;
  timer:=coho_profile_start("basis_balance_elimination",profile);
  A:=W0*oldinfinv; den:=LCM([Denominator(c):c in Eltseq(A)]);
  assert #Terms(den) eq 1;
  M:=Matrix(R,A*den); TP:=IdentityMatrix(R,n); TIP:=TP; count:=0;
  ds:=[Maximum([Degree(c):c in Eltseq(M[i])]):i in [1..n]];
  LM:=Matrix(Rationals(),n,n,[Coefficient(M[i,j],ds[i]):j in [1..n],i in [1..n]]);
  while true do
    step_timer:=coho_profile_start(Sprintf("v9_balance_step_%o",count+1),profile);
    NN:=Nullspace(LM);
    if Dimension(NN) eq 0 then
      coho_profile_end(Sprintf("v9_balance_step_%o",count+1),step_timer,profile);break;
    end if;
    v:=Basis(NN)[1];v*:=LCM([Denominator(c):c in Eltseq(v)]);
    ids:=[i:i in [1..n]|v[i] ne 0];mx:=Maximum([ds[i]:i in ids]);pivot:=[i:i in ids|ds[i] eq mx][1];
    row:=&+[v[i]*x^(mx-ds[i])*M[i]:i in ids];
    vals:=&cat[Coefficients(c):c in Eltseq(row)];
    denominator:=LCM([Denominator(c):c in vals]);
    content:=GCD([Integers()!(c*denominator):c in vals]);
    scale:=denominator/content;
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
    if profile and count mod 10 eq 0 then printf "EFR_BALANCE step=%o degree_sum=%o\n",count,&+ds;end if;
  end while;
  poles:=[Maximum([Degree(c):c in Eltseq(M[i])])-Degree(den):i in [1..n]];
  assert Minimum(poles) eq 0;
  coho_profile_end("basis_balance_elimination",timer,profile);
  if reduce_heights then
    M,U,Ui:=efr_reduce_basis_heights(M,p,poles,Degree(den):profile:=profile);
    TP:=efr_polynomial_product(U,TP);
    TIP:=efr_polynomial_product(TIP,Ui);
  end if;
  assert efr_polynomial_inverse_certificate(TP,TIP:profile:=profile);
  timer:=coho_profile_start("basis_balance_reconstruct",profile);
  try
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
  catch profile_error
    if profile then
      printf "EF_PROFILE stage=basis_balance_reconstruct event=end cpu=%o wall=%o outcome=error_rethrow\n",
        Cputime()-timer[1],Realtime()-timer[2];
    end if;
    error profile_error`Object;
  end try;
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

function QC_read_completed_form(path,setup,N,Nmax,index)
  file:=Open(path,"r");header:=ReadObject(file);
  assert header eq <"QCMod-independent-fields-v1",16>;
  values:=[* ReadObject(file):j in [1..16] *];delete file;
  assert values[1] in {"qcmod-v6-completed-form","qcmod-v8-completed-form"};
  assert values[2] eq setup`Q and values[3] eq setup`p;
  assert values[4] eq N and values[5] eq Nmax and values[6] eq setup`r;
  assert values[7] eq setup`W0 and values[8] eq setup`Winf;
  assert values[9] eq index and values[10] eq setup`basis[index];
  assert values[16] eq setup`basis;
  assert #Eltseq(values[11]) eq #setup`basis;
  d:=Degree(setup`Q);
  assert &and[#Eltseq(values[j]) eq d:j in [12..14]];
  assert #values[15] eq ((values[1] eq "qcmod-v8-completed-form" or index le 2*setup`g) select d else 0);
  return values;
end function;

efr_prepare_write := procedure(prefix,stage,context,value)
  if #prefix eq 0 then return;end if;
  timer:=coho_profile_start("checkpoint_prepare_" cat stage,true);
  efr_atomic_write(prefix cat "_" cat stage cat ".bin",<context,value>);
  coho_profile_end("checkpoint_prepare_" cat stage,timer,true);
end procedure;

efr_model_bases := function(Q,p : balance:=true,reduce_heights:=true,profile:=false,checkpoint_prefix:="")
  context:=<"qcmod-v2-model-v2",Q,p,balance,reduce_heights>;
  restored,value:=efr_prepare_read(checkpoint_prefix,"balanced_bases",context);
  if restored then
    if profile then print "EFR_PREPARATION restored=balanced_bases";end if;
    return Explode(value);
  end if;
  t:=Cputime();f:=efr_compact_equation(Q);L:=LeadingCoefficient(f);n:=Degree(f);
  R:=BaseRing(Parent(f));x:=R.1;
  restored,value:=efr_prepare_read(checkpoint_prefix,"raw_bases",context);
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
    assert IntegralMatrixPair(W0,p) and IntegralMatrixPair(Winf,p);
    if profile then printf "EFR_ORDERS method=nodal certified=true cpu=%o\n",Cputime(t);end if;
  catch err
    if profile then print "EFR_ORDERS method=Magma reason=nodal_certificate_unavailable";end if;
    W0:=mat_W0(Q);Winf:=mat_Winf(Q);
   end try;
   efr_prepare_write(checkpoint_prefix,"raw_bases",context,<W0,Winf>);
  end if;
  if balance then
    try
      A,B,Ai,Bi,W:=efr_balance_bases(W0,Winf,p:reduce_heights:=reduce_heights,profile:=profile);
      efr_prepare_write(checkpoint_prefix,"balanced_bases",context,<A,B,Ai,Bi,W,f>);
      return A,B,Ai,Bi,W,f;
    catch err
      if profile then print "EFR_BALANCE fallback=original_bases reason=balance_certificate_unavailable",err`Object;end if;
    end try;
  end if;
  Ai:=W0^-1;Bi:=Winf^-1;
  return W0,Winf,Ai,Bi,Winf*Ai,f;
end function;
