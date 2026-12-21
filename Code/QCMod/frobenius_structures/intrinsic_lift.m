/* Frobenius by separability of a normalized finite algebra.

   For a trace-dual pair (e_a,f_a), sum e_a tensor f_a is the separability
   idempotent. If P is an approximately multiplicative unital map, its
   multiplicativity defect is a Hochschild 2-cocycle to first order.
   The correction
     P_new(u) = P(u) - sum_a P(e_a)(P(f_a)P(u)-P(f_a*u))
   doubles p-adic accuracy. Arithmetic occurs at the next modulus, and all
   multiplication relations are checked there after EVERY correction.

   The adapter returns the original QCMod b_i/r representation. It keeps
   the original precision bound, affine opens and reduction/disk contract.
   Intrinsic branch support is used internally; no apparent pole is deleted
   from a legacy differential by assertion or numerical recognition.
*/
alternative_scalar_format:=recformat<p,N,O,Ox,S,R,r,alpha>;

function AlternativeNormalize(f,C)
  return Coefficient(radix_reduce(C`R!f,C`r),0);
end function;

function AlternativeScalarPower(f,n,C)
  assert n ge 0;
  out:=C`S!1;
  while n gt 0 do
    if IsOdd(n) then out:=AlternativeNormalize(out*f,C);end if;
    n:=n div 2;
    if n gt 0 then f:=AlternativeNormalize(f*f,C);end if;
  end while;
  return out;
end function;

function AlternativeChangeSeries(f,S)
  if IsZero(f) then return S!0;end if;
  Ox:=BaseRing(S);out:=S!0;
  for k in [Valuation(f)..Degree(f)] do
    out+:=(S!(Ox![Integers()!c:c in Coefficients(Coefficient(f,k))]))*S.1^k;
  end for;
  return out;
end function;

function AlternativeSigmaPolynomial(f,C)
  x:=C`Ox.1;
  return AlternativeNormalize(C`S!(&+[C`Ox|(C`O!Coefficient(f,j))*x^(j*C`p):j in [0..Degree(f)]]),C);
end function;

function AlternativeScalarContext(r,p,N)
  O,Ox,S,R:=getrings(p,N);rr:=Ox!r;rr/:=LeadingCoefficient(rr);
  C:=rec<alternative_scalar_format|p:=p,N:=N,O:=O,Ox:=Ox,S:=S,R:=R,r:=rr>;
  D:=AlternativeSigmaPolynomial(r/LeadingCoefficient(r),C);
  alpha:=S.1^(-p);m:=1;
  while m lt N do
    alpha:=AlternativeNormalize(alpha*(2-D*alpha),C);m*:=2;
  end while;
  assert AlternativeNormalize(D*alpha-1,C) eq 0;
  C`alpha:=alpha;return C;
end function;

function AlternativeSigmaRational(f,branch,C)
  R:=Parent(branch);den:=R!Denominator(f);k:=0;rem:=den;
  while Degree(rem) gt 0 do
    h:=GCD(rem,branch);assert Degree(h) gt 0;rem:=ExactQuotient(rem,h);k+:=1;
  end while;
  num:=(R!Numerator(f))*ExactQuotient(branch^k,den);
  return AlternativeNormalize(AlternativeSigmaPolynomial(num,C)*AlternativeScalarPower(C`alpha,k,C),C);
end function;

function AlternativeNormalizeMatrix(M,C)
  return Matrix(C`S,Nrows(M),Ncols(M),[AlternativeNormalize(a,C):a in Eltseq(M)]);
end function;

function AlternativeMultiplicationMatrix(row,mul,C)
  return AlternativeNormalizeMatrix(&+[row[i]*mul[i]:i in [1..#mul]],C);
end function;

function AlternativeIntrinsicImages(A,N : profile:=false)
  p:=A`p;d:=A`degree;branch:=A`branch;
  assert A`one eq Vector(BaseRing(A`W),[1] cat [0:i in [2..d]]);
  // Trace discriminant must stay nonzero after reduction. Its inverse is
  // then defined over the p-integral algebra localized at branch.
  assert Valuation(LeadingCoefficient(A`discriminant),p) eq 0;
  assert smooth(branch,p);
  dual:=ChangeRing(A`trace_form,BaseRing(A`W))^-1;
  C:=AlternativeScalarContext(branch,p,1);S:=C`S;
  mul:=[ChangeRing(M,S):M in A`multiplication];
  rows:=[];
  for i in [1..d] do
    u:=Vector(S,[j eq 1 select 1 else 0:j in [1..d]]);
    a:=Vector(S,[j eq i select 1 else 0:j in [1..d]]);
    k:=p;
    while k gt 0 do
      if IsOdd(k) then u:=Vector(Eltseq(AlternativeNormalizeMatrix(Matrix(S,1,d,Eltseq(u))*AlternativeMultiplicationMatrix(a,mul,C),C)));end if;
      k:=k div 2;
      if k gt 0 then a:=Vector(Eltseq(AlternativeNormalizeMatrix(Matrix(S,1,d,Eltseq(a))*AlternativeMultiplicationMatrix(a,mul,C),C)));end if;
    end while;
    Append(~rows,Eltseq(u));
  end for;
  P:=Matrix(S,d,d,&cat rows);m:=1;
  while m lt N do
    next:=Minimum(2*m,N);timer:=coho_profile_start(Sprintf("alternative_intrinsic_newton_%o",next),profile);
    C:=AlternativeScalarContext(branch,p,next);S:=C`S;
    P:=Matrix(S,d,d,[AlternativeChangeSeries(a,S):a in Eltseq(P)]);
    mul:=[ChangeRing(M,S):M in A`multiplication];
    sigma_mul:=[Matrix(S,d,d,[AlternativeSigmaPolynomial(a,C):a in Eltseq(M)]):M in A`multiplication];
    sigma_dual:=Matrix(S,d,d,[AlternativeSigmaRational(a,branch,C):a in Eltseq(dual)]);
    LP:=[AlternativeMultiplicationMatrix(P[i],mul,C):i in [1..d]];
    dual_images:=AlternativeNormalizeMatrix(sigma_dual*P,C);
    U:=Vector(S,[0:i in [1..d]]);
    for a in [1..d] do U+:=dual_images[a]*LP[a];end for;
    E:=Vector(S,[i eq 1 select 1 else 0:i in [1..d]])-U;
    LE:=AlternativeMultiplicationMatrix(E,mul,C);newrows:=[];
    for i in [1..d] do
      temp:=AlternativeNormalizeMatrix(sigma_dual*sigma_mul[i]*P,C);
      v:=P[i]*LE;
      for a in [1..d] do v+:=temp[a]*LP[a];end for;
      Append(~newrows,[AlternativeNormalize(c,C):c in Eltseq(v)]);
    end for;
    P:=Matrix(S,d,d,&cat newrows);
    assert Eltseq(P[1]) eq [S!1] cat [S!0:i in [2..d]];
    // Full algebra certificate at the claimed modulus, including the
    // prescribed x->x^p coefficient action. Checking only Q(beta)=0 would
    // not suffice to identify arbitrary integral-basis images.
    LP:=[AlternativeMultiplicationMatrix(P[i],mul,C):i in [1..d]];
    for i in [1..d] do for j in [i..d] do
      residual:=P[j]*LP[i]-sigma_mul[i][j]*P;
      assert &and[AlternativeNormalize(c,C) eq 0:c in Eltseq(residual)];
    end for;end for;
    m:=next;coho_profile_end(Sprintf("alternative_intrinsic_newton_%o",next),timer,profile);
  end while;
  return P,C;
end function;

function AlternativeRebaseSeries(f,branch,C)
  if IsZero(f) then return C`S!0;end if;
  S:=C`S;Ox:=C`Ox;v:=Valuation(f);h:=S!0;b:=S!(Ox!branch);
  for k in [Degree(f)..v by -1] do
    cc:=Ox![Integers()!a:a in Coefficients(Coefficient(f,k))];
    h:=AlternativeNormalize(h*b+S!cc,C);
  end for;
  if v lt 0 then
    // branch divides the original radical; this is an exact change of
    // localization coordinates with integral coefficients.
    a:=ExactQuotient(C`r,Ox!branch);
    invb:=AlternativeNormalize((S!a)*S.1^-1,C);
    h:=AlternativeNormalize(h*AlternativeScalarPower(invb,-v,C),C);
  else h:=AlternativeNormalize(h*AlternativeScalarPower(b,v,C),C);end if;
  return h;
end function;

function AlternativeEtaleGenerator(A : profile:=false)
  // A generator is accepted only when its power-basis index is a unit on
  // the INTRINSIC etale open, including integrality at p. Generic primitive
  // elements with additional branch factors are deliberately rejected.
  d:=A`degree;K:=BaseRing(A`W);R:=Parent(A`branch);
  // Multiplication and unit coordinates lie in the polynomial order. Keep
  // powers and determinants over Q[x], avoiding rational-function swell.
  one:=[R!c:c in Eltseq(A`one)];
  if not &and[Valuation(c,A`p) ge 0:c in &cat[Coefficients(a):a in one]|c ne 0] then
    return false,0,0;
  end if;
  Rp:=PolynomialRing(GF(A`p));branchp:=Rp!A`branch;
  assert Degree(branchp) eq Degree(A`branch);
  for k in [2..d] do
    label:=Sprintf("v71_generator_%o",k);
    timer:=coho_profile_start(label cat "_modular_screen",profile);
    M:=ChangeRing(A`multiplication[k],R);
    Mp:=ChangeRing(M,Rp);rowsp:=[[Rp!c:c in one]];
    for j in [2..d] do Append(~rowsp,Eltseq(Vector(Rp,rowsp[#rowsp])*Mp));end for;
    detp:=Determinant(Matrix(Rp,rowsp));remp:=detp;
    if not IsZero(detp) then
      while Degree(remp) gt 0 do
        h:=GCD(remp,branchp);if Degree(h) eq 0 then break;end if;
        remp:=ExactQuotient(remp,h);
      end while;
    end if;
    reject:=IsZero(detp) or Degree(remp) gt 0;
    coho_profile_end(label cat "_modular_screen",timer,profile);
    if profile then printf "EFR71_GENERATOR candidate=%o modular_reject=%o\n",k,reject;end if;
    // Rejection only: a generator with p-unit index leading coefficient and
    // index supported on branch necessarily passes this reduction test.
    // No generator is accepted on modular evidence alone.
    if reject then continue;end if;
    timer:=coho_profile_start(label cat "_exact_powers",profile);
    rows:=[one];
    for j in [2..d] do Append(~rows,Eltseq(Vector(R,rows[#rows])*M));end for;
    P:=Matrix(R,rows);
    coho_profile_end(label cat "_exact_powers",timer,profile);
    timer:=coho_profile_start(label cat "_exact_determinant",profile);
    det:=Determinant(P);
    coho_profile_end(label cat "_exact_determinant",timer,profile);
    if IsZero(det) then continue;end if;
    if not &and[Valuation(c,A`p) ge 0:c in Coefficients(det)] or
       Valuation(LeadingCoefficient(det),A`p) ne 0 then continue;end if;
    rem:=det;
    while Degree(rem) gt 0 do
      h:=GCD(rem,A`branch);if Degree(h) eq 0 then break;end if;
      rem:=ExactQuotient(rem,h);
    end while;
    if Degree(rem) gt 0 then continue;end if;
    timer:=coho_profile_start(label cat "_exact_certificate",profile);
    Qnew:=PolynomialRing(R)!CharacteristicPolynomial(M);
    assert Degree(Qnew) eq d;
    disc:=Discriminant(Qnew);
    assert disc eq A`discriminant*det^2;
    coho_profile_end(label cat "_exact_certificate",timer,profile);
    if Valuation(LeadingCoefficient(disc),A`p) ne 0 then continue;end if;
    timer:=coho_profile_start(label cat "_exact_inverse",profile);
    PK:=ChangeRing(P,K);Pinv:=PK^-1;
    assert PK*Pinv eq IdentityMatrix(K,d);
    coho_profile_end(label cat "_exact_inverse",timer,profile);
    return true,Qnew,Pinv;
  end for;
  return false,0,0;
end function;

function AlternativeIntrinsicLift(Q,p,N,r,W0 : profile:=false,method:="auto")
  timer:=coho_profile_start("alternative_intrinsic_lift",profile);
  algebra_timer:=coho_profile_start("v71_intrinsic_algebra",profile);
  A:=AlternativeNormalizedAlgebra(Q,W0,p);
  coho_profile_end("v71_intrinsic_algebra",algebra_timer,profile);
  assert method in {"auto","separability"};
  ok:=false;Qnew:=0;Wnew:=0;
  if method eq "auto" then
    generator_timer:=coho_profile_start("v71_generator_search",profile);
    ok,Qnew,Wnew:=AlternativeEtaleGenerator(A:profile:=profile);
    coho_profile_end("v71_generator_search",generator_timer,profile);
  end if;
  if ok and method eq "auto" then
    rr,dd,ss:=auxpolys(Qnew);
    assert rr/LeadingCoefficient(rr) eq A`branch;
    if profile then printf "ALTERNATIVE_INTRINSIC method=etale-generator old_support=%o new_support=%o\n",Degree(r),Degree(rr);end if;
    P:=froblift(Qnew,p,N,rr,dd,ss,Wnew:profile:=profile);
    C:=AlternativeScalarContext(A`branch,p,N);
    // Convert b/branch to b before adapting to the original b/r contract.
    scale:=AlternativeNormalize(AlternativeSigmaPolynomial(A`branch,C)*C`S.1^-1,C);
    P:=Matrix(C`S,A`degree,A`degree,[AlternativeNormalize(a*scale,C):a in Eltseq(P)]);
  else
    if profile then print "ALTERNATIVE_INTRINSIC method=separability";end if;
    P,C:=AlternativeIntrinsicImages(A,N:profile:=profile);
  end if;
  old:=AlternativeScalarContext(r/LeadingCoefficient(r),p,N);
  factor:=AlternativeNormalize(old`S.1*old`alpha,old);
  result:=Matrix(old`S,A`degree,A`degree,
    [AlternativeNormalize(AlternativeRebaseSeries(a,A`branch,old)*factor,old):a in Eltseq(P)]);
  coho_profile_end("alternative_intrinsic_lift",timer,profile);
  return result;
end function;
