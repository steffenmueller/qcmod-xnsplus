
//////////////////////////////////////////////////
// Function for computing Hecke correspondence  //
//////////////////////////////////////////////////

// F is an entrywise O(p^n) approximation. If a is the largest denominator
// exponent of F^-1 and n>a, the Neumann identity gives inverse error
// O(p^(n-2*a)). Thus F^t+p(F^t)^-1 is known to min(n,n+1-2*a).
// The determinant valuation sums all elementary divisors and is not the
// conditioning of one inverse direction. In genus13 it needlessly spent
// twelve digits even when every inverse entry had denominator at most p.
function QC_hecke_inverse_precision(Finv,p,n)
  vals:=[Valuation(c,p):c in Eltseq(Finv)|c ne 0];
  assert #vals gt 0 and IsPrime(p);
  a:=Maximum(0,-Minimum(vals));
  if n le a then
    error Sprintf("HECKE_PRECISION: input %o does not exceed inverse denominator exponent %o",n,a);
  end if;
  return Minimum(n,n+1-2*a),a;
end function;

// Matrix polynomials are Lipschitz with the indicated valuation loss:
// B^j-A^j=sum B^i(B-A)A^(j-1-i). Constants introduce no error.
function QC_hecke_polynomial_precision(A,polys,p,n : trace_normalized:=false)
  v:=Minimum([0] cat [Valuation(c,p):c in Eltseq(A)|c ne 0]);
  bounds:=[];
  for f in polys do
    for j in [1..Degree(f)] do
      c:=Coefficient(f,j);
      if c ne 0 then Append(~bounds,n+Valuation(c,p)+(j-1)*v);end if;
    end for;
  end for;
  // A common p-power in the supplied polynomial genuinely restores digits.
  // For example the fresh N13 correspondences are all divisible by3.
  cap:=#bounds eq 0 select n else Minimum(bounds);
  if trace_normalized then cap-:=Valuation(Nrows(A),p);end if;
  return cap;
end function;

// v15: decimal size of a rational, digits(|numerator|)+digits(denominator).
function V15RationalDigits(c)
  return Ilog(10,Maximum(1,AbsoluteValue(Numerator(c))))+
    Ilog(10,Denominator(c))+2;
end function;

function V15MatrixDigits(M)
  return Maximum([V15RationalDigits(c):c in Eltseq(M)]);
end function;

// v15: tests that prove A is NOT the true matrix of F^t+p*F^-t on H^1.
// They only choose between two sound representatives of Z. The true operator
// has the eigenvalues alpha+p/alpha over the Frobenius eigenvalues alpha, so
// its trace 2*(p+1-#X(F_p)) is an integer. Frobenius is semisimple (Tate),
// alpha and p/alpha give the same eigenvalue and +-sqrt(p) occur with even
// multiplicity (Tate-Honda), so it has at most g distinct eigenvalues and a
// minimal polynomial of degree <= g. Modulo a prime ell not dividing any
// denominator, the minimal polynomial of A over Q is monic in Z_(ell)[x] and
// kills A mod ell, so the degree mod ell is a lower bound for the degree over
// Q (which is far too expensive for an LLL approximant).
function V15MinimalPolynomialDegreeModPrime(A)
  ell:=NextPrime(2^30);
  while exists{c:c in Eltseq(A)|Denominator(c) mod ell eq 0} do
    ell:=NextPrime(ell);
  end while;
  return Degree(MinimalPolynomial(ChangeRing(A,GF(ell)))),ell;
end function;

function V15HeckeOperatorProvablyInexact(A,g)
  if Denominator(Trace(A)) ne 1 then return true,"nonintegral_trace";end if;
  degree,ell:=V15MinimalPolynomialDegreeModPrime(A);
  if degree gt g then
    return true,Sprintf("minpoly_degree_mod_%o=%o>g",ell,degree);
  end if;
  return false,Sprintf("integral_trace,minpoly_degree_mod_%o=%o",ell,degree);
end function;

// v15: entrywise balanced residue of Z modulo p^cap. An entry c with
// s=max(0,-v_p(c)) becomes r/p^s, where r is the integer with |r|<p^(cap+s)/2
// and r = p^s*c mod p^(cap+s). Hence v_p(Z'-Z) >= cap, every valuation below
// cap is unchanged (so are the EFR7 correspondence scales), zeros stay zero,
// and since p^(cap+s) is odd for odd p, r(-c)=-r(c): exact antisymmetry of Z
// survives.
function V15BalancedResidueMatrix(Z,p,cap)
  entries:=[];
  for c in Eltseq(Z) do
    if c eq 0 then Append(~entries,Rationals()!0);continue;end if;
    s:=Maximum(0,-Valuation(c,p));m:=p^(cap+s);
    r:=Integers()!(Integers(m)!(p^s*c));
    if 2*r gt m then r-:=m;end if;
    Append(~entries,r/p^s);
  end for;
  return Matrix(Rationals(),Nrows(Z),Ncols(Z),entries);
end function;

function V15MinimalValuation(Z,p)
  return Minimum([0] cat [Valuation(c,p):c in Eltseq(Z)|c ne 0]);
end function;

// v15: replace each trace-zero nice correspondence Z (in the H^1 basis with
// cup product matrix the standard C) by a small representative Z' with
// v_p(Z'-Z) >= cap = Ncorr and Tr(Z'C) = 0 exactly. Z is only certified to
// O(p^Ncorr) (A is an LLL approximant), Nhodge = Ncorr + hodge_loss does not
// depend on the representative, and Z -> (eta,beta,gamma), the Frobenius
// structure, transports and heights are Q-linear in Z, so every certified
// precision is unchanged; only exact rational entry sizes shrink. Applied
// only when A is provably not the true operator, so exactly recognised Hecke
// data keeps its exact Q[A] correspondences.
function V15ReduceCorrespondences(Zs,A,p,g,cap)
  if #Zs eq 0 then return Zs,false,"no_correspondences",[],[];end if;
  if Valuation(2*g,p) ne 0 then
    // The scalar trace projection would divide by p; keep the v14 Z.
    return Zs,false,"2g_not_p_unit",[],[];
  end if;
  inexact,reason:=V15HeckeOperatorProvablyInexact(A,g);
  if not inexact then return Zs,false,"exact_candidate:" cat reason,[],[];end if;
  C:=ZeroMatrix(Rationals(),2*g,2*g);
  for i in [1..g] do C[i,g+i]:=1;C[g+i,i]:=-1;end for;
  Cinv:=-C;
  reduced:=[];before:=[];after:=[];
  for Z in Zs do
    assert Trace(Z*C) eq 0;
    Zred:=V15BalancedResidueMatrix(Z,p,cap);
    // Tr(ZC)=0 and v_p(Zred-Z)>=cap give v_p(Tr(Zred*C))>=cap. Since 2g is a
    // p-unit, the existing scalar projection along C^-1 restores trace zero
    // exactly, moves no entry below p^cap and keeps antisymmetry (C^-1 is
    // antisymmetric).
    Zred-:=(Trace(Zred*C)/(2*g))*Cinv;
    assert Trace(Zred*C) eq 0;
    assert &and[Valuation(c,p) ge cap:c in Eltseq(Zred-Z)|c ne 0];
    assert (Transpose(Z) ne -Z) or (Transpose(Zred) eq -Zred);
    // Keep Z where the representative would not be smaller (so no entry
    // grows) or would change the p-adic scale (only if Z = 0 mod p^cap).
    // after lists the sizes of the matrices actually returned.
    size_Z:=V15MatrixDigits(Z);size_red:=V15MatrixDigits(Zred);
    use_red:=size_red lt size_Z and
      V15MinimalValuation(Zred,p) eq V15MinimalValuation(Z,p);
    Append(~before,size_Z);Append(~after,use_red select size_red else size_Z);
    Append(~reduced,use_red select Zred else Z);
  end for;
  return reduced,true,"inexact_operator:" cat reason,before,after;
end function;

// Exact shared powers; one matrix power is retained alongside output accumulators.
// All coefficients stay in the original ring and all precision policy is unchanged.
function V16HeckePolynomialMatrices(A,polys)
  K:=BaseRing(A);n:=Nrows(A);assert Ncols(A) eq n;
  if #polys eq 0 then return [Parent(A)|];end if;
  d:=Maximum([0] cat [Degree(f):f in polys]);P:=IdentityMatrix(K,n);
  values:=[ZeroMatrix(K,n,n):f in polys];
  for k in [0..d] do
    for j in [1..#polys] do
      c:=Coefficient(polys[j],k);
      if c ne 0 then values[j]+:=(K!c)*P;end if;
    end for;
    if k lt d then P:=P*A;end if;
  end for;
  return values;
end function;

function V16HeckeRightCupInverse(M,C)
  n:=Ncols(M);assert IsEven(n) and Nrows(C) eq n and Ncols(C) eq n;
  g:=n div 2;K:=BaseRing(C);I:=IdentityMatrix(K,g);O:=ZeroMatrix(K,g,g);
  assert C eq BlockMatrix(2,2,[O,I,-I,O]);
  // C^-1=-C, and [L,R](-C)=[R,-L].
  return HorizontalJoin(Submatrix(M,1,g+1,Nrows(M),g),
    -Submatrix(M,1,1,Nrows(M),g));
end function;

hecke_corr := function(data,q : N := 0, basis0:=[],basis1:=[],printlevel:=1,polys:=[])

  // For i=1,...,g-1, construct trace 0 correspondences from powers of the Hecke operator Aq. 
  // The correspondences are given by polynomials in Aq. 
  // We compute Hecke operator Aq using Eichler-Shimura. 
  // N is the precision for the q-adic computation. 
  //
  // Both Aq^i and Zi are encoded as matrices representing their action on H^1_dR(X)
  //
  Q:=data`Q; g:=data`g; d:=Degree(Q); p:=data`p; 
  if IsZero(N) then N := data`N; end if;
  if #basis0 eq 0 then basis0 := [data`basis[i] : i in [1..g]]; end if;
  if #basis1 eq 0 then basis1 := [data`basis[i] : i in [g+1..2*g]]; end if;

  C:=ZeroMatrix(RationalField(),2*g,2*g); // standard symplectic matrix
  for i:=1 to g do
    C[i,g+i]:=1; C[g+i,i]:=-1; 
  end for;

  v0:=0; v1:=0;
  if basis0 ne [] then
    v0:=Minimum(&cat[[Valuation(coef,q):coef in &cat[Coefficients(basis0[i][j]):j in [1..d]]]: i in [1..g]]); // valuation basis0
  end if;

  if basis1 ne [] then
    v1:=Minimum(&cat[[Valuation(coef,q):coef in &cat[Coefficients(basis1[i][j]):j in [1..d]]]: i in [1..g]]); // valuation basis1
  end if;

  v:=Minimum([v0,v1,0]);
  if q eq p then assert v eq 0; end if; // basis should be p-linear
  // multiply by constant to remove denominator in basis0 and basis1
  if v lt 0 then
    for i:=1 to g do
      for j:=1 to d do
        basis0[i][j]:=q^(-v)*basis0[i][j];
        basis1[i][j]:=q^(-v)*basis1[i][j];
      end for;
    end for;
  end if;

  if q ne p then 
    if printlevel gt 0 then print  "\nCompute Coleman data wrt q=", q; end if;
    data:=coleman_data(Q,q,N:basis0:=basis0,basis1:=basis1);
  end if;

  F := data`F;
  if q eq p then F := Submatrix(data`F,1,1,2*g,2*g); end if;// Necessary when q=p
  Finv := Transpose(F)^(-1);
  Aq := Transpose(F)+q*Finv;   // Eichler-Shimura -> Hecke operator
  Zp := pAdicRing(p,N);
  if q eq p then
    assert N le data`N;
    operator_cap,inverse_exponent:=QC_hecke_inverse_precision(Finv,p,N);
  else
    // Retain the legacy q!=p path; QCMod already labels it noncertified.
    prec_loss_bd := Valuation(Determinant(Finv), p);
  end if;

  Zs:=[]; 

  D := LCM([LCM([Denominator(Aq[j,k]):k in [1..2*g]]):j in [1..2*g]]);
  if q ne p then prec_loss_bd +:= Valuation(D,p);end if;
  D_rat := lindepQp(pAdicField(q, N-1)!D);
  A := ZeroMatrix(RationalField(),2*g,2*g);
  for j in [1..2*g] do
    for k in [1..2*g] do
      A[j,k] := lindepQp(pAdicField(q, N-1)!(D*Aq[j,k]))/D_rat;    // recognition of integer in Zp via LLL
    end for;
  end for;

  if q eq p then
    // Recognition may consume its own digits. Check the actual rational
    // residual rather than assigning the inverse bound to an LLL output.
    recognition_cap:=Minimum([Infinity()] cat
      [Valuation(c,p):c in Eltseq(A-Aq)|c ne 0]);
    operator_cap:=Minimum(operator_cap,recognition_cap);
    if operator_cap lt 1 then
      error "HECKE_PRECISION: rational recognition leaves no certified digit";
    end if;
  end if;

  generated_powers:=#polys eq 0;
  if generated_powers then
    As := V16HeckePolynomialMatrices(A,[x^i:i in [1..g-1]]);
    traces := [Trace(Ai) : Ai in As];
    polys := [x^i-traces[i]/(2*g): i in [1..g-1]];
    evaluated:=As;delete As;
    for i in [1..#evaluated] do evaluated[i]-:=(traces[i]/(2*g))*IdentityMatrix(Rationals(),2*g);end for;
    // Division by 2g can lose p-adic digits; it is never silently free.
    if q ne p then prec_loss_bd -:= Valuation(2*g,p);end if;
  end if;

  polynomial_loss:=Maximum([0] cat [-Valuation(c,p):c in &cat[Coefficients(poly):poly in polys]|c ne 0]);
  if q eq p then
    correspondence_cap:=Minimum(N,QC_hecke_polynomial_precision(A,polys,p,operator_cap:
      trace_normalized:=generated_powers));
    if correspondence_cap lt 1 then
      error "HECKE_PRECISION: polynomial evaluation leaves no certified digit";
    end if;
    prec_loss_bd:=correspondence_cap-N;
    if printlevel gt 0 then
      printf "HECKE_PRECISION input=%o inverse_exponent=%o recognition_residual=%o operator=%o correspondences=%o method=entrywise\n",
        N,inverse_exponent,recognition_cap,operator_cap,correspondence_cap;
    end if;
  elif not generated_powers then
    prec_loss_bd -:= polynomial_loss;
  end if;
  if not generated_powers then evaluated:=V16HeckePolynomialMatrices(A,polys);end if;
  for polynomial_index in [1..#polys] do
    ZQ := V16HeckeRightCupInverse(evaluated[polynomial_index],C);
    evaluated[polynomial_index]:=ZeroMatrix(Rationals(),2*g,2*g);

    // Only remove residual trace within the correspondence precision bound.
    if Trace(ZQ*C) ne 0 then
      if Valuation(Trace(ZQ*C),p) lt N+Min(prec_loss_bd,0) then
        error Sprintf("Hecke polynomial has nonzero trace at certified precision; use trace-zero combinations (trace valuation %o, required %o)",
          Valuation(Trace(ZQ*C),p),N+Min(prec_loss_bd,0));
      end if;
      if q ne p then 
        error "q-adic approximation of nice correspondence not exact.";  
      end if;
      residual_trace:=Trace(ZQ*C);
      if Valuation(2*g,p) eq 0 then
        // The scalar projection stays in Q[A], preserving exact Hecke-algebra
        // reuse. Since 2g is a p-unit, it changes no entry below the already
        // certified correspondence precision. The input polynomial stays the
        // freshly checked polynomial; this is only its numerical representative.
        original:=ZQ;
        ZQ+:=(residual_trace/(2*g))*C;
        assert Trace(ZQ*C) eq 0;
        assert &and[Valuation(c,p) ge N+Min(prec_loss_bd,0):c in Eltseq(ZQ-original)];
        if printlevel gt 0 then print "HECKE_TRACE_PROJECTION method=scalar precision_preserved=true";end if;
      else
        // Retain the sparse correction when division by 2g would lose digits.
        W:=ZeroMatrix(Rationals(),2*g, 2*g);
        W[1,g+1]:=residual_trace;
        W[g+1,1]:=-residual_trace;
        ZQ:=ZQ+W/2;
        assert Trace(ZQ*C) eq 0;
      end if;
    end if;
    Append(~Zs,ZQ);
  end for;

/*  for i,j in [1..2*g] do
    "This should be large: no sign change", Valuation(Aq[i,j] - As[1,i,j], p);
    "or this: sign change", Valuation(Aq[i,j] + As[1,i,j], p);
  end for;*/

  return Zs, A, prec_loss_bd;
end function;



// v16: certificate that a recognised Hecke operator T (a rational 2g x 2g
// matrix certified to O(p^Ncorr), e.g. the LLL approximant A returned by
// hecke_corr) satisfies an independently computed minimal polynomial f of
// T_q, such as the modular-symbols minimal polynomial. If T' is the true
// operator then v_p(T-T') >= Ncorr and, with s = max(0,-v_p(T)),
//   v_p(f(T)-f(T')) >= Ncorr-(deg f-1)s,
// so f(T') = 0 forces v_p(f(T)) >= Ncorr-(deg f-1)s. That is the required
// valuation. The residual is computed exactly in Z/p^M, M = required+s deg f,
// as the scaled polynomial p^(s deg f) f(x/p^s) evaluated at p^s T (a
// p-integral matrix), so no rational coefficient growth occurs. f must be
// p-integral with a p-unit leading coefficient. A failure stops the run.
function QCHeckeMinimalPolynomialCertificate(T,f,p,Ncorr : label:="Tq")
  error if not (IsPrime(p) and Type(Ncorr) eq RngIntElt),
    "HECKE_MINPOLY_CERTIFICATE: p must be prime and Ncorr an integer";
  error if not (ISA(Type(T),Mtrx) and BaseRing(T) cmpeq Rationals() and Nrows(T) eq Ncols(T)),
    "HECKE_MINPOLY_CERTIFICATE: the Hecke operator must be a square rational matrix";
  error if not (Type(f) eq RngUPolElt and BaseRing(Parent(f)) cmpeq Rationals() and Degree(f) ge 1),
    "HECKE_MINPOLY_CERTIFICATE: the minimal polynomial must be a nonconstant polynomial over Q";
  d:=Degree(f);c:=Coefficients(f);
  error if not (&and[Valuation(a,p) ge 0:a in c|a ne 0] and Valuation(c[d+1],p) eq 0),
    "HECKE_MINPOLY_CERTIFICATE: the minimal polynomial must be p-integral with a p-unit leading coefficient";
  n:=Nrows(T);
  vT:=Minimum([0] cat [Valuation(a,p):a in Eltseq(T)|a ne 0]);
  s:=-vT;
  required:=Ncorr-(d-1)*s;
  error if required lt 1,
    Sprintf("HECKE_MINPOLY_CERTIFICATE: no certified digit remains (Ncorr=%o, degree=%o, operator valuation=%o)",
      Ncorr,d,vT);
  M:=required+d*s;
  R:=Integers(p^M);
  red:=function(a)
    den:=Denominator(a);assert den mod p ne 0;
    return (R!Numerator(a))*(R!den)^-1;
  end function;
  A:=Matrix(R,n,n,[red(p^s*a):a in Eltseq(T)]);
  acc:=ScalarMatrix(R,n,red(c[d+1]));
  for k in [d-1..0 by -1] do
    acc:=acc*A+ScalarMatrix(R,n,red(c[k+1]*p^(s*(d-k))));
  end for;
  // acc = p^(s d) f(T) exactly, reduced modulo p^M.
  vres:=M;
  for a in Eltseq(acc) do
    z:=Integers()!a;
    if z ne 0 then vres:=Minimum(vres,Valuation(z,p));end if;
  end for;
  residual:=vres-d*s;
  pass:=vres ge M;
  printf "HECKE_MINPOLY_CERTIFICATE operator=%o dimension=%o degree=%o certified_precision=%o operator_valuation=%o required_valuation=%o residual_valuation=%o residual_exact=%o pass=%o\n",
    label,n,d,Ncorr,vT,required,residual,not pass,pass;
  error if not pass,
    Sprintf("HECKE_MINPOLY_CERTIFICATE: f(%o) has valuation %o below the required %o; the recognised Hecke operator does not satisfy the supplied minimal polynomial at the certified precision",
      label,residual,required);
  return true,residual;
end function;
