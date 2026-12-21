// Exact fast path for zero or semisimple rank-one residue matrices.
// Convention matches Magma: J = T*A*T^(-1).
// All identities are checked. No assumption about the residue is silently made.
function FastResidueJordan(A : FullCheck:=false, RangeVector:=[])
 K:=BaseRing(A); n:=NumberOfRows(A); I:=IdentityMatrix(K,n);
 assert NumberOfColumns(A) eq n;
 if IsZero(A) then return A,I,I,"zero";end if;
 lambda:=Trace(A);
 if lambda ne 0 then
  piv:=[i:i in [1..n]|A[i,i] ne 0];
  if #piv gt 0 then
   if #RangeVector eq 0 then
    i:=piv[1];u:=[A[j,i]:j in [1..n]];
   else
    u:=[K!c:c in RangeVector];
    // Prefer a rational entry to avoid inversion of a huge field element.
    easy:=[j:j in [1..n]|u[j] ne 0 and IsCoercible(Rationals(),u[j])];
    i:=#easy gt 0 select easy[1] else [j:j in [1..n]|u[j] ne 0][1];
   end if;
   ip:=1/u[i];
   v:=[A[i,j]*ip:j in [1..n]];
   if &and[A[j,k] eq u[j]*v[k]:j,k in [1..n]] then
    assert &+[u[j]*v[j]:j in [1..n]] eq lambda;
    indices:=[j:j in [1..n]|j ne i];
    T:=ZeroMatrix(K,n,n); Ti:=ZeroMatrix(K,n,n);
    for k in [1..n-1] do
     j:=indices[k]; T[k,j]:=1;T[k,i]:=-u[j]*ip;
     for h in [1..n] do Ti[h,k]:=-v[j]*u[h]/lambda;end for;
     Ti[j,k]+:=1;
    end for;
    for j in [1..n] do T[n,j]:=v[j];Ti[j,n]:=u[j]/lambda;end for;
    J:=ZeroMatrix(K,n,n);J[n,n]:=lambda;
    // The checked A=u*v and v*u=lambda prove these identities by substitution.
    // FullCheck optionally repeats them as dense number-field matrix products.
    if FullCheck then
     assert T*A eq J*T;
     assert T*Ti eq I and Ti*T eq I;
    end if;
    return J,T,Ti,"rank-one";
   end if;
  end if;
 end if;
 J,T:=JordanForm(A);Ti:=T^-1;
 assert T*A eq J*T and T*Ti eq I;
 return J,T,Ti,"stock-fallback";
end function;

function BranchDerivativeVector(f,W,h)
 // At a simple branch where W is regular, the residue image is the
 // derivative of the integral basis with respect to the primitive generator.
 Rx:=Parent(h);Sy:=Parent(f);y:=Sy.1;n:=Degree(f);L:=LeadingCoefficient(f);
 f0:=f;f1:=Derivative(f);
 while Degree(f1) gt 1 do
  rr:=f0;
  while Degree(rr) ge Degree(f1) do rr:=LeadingCoefficient(f1)*rr-LeadingCoefficient(rr)*y^(Degree(rr)-Degree(f1))*f1;end while;
  assert not IsZero(rr);
  c:=GCD(Coefficients(rr));rr:=Sy![ExactQuotient(b,c):b in Coefficients(rr)];
  den:=LCM([Denominator(a):a in &cat[Coefficients(b):b in Coefficients(rr)]]);rr*:=den;
  c:=GCD([Integers()!a:a in &cat[Coefficients(b):b in Coefficients(rr)]]);rr/:=c;
  f0,f1:=Explode([f1,rr]);
 end while;
 g,s,unused:=XGCD(Rx!Coefficient(f1,1),h);assert g eq 1;
 gamma:=(-(Rx!L)*(Rx!Coefficient(f1,0))*s) mod h;
 // gamma is the double root in the MONIC coordinate Y=L*y.
 powers:=[Rx!1];for j in [1..n-2] do Append(~powers,(powers[#powers]*gamma) mod h);end for;
 den:=LCM([Denominator(c):c in Eltseq(W)]);
 g,s,unused:=XGCD(Rx!den,h);assert g eq 1;
 WW:=W*den;
 u:=[Rx!0:i in [1..n]];
 for i in [1..n] do
  for j in [2..n] do u[i]+:=(j-1)*(Rx!WW[i,j])*powers[j-1];end for;
  u[i]:=(u[i]*s/2) mod h;
 end for;
 return u;
end function;

function FastResidueContext(G0,r)
 Rx:=Parent(r);n:=Nrows(G0);
 H:=G0*r;
 den:=LCM([Denominator(c):c in Eltseq(H)]);
 H*:=den;
 assert &and[Degree(Denominator(c)) eq 0:c in Eltseq(H)];
 return <n,Rx!den,[Rx!c:c in Eltseq(H)],Rx!Derivative(r)>;
end function;

function FastResidueAtFactor(G0,r,h : context:=0)
 Rx:=Parent(h);
 if context cmpeq 0 then context:=FastResidueContext(G0,Rx!r);end if;
 n:=context[1];den:=context[2];
 // Fail if the supplied connection has a pole of order >1 at this factor.
 assert GCD(Rx!den,h) eq 1;
 nums:=[c mod h:c in context[3]];
 if &and[c eq 0:c in nums] then
  if Degree(h) eq 1 then K:=Rationals();else K<a>:=NumberField(h);end if;
  return ZeroMatrix(K,n,n);
 end if;
 d:=(den*context[4]) mod h;g,inv,unused:=XGCD(d,h);assert g eq 1;
 if Degree(h) eq 1 then
  K:=Rationals();
  vals:=[K!Coefficient((c*inv) mod h,0):c in nums];
 else
  K<a>:=NumberField(h);
  // Coercion from coefficient lists avoids repeated Horner evaluation and inversion.
  vals:=[K![Coefficient(q,j):j in [0..Degree(h)-1]] where q is (c*inv) mod h:c in nums];
 end if;
 return Matrix(K,n,n,vals);
end function;

// Drop-in replacement for QCMod's jordan_0; optional timing output.
function FastJordan0(r,G0 : CompactQ:=0, W0:=0)
 Rx<x>:=PolynomialRing(Rationals());r:=Rx!r;
 fac:=Factorization(r);J0:=[**];T0:=[**];Ti0:=[**];
 context:=FastResidueContext(G0,r);
 for pair in fac do
  tt:=Cputime();h:=pair[1];
  A:=FastResidueAtFactor(G0,r,h:context:=context);
  print "FAST_RESIDUE_READY",Degree(h),"CPU",Cputime(tt);
  u:=[];
  if not IsZero(A) and Trace(A) ne 0 and not (CompactQ cmpeq 0) then
   try
    up:=BranchDerivativeVector(CompactQ,W0,h);K:=BaseRing(A);
    u:=Degree(h) eq 1 select [K!Coefficient(q,0):q in up] else
      [K![Coefficient(q,j):j in [0..Degree(h)-1]]:q in up];
   catch err
    // A non-simple branch or a basis pole invalidates this candidate only.
    // FastResidueJordan checks the actual residue, or uses JordanForm.
    u:=[];
   end try;
  end if;
  J,T,Ti,method:=FastResidueJordan(A:RangeVector:=u);
  Append(~J0,J);Append(~T0,T);Append(~Ti0,Ti);
  print "FAST_JORDAN",Degree(h),method,"CPU",Cputime(tt);
 end for;
 return J0,T0,Ti0;
end function;
