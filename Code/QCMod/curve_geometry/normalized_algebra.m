/* Exact algebra of the normalized finite cover.
   W is an already certified finite integral basis (rows in the power basis).
   This module certifies closure, the trace discriminant and the connection's
   finite support. It NEVER replaces QCMod's precision theorem merely because
   apparent factors disappear from this algebra.
*/
alternative_algebra_format:=recformat<Q,p,W,Winv,multiplication,trace_form,
  discriminant,branch,plane_radical,apparent,connection,one,degree>;

function AlternativeNormalizedAlgebra(Q,W,p : connection:=0,known_inverse:=0,known_discriminant:=0,profile:=false)
  K:=BaseRing(W);d:=Degree(Q);R:=BaseRing(Parent(Q));
  Sy:=PolynomialRing(K);F<a>:=ext<K|Sy!Q>;
  t:=coho_profile_start("v9_algebra_inverse",profile);
  Wi:=known_inverse cmpeq 0 select W^-1 else known_inverse;
  assert W*Wi eq IdentityMatrix(K,d);
  coho_profile_end("v9_algebra_inverse",t,profile);
  b:=[F![K!W[i,j]:j in [1..d]]:i in [1..d]];
  t:=coho_profile_start("v9_algebra_products",profile);
  products:=AssociativeArray();
  for i in [1..d],j in [i..d] do
    products[<i,j>]:=Vector(K,Eltseq(b[i]*b[j]))*Wi;
  end for;
  mul:=[Matrix(K,d,d,&cat[Eltseq(products[<Min(i,j),Max(i,j)>]):j in [1..d]]):i in [1..d]];
  coho_profile_end("v9_algebra_products",t,profile);
  // Closure in Q[x] is checked, and integrality at the working prime too.
  assert &and[Degree(Denominator(c)) le 0:c in &cat[Eltseq(M):M in mul]];
  assert &and[Valuation(c,p) ge 0:c in &cat[Coefficients(R!a):a in &cat[Eltseq(M):M in mul]]|c ne 0];
  mul:=[ChangeRing(M,R):M in mul];
  t:=coho_profile_start("v9_algebra_trace_form",profile);
  T:=Matrix(R,d,d,[&+[mul[i][k,l]*mul[j][l,k]:k,l in [1..d]]:j in [1..d],i in [1..d]]);
  coho_profile_end("v9_algebra_trace_form",t,profile);
  t:=coho_profile_start("v9_algebra_discriminant",profile);
  plane:=known_discriminant cmpeq 0 select R!Discriminant(Q) else R!known_discriminant;
  disc:=R!Determinant(T);
  assert K!disc eq (K!plane)*Determinant(W)^2;
  coho_profile_end("v9_algebra_discriminant",t,profile);
  branch:=ExactQuotient(disc,GCD(disc,Derivative(disc)));
  branch/:=LeadingCoefficient(branch);
  plane:=ExactQuotient(plane,GCD(plane,Derivative(plane)));plane/:=LeadingCoefficient(plane);
  apparent:=ExactQuotient(plane,branch);
  if connection cmpeq 0 then
    dy:=-Evaluate(Sy![Derivative(c):c in Coefficients(Q)],a)/Evaluate(Derivative(Sy!Q),a);
    connection:=Matrix(K,d,d,&cat[Eltseq(Vector(K,Eltseq(
      &+[Derivative(W[i,j])*a^(j-1):j in [1..d]]+
      &+[(j-1)*W[i,j]*a^(j-2)*dy:j in [2..d]]))*Wi):i in [1..d]]);
  end if;
  for c in Eltseq(connection) do
    den:=R!Denominator(c);
    while Degree(den) gt 0 do
      common:=GCD(den,branch);
      assert Degree(common) gt 0;den:=ExactQuotient(den,common);
    end while;
  end for;
  one:=Vector(K,[K!1] cat [K!0:i in [2..d]])*Wi;
  return rec<alternative_algebra_format|Q:=Q,p:=p,W:=W,Winv:=Wi,
    multiplication:=mul,trace_form:=T,discriminant:=disc,branch:=branch,
    plane_radical:=plane,apparent:=apparent,connection:=connection,
    one:=one,degree:=d>;
end function;

function AlternativeAlgebraProduct(A,u,v)
  assert #Eltseq(u) eq A`degree and #Eltseq(v) eq A`degree;
  return &+[u[i]*(v*ChangeRing(A`multiplication[i],BaseRing(Parent(v)))):i in [1..A`degree]];
end function;
