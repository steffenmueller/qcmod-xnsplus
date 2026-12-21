/* Certified model/modular-form comparisons for the two genus-two examples.
   This is an explicit provider, not an inference from the equation's name.
   The common coordinate change is x_model=1/X-1, y_model=Y/X^3.
   The modular equation is certified by the weight-12 Sturm bound.
*/
function AlternativeAtkinLehnerHolomorphic(data,level,primes)
  assert level in {67,73} and data`g eq 2;
  Q:=data`Q;R:=BaseRing(Parent(Q));x:=R.1;y:=Parent(Q).1;
  target:=x^6+2*x^5+x^4+(level eq 67 select -2 else 6)*x^3+2*x^2-4*x+1;
  assert Q eq y^2-target;
  precision:=Maximum(level+12,Maximum(primes)*Floor((level+1)/6)+12);
  M:=CuspidalSubspace(ModularForms(level,2));
  W:=AtkinLehnerOperator(M,level);
  B:=BasisMatrix(Kernel(W-IdentityMatrix(Rationals(),Dimension(M))));
  assert Nrows(B) eq 2;
  qb:=qExpansionBasis(M,precision);
  fs:=[&+[B[i,j]*qb[j]:j in [1..#qb]]:i in [1..2]];
  E,Tr:=EchelonForm(Matrix(Rationals(),2,precision-1,
    [Coefficient(f,n):n in [1..precision-1],f in fs]));
  fs:=[&+[Tr[i,j]*fs[j]:j in [1..2]]:i in [1..2]];
  f1:=fs[1];f2:=fs[2];q:=Parent(f1).1;
  model:=&+[Coefficient(target,i)*(1-x)^i*x^(6-i):i in [0..6]];
  wronskian:=f1*q*Derivative(f2)-f2*q*Derivative(f1);
  residual:=wronskian^2-&+[Coefficient(model,i)*f2^i*f1^(6-i):i in [0..6]];
  assert AbsolutePrecision(residual) gt level+1;
  assert &and[Coefficient(residual,n) eq 0:n in [0..level+1]];
  // Express the actual QCMod holomorphic differentials as (c0+c1*x)dx/y.
  K:=BaseRing(data`W0);Sy:=PolynomialRing(K);F<a>:=ext<K|Sy!Q>;
  bs:=[&+[data`W0[i,j]*a^(j-1):j in [1..2]]:i in [1..2]];
  forms:=[];
  for i in [1..2] do
    u:=a*&+[Evaluate(data`basis[i,j],K.1)*bs[j]:j in [1..2]]/(K!data`r);
    cs:=Eltseq(u);assert cs[2] eq 0 and Degree(Denominator(cs[1])) eq 0;
    h:=R!cs[1];assert Degree(h) le 1;
    Append(~forms,-Coefficient(h,1)*f1+(Coefficient(h,1)-Coefficient(h,0))*f2);
  end for;
  operators:=[];
  for ell in primes do
    A,bound:=AlternativeHeckeFromQExpansions(forms,ell,level);
    Append(~operators,A);
  end for;
  return operators;
end function;
