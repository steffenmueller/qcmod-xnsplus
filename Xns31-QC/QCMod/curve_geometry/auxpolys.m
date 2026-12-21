auxpolys:=function(Q);

  // Compute the polynomials r,Delta,s.

  Delta:=Discriminant(Q); 
  r:=Numerator(Delta/GCD(Delta,Derivative(Delta)));

  Qx<x>:=RationalFunctionField(RationalField());
  Qxy<y>:=PolynomialRing(Qx);
  d:=Degree(Q);
  Syl:=ZeroMatrix(Qx,2*d-1,2*d-1);
  coefs1:=Reverse(Coefficients(Q));
  coefs2:=Reverse(Coefficients(Derivative(Q)));
  for i:=1 to d-1 do
    for j:=1 to d+1 do
      Syl[i,i+j-1]:=coefs1[j];
    end for;
  end for;
  for i:=d to 2*d-1 do
    for j:=1 to d do
      Syl[i,i-d+j]:=coefs2[j];
    end for;
  end for;

  v:=[Qx|];
  for i:=1 to 2*d-2 do
    v[i]:=0;
  end for;
  v[2*d-1]:=Delta; 
  M:=RModule(Qx,2*d-1);
  sol:=Solution(Syl,M!v);
  
  com_fac:=Delta;
  for i:=1 to d do
    com_fac:=GCD(com_fac,Numerator(sol[2*d-i]));
  end for;
  Delta:=Numerator(Delta/com_fac);
  for i:=1 to d do
    sol[2*d-i]:=sol[2*d-i]/com_fac;
  end for; 

  s:=Parent(Q)!0;
  for i:=1 to d do
    s:=s+(BaseRing(Parent(Q))!Numerator(sol[2*d-i]))*(Parent(Q).1)^(i-1);
  end for;

  // (s*Derivative(Q)-Delta)/Q; // test
  
  return BaseRing(Parent(Q))!r,BaseRing(Parent(Q))!Delta,Parent(Q)!s;
end function;

genus:=function(Q,p)

  // Computes the genus of the smooth projective curve defined by Q

  Fp:=FiniteField(p);
  A2:=AffineSpace(Fp,2);
  Fpxy:=CoordinateRing(A2);
  Qmodp:=Fpxy!0;
  C:=Coefficients(Q);
  for i:=1 to #C do
    D:=Coefficients(C[i]);
    for j:=1 to #D do
        Qmodp:=Qmodp+(Fp!D[j])*Fpxy.1^(j-1)*Fpxy.2^(i-1);
    end for;
  end for;
  if not IsIrreducible(Qmodp) then
    error "bad prime";
  end if;
  g:=Genus(Curve(Scheme(A2,Qmodp)));
  return g;  
end function;

smooth:=function(f,p)

  // Is f mod p separable?

  Fp:=FiniteField(p);
  Fpx:=PolynomialRing(Fp);
  
  if Degree(Fpx!f) eq Degree(f) and IsSeparable(Fpx!f) then
    return true;
  else
    return false;
  end if;
end function;

log:=function(p,x)
  if x gt 0 then
    return Log(p,x);
  else
    return 0; 
  end if;
end function;

flog:=function(p,x)
  // Exact Floor(log_p(x)) for rational x > 0 (a real Log can be off by one
  // at powers of p); 0 for x <= 0, as for log above.
  if x le 0 then
    return 0;
  end if;
  k:=0;
  while p^(k+1) le x do k:=k+1; end while;
  while p^k gt x do k:=k-1; end while;
  return k;
end function;

QC_min_coeff_valuation:=function(x,p)
  // Minimum p-adic valuation over all scalar coefficients of x (nested
  // sequences, series, polynomials, matrices); Infinity for zero.
  if Type(x) in {RngIntElt,FldRatElt} then return x eq 0 select Infinity() else Valuation(x,p); end if;
  // A weak zero O(p^n) still has the certified valuation lower bound n;
  // treating it as exact zero would accept unknown negative-valuation terms.
  if Type(x) in {FldPadElt,RngPadElt} then return Valuation(x); end if;
  if Type(x) eq RngIntResElt then return x eq 0 select Infinity() else Valuation(IntegerRing()!x,p); end if;
  if Type(x) in {SeqEnum,List} then return Min([Infinity()] cat [$$(y,p):y in x]); end if;
  if Type(x) in {RngSerPowElt,RngSerLaurElt,RngUPolElt,RngMPolElt} then return Min([Infinity()] cat [$$(y,p):y in Coefficients(x)]); end if;
  return Min([Infinity()] cat [$$(y,p):y in Eltseq(x)]);
end function;

QC_point_precision:=function(P,p)
  // p-adic absolute precision of the coordinates of a point record (Infinity
  // for exact coordinates); pi-adic precisions are divided by the ramification index.
  vals:=[];
  for c in [P`x] cat P`b do
    if Type(c) in {FldPadElt,RngPadElt} and AbsolutePrecision(c) lt Infinity() then
      Append(~vals,Floor(AbsolutePrecision(c)/Valuation(Parent(c)!p)));
    end if;
  end for;
  return Min([Infinity()] cat vals);
end function;

abs_coerce:=function(K,x,Nabs)
  // Element of the p-adic field K congruent to x mod p^Nabs, with absolute
  // precision at most Nabs. Plain K!x gives an exact x of valuation v
  // relative precision Precision(K), i.e. absolute precision Precision(K)+v.
  return K!x+O((K!Prime(K))^Nabs);
end function;

is_integral:=function(A,p)

  // Is the matrix A p-adically integral?

  A:=A*Denominator(A);
  for i:=1 to NumberOfRows(A) do
    for j:=1 to NumberOfColumns(A) do
      if A[i,j] ne 0 then
        m:=Minimum([Valuation(x,p) : x in Coefficients(Numerator(A[i,j]))]);
        if m lt 0 then
          return false;
        end if;
      end if;
    end for;
  end for;
  return true; 
end function;


