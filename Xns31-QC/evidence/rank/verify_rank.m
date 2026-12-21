// Nonvanishing of L'(f,1) for the newforms of level 961 with W_961=+1, i.e.
// the simple factors of J_ns^+(31). Each has sign -1 in the functional
// equation, so L(f,1)=0 and L'(f,1)=2*sum_{n>=1} a_n/n*E_1(2*pi*n/31).
// A nonzero value for every orbit gives analytic rank 1 and hence rank
// J_ns^+(31)(Q)=28=genus (Gross-Zagier, Kolyvagin-Logachev).
SetColumns(0);SetNthreads(1);SetSeed(1);t0:=Cputime();
B:=600;prec:=40;CC<I>:=ComplexField(prec);RR:=RealField(prec);
M:=CuspidalSubspace(ModularSymbols(961,2,1));
S:=NewSubspace(M);S:=AtkinLehnerSubspace(S,961,1);
assert Dimension(S) eq 28;
D:=NewformDecomposition(S);
printf "ORBIT_DIMENSIONS %o\n",[Dimension(A):A in D];
assert Sort([Dimension(A):A in D]) eq [2,2,8,16];
// Tail: |a_n|<=d(n)*sqrt(n)<=2n and E_1(x)<e^{-x}/x, so the truncated sum at B
// is off by less than 4*sum_{n>B} e^{-2*pi*n/31}*31/(2*pi*n) < 10^-40.
tail:=4*Exp(-2*Pi(RR)*B/31)/(1-Exp(-2*Pi(RR)/31));
for A in D do
  f:=qEigenform(A,B+1);K:=BaseRing(Parent(f));
  an:=[K!Coefficient(f,n):n in [1..B]];
  // Euler factor / normalization checks
  assert an[1] eq 1 and an[31] eq 0;
  vals:=[];
  mp:=MinimalPolynomial(K.1);
  roots:=[r[1]:r in Roots(PolynomialRing(CC)!mp)];
  assert #roots eq Dimension(A);
  E1:=[ExponentialIntegralE1(2*Pi(RR)*n/31):n in [1..B]];
  for rt in roots do
    assert Abs(Im(rt)) lt 10^-20;
    s:=RR!0;
    for n in [1..B] do
      c:=Eltseq(an[n]);v:=&+[RR!c[i]*Re(rt)^(i-1):i in [1..#c]];
      s+:=v/n*E1[n];
    end for;
    Append(~vals,2*s);
  end for;
  printf "L_PRIME dim=%o min_abs=%o values=%o\n",Dimension(A),RealField(8)!Min([Abs(v):v in vals]),[RealField(8)!v:v in Sort(vals)];
  assert Min([Abs(v):v in vals]) gt 10^-3;
end for;
printf "TAIL_BOUND %o\n",RealField(5)!tail;
printf "XNS31_RANK_PASS analytic_rank_one_orbits=4 rank_J=28 genus=28 cpu=%o\n",Cputime()-t0;
quit;
