algebra_check_ok:=false;
// Exact certificate for the balanced integral basis (loaded after model.m and
// model/algebra.m). Nothing here uses q-expansions or floating point.
//  (1) the table is closed at infinity with the stated pole orders;
//  (2) it defines a commutative, associative, unital Q[x]-algebra of rank 16;
//  (3) the characteristic polynomial of the element y is exactly Q;
//  (4) the trace form discriminant is a constant times the simple part B of
//      disc_y(Q), squarefree: the finite order is maximal over Q[x];
//  (5) 2*sum(poles) = deg B: the basis b_k/x^pole_k is maximal at infinity,
//      x=infinity is unramified, and genus = (deg B - 2*16 + 2)/2;
//  (6) the same after reduction mod p (integral tables, B mod p squarefree of
//      the same degree), so both orders are maximal at p.
algn:=#AlgebraPoles; assert algn eq Degree(Q) and AlgebraPoles[1] eq 0;
algM:=[ZeroMatrix(Qx,algn,algn):i in [1..algn]];  // algM[i][j,k] = coordinate of b_i*b_j at b_k
for i in [1..algn] do algM[1][i,i]:=1; algM[i][1,i]:=1; end for;
for c in AlgebraTable do
  assert 2 le c[1] and c[1] le c[2] and c[2] le algn and c[3] ge 1 and c[3] le algn and c[4] ge 0;
  algM[c[1]][c[2],c[3]]+:=c[5]*x^c[4];
  if c[1] ne c[2] then algM[c[2]][c[1],c[3]]+:=c[5]*x^c[4]; end if;
end for;
algt:=Cputime();
for i in [1..algn] do for j in [1..algn] do for k in [1..algn] do
  assert algM[i][j,k] eq 0 or Degree(algM[i][j,k]) le AlgebraPoles[i]+AlgebraPoles[j]-AlgebraPoles[k];
end for; end for; end for;
assert algM[1] eq IdentityMatrix(Qx,algn);
for i in [1..algn] do for j in [1..algn] do assert algM[i][j] eq algM[j][i]; end for; end for;
for j in [2..algn] do for i in [1..j-1] do assert algM[i]*algM[j] eq algM[j]*algM[i]; end for; end for;
printf "ALGEBRA_CHECK structure=associative rank=%o cpu=%o\n",algn,Cputime(algt);
assert #AlgebraYCoordinates eq algn;
algMY:=&+[AlgebraYCoordinates[k]*algM[k]:k in [1..algn]];
algchi:=CharacteristicPolynomial(algMY);
assert Degree(algchi) eq algn and [Coefficient(algchi,j):j in [0..algn]] eq [Coefficient(Q,j):j in [0..algn]];
algtr:=[Trace(M):M in algM];  // trace of b_k
algTr:=ZeroMatrix(Qx,algn,algn);
for i in [1..algn] do for j in [1..algn] do algTr[i,j]:=&+[algM[i][j,k]*algtr[k]:k in [1..algn]]; end for; end for;
algD:=Determinant(algTr);
algsf:=SquarefreeFactorization(Discriminant(Q));
algB:=[a[1]:a in algsf|a[2] eq 1]; assert #algB eq 1;
assert IsSquarefree(algD) and algD/LeadingCoefficient(algD) eq algB[1]/LeadingCoefficient(algB[1]);
assert 2*&+AlgebraPoles eq Degree(algD);
assert (Degree(algD)-2*algn+2) div 2 eq ExpectedGenus;
algv:=func<P|Min([0] cat [Valuation(c,pp):c in Coefficients(P)|c ne 0])>;
algk:=PolynomialRing(GF(pp));
for M in algM do assert &and[algv(c) ge 0:c in Eltseq(M)]; end for;
assert &and[algv(c) ge 0:c in AlgebraYCoordinates] and algv(algD) eq 0;
algDp:=algk![GF(pp)!c:c in Coefficients(algD)];
assert Degree(algDp) eq Degree(algD) and IsSquarefree(algDp);
printf "ALGEBRA_CHECK_PASS rank=%o poles=%o deg_B=%o genus=%o charpoly_is_Q=true maximal_at_p=true cpu=%o\n",
  algn,AlgebraPoles,Degree(algD),ExpectedGenus,Cputime(algt);
algebra_check_ok:=true;
