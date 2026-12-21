// u35_final.m -- the (deg_y, deg_x) = (16, 35) unipatch at p = 13:  Y = 2*l2 + l3 - 31*y1 - p(x)  in the certified balanced basis (y in L(3*P3 + 2*P13), poles only at infinity).
SetColumns(0); SetNthreads(1); SetMemoryLimit(6*2^30); load "balanced/data.m"; load "review/v2/ell.magma"; load "review/ratpts.magma"; n := 16; pr := 13; R<x> := PolynomialRing(Rationals()); S<y> := PolynomialRing(R);
M := [ZeroMatrix(R,n,n) : i in [1..n]]; for i in [1..n] do M[1][i,i] := 1; M[i][1,i] := 1; end for;
for c in CT do M[c[1]][c[2],c[3]] +:= c[5]*x^c[4]; if c[1] ne c[2] then M[c[2]][c[1],c[3]] +:= c[5]*x^c[4]; end if; end for;
a := [0,2,1]; l := [&+[a[i]*ELL[i][j] : i in [1..3]] : j in [1..n]]; pc := -256 + 312*x + 384*x^2;
cv := [ l[1]*x^3 - pc, l[2]*x - 31, l[3]*x ] cat [ R!l[j] : j in [4..n] ]; printf "coordinates of Y in the balanced basis (b_1 = 1, b_2, b_3 of pole order 2, b_4..b_16 of pole order 3):\n%o\n", cv;
MY := &+[cv[j]*M[j] : j in [1..n]]; Q := S!CharacteristicPolynomial(MY); cf := &cat[Coefficients(c) : c in Coefficients(Q)];
bits := func<q | q eq 0 select 0 else Ilog2(Abs(Numerator(q)))+1+Ilog2(Denominator(q))+1>;
printf "Q monic: deg_y %o, deg_x %o, x-degrees of the coefficients %o, terms %o, denominators %o, max numerator bits %o, total bits %o\n", Degree(Q), Max([Degree(c) : c in Coefficients(Q)]), [Degree(Coefficient(Q,j)) : j in [16..0 by -1]], #[c : c in cf | c ne 0], Factorization(LCM([Denominator(c) : c in cf])), Max([Ilog2(Abs(Numerator(c)))+1 : c in cf | c ne 0]), &+[bits(c) : c in cf];
assert forall{c : c in cf | Valuation(c, pr) ge 0} and LeadingCoefficient(Q) eq 1;
d := Discriminant(Q); sf := SquarefreeFactorization(d); printf "disc_y Q: degree %o, <degree, multiplicity> %o\n", Degree(d), [<Degree(s[1]), s[2]> : s in sf]; assert [<Degree(s[1]), s[2]> : s in sf] eq [<86,1>,<239,2>];
r := &*[s[1] : s in sf]; r := r*LCM([Denominator(c) : c in Coefficients(r)]); r := r div R!GCD([Integers()!c : c in Coefficients(r)]);
k := GF(pr); kx := PolynomialRing(k); red := func<P | kx![k!c : c in Coefficients(P)]>; rb := red(r); ky := PolynomialRing(k); good := []; 
for e in k do if Evaluate(rb,e) ne 0 then Append(~good, <Integers()!e, #Roots(ky![Evaluate(red(c), e) : c in Coefficients(Q)])>); end if; end for;
printf "r_Q: degree %o; mod 13: degree %o, squarefree %o, roots in F_13: %o; good disks %o of 21 %o\n", Degree(r), Degree(rb), IsSquarefree(rb), #Roots(rb), &+[g[2] : g in good], good;
assert Degree(rb) eq 325 and IsSquarefree(rb) and #Roots(rb) eq 0 and &+[g[2] : g in good] eq 21;
// rational points: b_k(P) from the old chart (x, y_old) through W0 = P/N of the first unipatch
dat := eval Read("balanced/Wc.magma"); NN := R![Rationals()!c : c in dat[1]]; pts := [];  // entries <D, x, Y> as rationals
for P in UnipatchRationalPoints do xP := P[3]; yo := P[4]; bk := [ &+[Evaluate(R![Rationals()!c : c in dat[2][n*(kk-1)+j]], xP)*yo^(j-1) : j in [1..n]]/Evaluate(NN, xP) : kk in [1..n] ];
  assert bk[1] eq 1; YP := &+[Evaluate(cv[kk], xP)*bk[kk] : kk in [1..n]]; assert Evaluate(Evaluate(Q, YP), xP) eq 0; Append(~pts, [Rationals() | P[1], xP, YP]); end for;
res := {<k!p[2], k!p[3]> : p in pts}; assert forall{p : p in pts | Valuation(p[2],pr) ge 0 and Valuation(p[3],pr) ge 0}; printf "rational points (D, x, Y): %o\n8 points on Q = 0, residue disks distinct: %o\n", pts, #res eq 8; assert #res eq 8;
// independent look at the reduction: function field of Q mod 13
K<u> := RationalFunctionField(k); Su := PolynomialRing(K); F := FunctionField(Su![K!red(c) : c in Coefficients(Q)]); printf "Q mod 13: genus %o, places of degree 1, 2: %o, %o (Hecke 21, 260); infinity <degree, e>: %o\n", Genus(F), #Places(F,1), #Places(F,2), [<Degree(P), -Valuation(F!u,P)> : P in Poles(F!u)];
Write("unipatch35/Xns31_p13_u35_Q.m", Sprintf("// X_ns^+(31), unipatch at p = 13 with (deg_y Q, deg_x Q) = (16, 35); Q monic in y, coefficients in Z[1/2][x].  x = 1/(x16 - 2) as before; y = Y of unipatch35/README.md.\nQx<x>:=PolynomialRing(Rationals()); Qxy<y>:=PolynomialRing(Qx);\nQ:=%o;\npp:=13;\n// rational points <CM discriminant, x, y>\nU35RationalPoints:=%o;\n// coordinates of y in the balanced basis b_1..b_16 of N31/balanced (polynomials in x)\nU35Coordinates:=%o;\n", Q, pts, cv) : Overwrite := true);
printf "U35_DONE cpu %o\n", Cputime(); quit;
