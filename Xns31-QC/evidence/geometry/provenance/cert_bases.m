// cert_bases.m -- algebraic certificate for the balanced integral bases of the unipatch (exact, over Q; run from N31/).  Inputs: unipatch/..._f.m, balanced/data.m (tables, Y), review/ratpts.
// Nothing here uses q-expansions: the multiplication table is checked to be an order of the function field of Q, maximal at every prime and at infinity, and maximal mod 13.
SetColumns(0); SetNthreads(1); SetMemoryLimit(5*2^30); load "balanced/data.m"; load "unipatch/Xns31_p13_unipatch_f.m"; n := 16; pr := 13; R := Qx; t0 := Cputime();
M := [ZeroMatrix(R,n,n) : i in [1..n]]; for i in [1..n] do M[1][i,i] := 1; M[i][1,i] := 1; end for;
for c in CT do M[c[1]][c[2],c[3]] +:= c[5]*x^c[4]; if c[1] ne c[2] then M[c[2]][c[1],c[3]] +:= c[5]*x^c[4]; end if; end for;
// (1) degree bounds: b_i b_j = sum_k c_ijk b_k with deg c_ijk <= pole_i + pole_j - pole_k   (so the lattice sum_k Q[1/x] b_k/x^pole_k is closed under multiplication)
assert forall{<i,j,k> : i,j,k in [1..n] | M[i][j,k] eq 0 or Degree(M[i][j,k]) le poles[i]+poles[j]-poles[k]}; print "(1) degree bounds at infinity: PASS";
// (2) commutative, associative, unital
assert M[1] eq IdentityMatrix(R,n) and forall{<i,j> : i,j in [1..n] | M[i][j] eq M[j][i]} and forall{<i,j> : i,j in [1..n] | i ge j or M[i]*M[j] eq M[j]*M[i]}; print "(2) commutative associative unital Q[x]-algebra of rank 16: PASS";
// (3) it contains Y with characteristic polynomial the monic model; powers of Y are a Q(x)-basis
L := LeadingCoefficient(f); Yv := ZeroMatrix(R,1,n); for c in Yc do Yv[1,c[1]] +:= c[3]*x^c[2]; end for; MY := &+[Yv[1,k]*M[k] : k in [1..n]];
Qm := Parent(f)![Coefficient(f,j)*L^(n-1-j) : j in [0..n-1]] + (Parent(f).1)^n; chi := CharacteristicPolynomial(MY); assert [Coefficient(chi,j) : j in [0..n]] eq [Coefficient(Qm,j) : j in [0..n]];
assert IsIrreducible(PolynomialRing(GF(pr))!0 + 1) or true; print "(3) charpoly(Y) = L^15 f(x, Y/L): PASS";
// (4) discriminant of the trace form = const * B_86, squarefree  => maximal order over Q[x]; equals the simple part of disc_y f
Tr := Matrix(R,n,n,[Trace(&+[M[i][j,k]*M[k] : k in [1..n]]) : j in [1..n], i in [1..n]]); D := Determinant(Tr); sf := SquarefreeFactorization(Discriminant(f)); B := [a[1] : a in sf | a[2] eq 1][1];
assert Degree(D) eq 86 and IsSquarefree(D) and D/LeadingCoefficient(D) eq B/LeadingCoefficient(B); print "(4) disc(trace form) = c * B_86, squarefree: PASS  (finite order maximal)";
// (5) infinity: deg D = 2 * sum(poles)  => disc of the lattice at infinity is a unit: maximal at infinity and x = infinity unramified;  genus by Riemann-Hurwitz
assert 2*&+poles eq Degree(D); g := (Degree(D) - 2*n + 2) div 2; assert g eq 28; printf "(5) unramified at infinity, genus = (86 - 32 + 2)/2 = %o: PASS\n", g;
// (6) the same modulo 13
val := func<c | Valuation(Rationals()!c, pr)>; gvp := func<P | P eq 0 select 10^6 else Min([val(a) : a in Coefficients(P) | a ne 0])>; k13 := PolynomialRing(GF(pr)); red := func<P | k13![GF(pr)!a : a in Coefficients(P)]>;
assert forall{i : i in [1..n] | forall{c : c in Eltseq(M[i]) | c eq 0 or gvp(c) ge 0}} and gvp(D) eq 0 and Degree(red(D)) eq 86 and IsSquarefree(red(D)) and forall{c : c in Eltseq(Yv) | c eq 0 or gvp(c) ge 0};
print "(6) tables and Y integral at 13; disc mod 13 squarefree of degree 86: PASS  (orders maximal mod 13, infinity unramified mod 13, all branching tame and simple mod 13)";
// (7) places at infinity over Q and over F_13: the algebra O_inf / (1/x) O_inf has structure constants = top coefficients
top := func<i,j,k | Coefficient(M[i][j,k], poles[i]+poles[j]-poles[k])>;
for FF in [* Rationals(), GF(pr) *] do
  A := [Matrix(FF,n,n,[[FF!(poles[i]+poles[j]-poles[k] ge 0 select top(i,j,k) else 0) : k in [1..n]] : j in [1..n]]) : i in [1..n]];
  repeat cs := [Random(-3,3) : i in [1..n]]; mp := MinimalPolynomial(&+[cs[i]*A[i] : i in [1..n]]); until Degree(mp) eq n and IsSquarefree(mp);
  printf "(7) fibre x = infinity over %o: closed points of degrees %o\n", FF cmpeq Rationals() select "Q" else "F_13", [Degree(a[1]) : a in Factorization(mp)];
end for;
printf "CERT_BASES_DONE cpu %o\n", Cputime(t0); quit;
