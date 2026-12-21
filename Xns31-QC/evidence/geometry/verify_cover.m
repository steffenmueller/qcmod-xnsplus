// Exact geometry of the U35 chart of X_ns^+(31) at 13. Run from this directory.
// (a) algebra_check.m: the balanced basis is a maximal order over Q, at
//     infinity and at 13; charpoly(y)=Q; genus 28; x=infinity unramified.
// (b) The same algebra contains Y64 with the characteristic polynomial of the
//     (16,64) equation, which was proved on X_ns^+(31) by exact q-expansions
//     (provenance/exact_f.py). So Q is a plane model of X_ns^+(31).
// (c) Over F_13: genus 28, 21 rational and 260 quadratic places (the Hecke
//     counts); every rational place lies over r!=0; infinity is three
//     unramified places of degrees 3, 5, 8, so no rational disk is omitted.
SetColumns(0);SetNthreads(1);SetSeed(1);t0:=Cputime();
load "models/patch.m";load "models/points.m";load "models/algebra.m";
load "algebra_check.m";
assert algebra_check_ok;
load "models/unipatch64.m";
L64:=LeadingCoefficient(Unipatch64F);assert Degree(Unipatch64F) eq algn and Degree(L64) eq 2;
Yv:=[Qx|0:i in [1..algn]];
for c in Unipatch64Coordinates do Yv[c[1]]+:=c[3]*x^c[2];end for;
MY64:=&+[Yv[k]*algM[k]:k in [1..algn]];
chi64:=CharacteristicPolynomial(MY64);
assert Coefficient(chi64,algn) eq 1;
assert &and[Coefficient(chi64,j) eq Coefficient(Unipatch64F,j)*L64^(algn-1-j):j in [0..algn-1]];
printf "PROVED_EQUATION_LINK_PASS degrees=(%o,%o) leading=%o cpu=%o\n",algn,
  Max([Degree(c):c in Coefficients(Unipatch64F)]),L64,Cputime(t0);
k:=GF(13);kx<u>:=RationalFunctionField(k);R<Z>:=PolynomialRing(kx);
px:=PolynomialRing(k);red:=func<c|px![k!a:a in Coefficients(c)]>;
FF<z>:=FunctionField(R![kx!red(Coefficient(Q,j)):j in [0..Degree(Q)]]);
xx:=FF!u;
assert Genus(FF) eq 28;
places:=Places(FF,1);assert #places eq 21 and #Places(FF,2) eq 260;
kz:=PolynomialRing(px);qbar:=kz![red(Coefficient(Q,j)):j in [0..Degree(Q)]];
delta:=Discriminant(qbar);assert delta ne 0;
residues:=[];
for P in places do
  assert Valuation(xx,P) ge 0 and Valuation(z,P) ge 0;
  a:=k!Evaluate(xx,P);b:=k!Evaluate(z,P);
  assert Evaluate(delta,a) ne 0;
  fib:=px![Evaluate(c,a):c in Coefficients(qbar)];
  assert Degree(fib) eq 16 and Evaluate(fib,b) eq 0 and Evaluate(Derivative(fib),b) ne 0;
  Append(~residues,[Integers()!a,Integers()!b]);
end for;
assert #Seqset(residues) eq 21;
poles,mults:=Support(PoleDivisor(Divisor(xx)));
assert &and[e eq 1:e in mults] and Sort([Degree(P):P in poles]) eq [3,5,8];
printf "GOOD_DISKS %o\n",Sort(residues);
printf "XNS31_P13_COVER_PASS genus=28 points=21 quadratic_places=260 good=21 infinity_degrees=[3,5,8] all_e1=true cpu=%o\n",Cputime()-t0;
quit;
