// Exact point audit for the U35 chart. Run from this directory.
// For each point the fibre homomorphism of the balanced algebra is computed
// exactly from (x,y); it must be a ring homomorphism to Q, and its value on
// Y64 must be the recorded point of the (16,64) chart, whose eight points were
// computed from the CM points on the canonical model (provenance/).
SetColumns(0);SetNthreads(1);SetSeed(1);t0:=Cputime();
load "models/patch.m";load "models/points.m";load "models/algebra.m";load "models/unipatch64.m";
n:=#AlgebraPoles;
M:=[ZeroMatrix(Qx,n,n):i in [1..n]];
for i in [1..n] do M[1][i,i]:=1;M[i][1,i]:=1;end for;
for c in AlgebraTable do
  M[c[1]][c[2],c[3]]+:=c[5]*x^c[4];
  if c[1] ne c[2] then M[c[2]][c[1],c[3]]+:=c[5]*x^c[4];end if;
end for;
MY:=&+[AlgebraYCoordinates[k]*M[k]:k in [1..n]];
V:=ZeroMatrix(Qx,n,n);v:=Matrix(Qx,1,n,[Qx|1] cat [Qx|0:i in [2..n]]);
for i in [1..n] do for k in [1..n] do V[i,k]:=v[1,k];end for;v:=v*MY;end for;
Yv:=[Qx|0:i in [1..n]];
for c in Unipatch64Coordinates do Yv[c[1]]+:=c[3]*x^c[2];end for;
L64:=LeadingCoefficient(Unipatch64F);
D:=Discriminant(Q);r:=D div GCD(D,Derivative(D));r/:=LeadingCoefficient(r);
assert Valuation(LeadingCoefficient(D),13) eq 0 and Degree(r) eq ExpectedRadicalDegree;
assert &and[Valuation(c,13) ge 0:c in Coefficients(r)|c ne 0];
k13:=GF(13);S13:=PolynomialRing(k13);rb:=S13![k13!c:c in Coefficients(r)];
assert Degree(rb) eq Degree(r) and IsSquarefree(rb);
assert #PatchRationalPoints eq 8 and #PatchPointIDs eq 8;
disks:=[];
for i in [1..8] do
  P:=PatchRationalPoints[i];a:=P[1];b:=P[2];
  assert Valuation(a,13) ge 0 and Valuation(b,13) ge 0;
  assert Evaluate(Evaluate(Q,b),a) eq 0;
  Va:=Matrix(Rationals(),n,n,[Evaluate(c,a):c in Eltseq(V)]);
  assert Determinant(Va) ne 0;
  // V(a)*(b_1(P),...,b_16(P))^t=(1,b,...,b^15)^t
  bp:=Solution(Transpose(Va),Vector(Rationals(),[b^j:j in [0..n-1]]));
  assert bp[1] eq 1;
  for s in [1..n] do for t in [1..n] do
    assert bp[s]*bp[t] eq &+[Evaluate(M[s][t,k],a)*bp[k]:k in [1..n]];
  end for;end for;
  Y64:=&+[Evaluate(Yv[k],a)*bp[k]:k in [1..n]];
  q:=Unipatch64Points[i];
  assert PatchPointIDs[i] eq "CM" cat IntegerToString(q[1]) and q[2] eq a;
  assert Evaluate(Evaluate(Unipatch64F,q[3]),a) eq 0;
  assert Y64 eq Evaluate(L64,a)*q[3];
  assert Evaluate(rb,k13!a) ne 0;
  Append(~disks,[Integers()!(k13!c):c in P]);
  printf "POINT id=%o point=%o disk=%o y64=%o\n",PatchPointIDs[i],P,disks[i],q[3];
end for;
assert #Seqset(disks) eq 8;
assert PatchBasePoint eq PatchRationalPoints[1] and PatchBasePointID eq PatchPointIDs[1];
printf "XNS31_P13_POINTS_PASS points=8 distinct_disks=8 base=%o fitting=7 cpu=%o\n",PatchBasePointID,Cputime()-t0;
quit;
