// Exact equation/discriminant/point checks, shared by preflight and the QC driver.
// The Bezout auxiliary s is computed by setup, not this source preflight.
assert IsPrime(pp) and IsMonic(Q);
assert Degree(Q) eq ExpectedYDegree;
assert Max([Degree(c):c in Coefficients(Q)]) eq ExpectedXDegree;
assert &and[Valuation(c,pp) ge 0:c in &cat[Coefficients(a):a in Coefficients(Q)]];
assert #PatchPointIDs eq #PatchRationalPoints and #Seqset(PatchPointIDs) eq #PatchPointIDs;
assert #Seqset(PatchRationalPoints) eq #PatchRationalPoints;
assert PatchBasePoint in PatchRationalPoints;
assert PatchPointIDs[Index(PatchRationalPoints,PatchBasePoint)] eq PatchBasePointID;
Dcheck:=Discriminant(Q);
assert Dcheck ne 0 and Valuation(LeadingCoefficient(Dcheck),pp) eq 0;
rcheck:=Dcheck div GCD(Dcheck,Derivative(Dcheck));
rcheck:=rcheck/LeadingCoefficient(rcheck);
if assigned ExpectedRadicalDegree then assert Degree(rcheck) eq ExpectedRadicalDegree; end if;
assert &and[Valuation(c,pp) ge 0:c in Coefficients(rcheck)];
k:=GF(pp); kx:=PolynomialRing(k); ky:=PolynomialRing(kx);
qcheck:=ky![kx![k!a:a in Coefficients(c)]:c in Coefficients(Q)];
rbar:=kx![k!c:c in Coefficients(rcheck)];
assert Degree(rbar) eq Degree(rcheck) and IsSquarefree(rbar);
dcheck:=Discriminant(qcheck);
assert dcheck ne 0;
assert &and[(Evaluate(rbar,a) eq 0) eq (Evaluate(dcheck,a) eq 0):a in k];
GoodResidues:=[];
for a in k do
  if Evaluate(dcheck,a) ne 0 then
    fibre:=PolynomialRing(k)![Evaluate(c,a):c in Coefficients(qcheck)];
    for root in Roots(fibre) do
      assert root[2] eq 1;
      Append(~GoodResidues,[Integers()!a,Integers()!root[1]]);
    end for;
  end if;
end for;
assert #GoodResidues eq ExpectedGoodDisks;
for P in PatchRationalPoints do
  assert #P eq 2 and &and[Valuation(a,pp) ge 0:a in P];
  assert Evaluate(Evaluate(Q,P[2]),P[1]) eq 0;
  assert Evaluate(dcheck,k!P[1]) ne 0;
  assert [Integers()!(k!a):a in P] in GoodResidues;
end for;
// Distinct residue disks: one fitting equation per nonbase point and correspondence.
assert #Seqset([[k!a:a in P]:P in PatchRationalPoints]) eq #PatchRationalPoints;
printf "G28_MODEL_PASS patch=%o p=%o deg_y=%o deg_x=%o deg_r=%o good_disks=%o rational_points=%o\n",
  PatchName,pp,Degree(Q),ExpectedXDegree,Degree(rcheck),#GoodResidues,#PatchRationalPoints;
