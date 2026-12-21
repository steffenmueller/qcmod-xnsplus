// Independent fresh computation with the later asserted metric-height API.
// No p-adic QC, model geometry or cohomology is computed here.
SetSeed(271828);
SetNthreads(1);
SetColumns(0); SetMemoryLimit(2*2^30);
load "LocalHeights_nsplus_metric.m";
load "prepared_exact.m";
start:=Cputime();
vmajor,vminor,vpatch:=GetVersion();
printf "VERIFY_VERSION magma=%o.%o-%o threads=1\n",vmajor,vminor,vpatch;
assert LocalHeightsOperatorNormalization() eq "monic_trace_zero";
assert Xns31HeightLevel eq 31 and Xns31HeightHeckePrime eq 13;
T,ordinary:=ModularData(31,13);
mp:=MinimalPolynomial(T);
cp:=CharacteristicPolynomial(T);
assert Nrows(T) eq 28;
assert mp eq Parent(mp)!Xns31T13MinimalPolynomial;
assert cp eq Parent(cp)!Xns31T13CharacteristicPolynomial;
assert Degree(mp) eq 28 and IsSquarefree(mp);
assert Trace(T) eq -7;  // 13+1+7=21 points over F_13
assert Valuation(Determinant(T),13) eq 0;
// The Hecke operator is semisimple, so the repeated eigenspace formula is
// exact: deg(f)*m*(m+1)/2 per irreducible factor of multiplicity m.
pairing_dim:=&+[Integers()|Degree(t[1])*t[2]*(t[2]+1) div 2:t in Factorization(cp)];
assert pairing_dim eq 28 and pairing_dim eq Xns31HeightPairingDimension;
polys:=[QQx!f:f in Xns31ZeroAwayPolynomials];
assert #polys eq 25;
assert [Degree(f):f in polys] eq [3..27];
assert &and[LeadingCoefficient(f) eq 1:f in polys];
assert &and[&and[Valuation(c,13) ge 0:c in Coefficients(f)]:f in polys];
common_factor:=QQx!mp;
for f in polys do common_factor:=GCD(common_factor,f);end for;
print "VERIFY_COMMON_HECKE_FACTOR",common_factor;
assert common_factor eq 1;
// T_13 is cyclic modulo 13 (squarefree reduction), so no congruences at 13.
assert IsSquarefree(PolynomialRing(GF(13))!mp);
assert Degree(MinimalPolynomial(Matrix(GF(13),28,28,[GF(13)!c:c in Eltseq(T)]))) eq 28;
bound:=27;
toric,ord,ss,traces,edge_labels,sizes,lengths:=LocalHeightPowerVectors(31,13,bound);
assert traces[1] eq 56;
coeffrows:=Matrix(Rationals(),#polys,bound+1,
    &cat[[Coefficient(f,i):i in [0..bound]]:f in polys]);
assert Rank(coeffrows) eq 25;
assert coeffrows*Transpose(Xns31HeightConstraintMatrix) eq 0;
for f in polys do
    a:=[Coefficient(f,i):i in [0..bound]];
    vt:=&+[RSpace(Rationals(),Ncols(toric[1]))|a[i+1]*toric[i+1]:i in [0..bound]];
    vo:=&+[RSpace(Rationals(),Ncols(ord[1]))|a[i+1]*ChangeRing(ord[i+1],Rationals()):i in [0..bound]];
    vs:=&+[RSpace(Rationals(),Ncols(ss[1]))|a[i+1]*ChangeRing(ss[i+1],Rationals()):i in [0..bound]];
    tf:=&+[Rationals()|a[i+1]*traces[i+1]:i in [0..bound]];
    assert IsZero(vt) and IsZero(vo) and IsZero(vs) and tf eq 0;
    values,vertices,edge_polynomials,edges:=LocalHeightsFromVectors(31,lengths,vt,vo,vs);
    assert IsZero(values) and IsZero(vertices);
    assert &and[IsZero(h):h in edge_polynomials];
    assert Trace(Evaluate(f,T)) eq 0;
end for;
image_rows:=Matrix(Rationals(),#polys,28^2,&cat[Eltseq(Evaluate(f,T)):f in polys]);
assert Rank(image_rows) eq 25;
// Reconstruct every constraint row directly from the independently generated
// power vectors. Row order is intrinsic to this fresh computation; compare
// kernel equality, which does not depend on component permutation.
fresh_rows:=[];
for v in [*toric,ord,ss*] do
    for j in [1..Ncols(v[1])] do
        Append(~fresh_rows,[Rationals()|v[i+1][j]:i in [0..bound]]);
    end for;
end for;
Append(~fresh_rows,[Rationals()|a:a in traces]);
M:=Matrix(Rationals(),#fresh_rows,bound+1,&cat fresh_rows);
assert Rank(M) eq 3;
assert coeffrows*Transpose(M) eq 0;
assert RowSpace(M) eq RowSpace(Xns31HeightConstraintMatrix);
printf "VERIFY_FRESH constraints_rank=%o polynomial_rank=%o pairing_dimension=%o cpu=%o\n",
    Rank(M),Rank(image_rows),pairing_dim,Cputime()-start;
print "VERIFY_FULL_METRIC_HEIGHTS vertices=zero edges=zero full_trace=zero";
print "XNS31_P13_HEIGHT_PASS";
print "XNS31_P13_ZERO_AWAY_INDEPENDENT_VERIFICATION_PASS";
quit;
