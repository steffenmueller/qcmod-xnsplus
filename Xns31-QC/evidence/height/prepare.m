// Fresh exact zero-away-height preparation for X_ns^+(31), Hecke T_13.
// Run from this diagnostic directory; no QC/cohomology computation is started.
SetSeed(314);
SetNthreads(1);
SetColumns(0); SetMemoryLimit(2*2^30);
load "LocalHeights_nsplus_original.m";
start:=Cputime();
vmajor,vminor,vpatch:=GetVersion();
printf "PREP_VERSION magma=%o.%o-%o threads=1 level=31 hecke_prime=13\n",vmajor,vminor,vpatch;
T,ordinary:=ModularData(31,13);
assert Nrows(T) eq 28;
mp:=MinimalPolynomial(T);
cp:=CharacteristicPolynomial(T);
assert IsZero(Evaluate(mp,T));
assert IsSquarefree(mp);
fac:=Factorization(cp);
pairing_dim:=&+[Integers()|Degree(t[1])*t[2]*(t[2]+1) div 2:t in fac];
assert pairing_dim eq 28;
printf "PREP_HECKE genus=%o minpoly_degree=%o pairing_dimension=%o trace=%o cpu=%o\n",
    Nrows(T),Degree(mp),pairing_dim,Trace(T),Cputime()-start;
print "MINPOLY",mp;
print "CHARPOLY_FACTORIZATION",fac;
bound:=Degree(mp)-1;
M,labels:=LocalHeightConstraintMatrix(31,13,bound);
assert Ncols(M) eq bound+1;
K:=IntegerKernel(M);
assert K*Transpose(M) eq 0;
printf "PREP_CONSTRAINTS rows=%o columns=%o rank=%o kernel_dimension=%o cpu=%o\n",
    Nrows(M),Ncols(M),Rank(M),Nrows(K),Cputime()-start;
// Select a monic basis with the smallest possible increasing degrees. All
// degrees are below minpoly(T), so independent coefficient vectors are also
// independent correspondences. Verify the latter directly as a second check.
polys:=[];
rows:=ZeroMatrix(Rationals(),0,bound+1);
for d in [0..bound] do
    Md:=Submatrix(M,1,1,Nrows(M),d+1);
    Kd:=IntegerKernel(Md);
    for v in Rows(Kd) do
        f:=&+[QQx|v[i+1]*x^i:i in [0..d]];
        assert f ne 0;
        f/:=LeadingCoefficient(f);
        fv:=Vector(Rationals(),[Coefficient(f,i):i in [0..bound]]);
        trial:=VerticalJoin(rows,Matrix(Rationals(),1,bound+1,Eltseq(fv)));
        if Rank(trial) gt Nrows(rows) then
            Append(~polys,f);
            rows:=trial;
        end if;
    end for;
end for;
assert #polys eq Nrows(K);
assert rows*Transpose(M) eq 0;
images:=[Evaluate(f,T):f in polys];
assert &and[Trace(A) eq 0:A in images];
assert &and[not IsZero(A):A in images];
image_rows:=Matrix(Rationals(),#images,28^2,&cat[Eltseq(A):A in images]);
assert Rank(image_rows) eq #polys;
assert &and[Degree(f) lt Degree(mp):f in polys];
assert &and[&and[GCD(Denominator(c),13) eq 1:c in Coefficients(f)]:f in polys];
printf "PREP_POLYNOMIALS count=%o degrees=%o image_rank=%o coefficient_rank=%o cpu=%o\n",
    #polys,[Degree(f):f in polys],Rank(image_rows),Rank(rows),Cputime()-start;
print "ANNIHILATING_POLYNOMIALS",polys;
out:=Open("prepared_exact.m","w");
fprintf out,"// Fresh exact output from prepare.m; validated independently by verify.m.\n";
fprintf out,"Xns31HeightLevel:=31; Xns31HeightHeckePrime:=13;\n";
fprintf out,"Xns31HeightGenus:=28; Xns31HeightPairingDimension:=28;\n";
fprintf out,"Xns31HeightPolynomialRing<t>:=PolynomialRing(Rationals());\n";
fprintf out,"Xns31T13MinimalPolynomial:=Xns31HeightPolynomialRing!%o;\n",Coefficients(mp);
fprintf out,"Xns31T13CharacteristicPolynomial:=Xns31HeightPolynomialRing!%o;\n",Coefficients(cp);
fprintf out,"Xns31ZeroAwayPolynomials:=[Xns31HeightPolynomialRing|";
for i in [1..#polys] do
    if i gt 1 then fprintf out,",";end if;
    fprintf out,"%o",Coefficients(polys[i]);
end for;
fprintf out,"];\n";
fprintf out,"Xns31T13:=Matrix(Rationals(),28,28,%o);\n",Eltseq(T);
fprintf out,"Xns31HeightConstraintMatrix:=Matrix(Rationals(),%o,%o,%o);\n",
    Nrows(M),Ncols(M),Eltseq(M);
fprintf out,"Xns31HeightConstraintLabels:=[";
for i in [1..#labels] do
    if i gt 1 then fprintf out,",";end if;
    fprintf out,"\"%o\"",labels[i];
end for;
fprintf out,"];\n";
Flush(out);
meta:=Open("prepared_summary.json","w");
fprintf meta,"{\n";
fprintf meta,"  \"level\":31,\"prime\":13,\"genus\":28,\"pairing_dimension\":28,\n";
fprintf meta,"  \"minimal_polynomial_degree\":%o,\"constraint_rows\":%o,\"constraint_rank\":%o,\n",
    Degree(mp),Nrows(M),Rank(M);
fprintf meta,"  \"polynomial_count\":%o,\"polynomial_degrees\":%o,\"image_rank\":%o,\n",
    #polys,[Degree(f):f in polys],Rank(image_rows);
fprintf meta,"  \"all_local_height_vectors_zero\":true,\"full_trace_zero\":true,\n";
fprintf meta,"  \"cpu_seconds\":%o,\"status\":\"PASS\"\n}\n",Cputime()-start;
Flush(meta);
print "XNS31_P13_ZERO_AWAY_PREPARATION_PASS";
quit;
