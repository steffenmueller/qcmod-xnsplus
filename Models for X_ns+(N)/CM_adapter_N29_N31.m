// Intrinsic supersingular j keys for N=29 and N=31, matched afresh.
// No component index, local height, polynomial family or base is cached here.
function LargeLevelCMComponentJOrder(level)
    assert level in [29,31];
    R:=QuaternionOrder(level,1);M:=BrandtModule(R);h:=Dimension(M);
    B:=ChangeRing(HeckeOperator(M,2),Integers());
    weights:=[Integers()!GramMatrix(M)[i,i]:i in [1..h]];
    F:=GF(level);P<t>:=PolynomialRing(F);
    js:=Sort([Integers()!r[1]:r in Roots(P!SupersingularPolynomial(level))]);
    assert #js eq h and h eq 3;
    Phi:=ClassicalModularPolynomial(2);
    A:=Matrix(Integers(),h,h,[Valuation(P!Evaluate(Phi,[F!a,t]),t-F!b):b in js,a in js]);
    assert &and[&+[A[i,j]:j in [1..h]] eq 3:i in [1..h]];
    jw:=[j eq 0 select 3 else (j eq 1728 mod level select 2 else 1):j in js];
    matches:=[];
    for sigma in Sym(h) do
        v:=[i^sigma:i in [1..h]];
        if [jw[i]:i in v] eq weights and Submatrix(A,v,v) eq B then Append(~matches,v);end if;
    end for;
    assert #matches eq 1;
    return [js[i]:i in matches[1]],weights;
end function;

function LargeLevelCMHorizontalIndex(H,cm)
    level:=H`level;assert level in [29,31] and #H`component_dimensions eq 3;
    key:=cm[4];assert key[1] eq level and cm[3] mod level eq key[2];
    assert KroneckerSymbol(cm[2],level) eq -1;
    js,weights:=LargeLevelCMComponentJOrder(level);
    factor:=level mod 4 eq 1 select 4 else 2;
    for i in [1..3] do
        es:=[e:e in H`edges|e[2] eq H`ordinary_count+i];
        assert #es eq H`ordinary_count and #{e[3]:e in es} eq 1;
        assert es[1][3]*(level^2-1)/factor eq weights[i];
    end for;
    hit:=[i:i in [1..3]|js[i] eq key[2] and weights[i] eq key[3]];
    assert #hit eq 1;
    return H`ordinary_count+hit[1];
end function;

function LargeLevelCMNormalizedCoefficient(H,c,cm,base)
    assert c in [1..#H`polys];
    return H`potentials[c,LargeLevelCMHorizontalIndex(H,cm)]-
        H`potentials[c,LargeLevelCMHorizontalIndex(H,base)];
end function;

function LargeLevelCMNormalizedHeight(H,c,cm,base,K : qcmod_sign)
    assert qcmod_sign in [-1,1];
    return (K!(qcmod_sign*LargeLevelCMNormalizedCoefficient(H,c,cm,base)))*Log(K!H`level);
end function;
