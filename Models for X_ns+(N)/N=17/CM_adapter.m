// Resolve factual N=17/CM_points.txt keys against a freshly computed graph.
// No historical component index, height, correspondence or base is stored.
function N17CMHorizontalIndex(H,cm)
    assert H`level eq 17 and #H`component_dimensions eq 2;
    key:=cm[4];assert key[1] eq 17 and cm[3] mod 17 eq key[2];
    assert KroneckerSymbol(cm[2],17) eq -1;
    assert key in [<17,0,3>,<17,8,1>];
    // BrandtData(17,ell) uses lengths 4*w/(17^2-1), repeated for
    // the two ordinary vertices, and weights w=|Aut(E)/{+1,-1}|.
    weights:=[];
    for i in [1..2] do
        es:=[e:e in H`edges|e[2] eq H`ordinary_count+i];
        assert #es eq H`ordinary_count and #{e[3]:e in es} eq 1;
        Append(~weights,es[1][3]*(17^2-1)/4);
    end for;
    assert Seqset(weights) eq {Rationals()|1,3};
    hit:=[i:i in [1..2]|weights[i] eq key[3]];assert #hit eq 1;
    return H`ordinary_count+hit[1];
end function;

function N17CMNormalizedCoefficient(H,c,cm,base)
    assert c in [1..#H`polys];
    return H`potentials[c,N17CMHorizontalIndex(H,cm)]-
        H`potentials[c,N17CMHorizontalIndex(H,base)];
end function;

function N17CMNormalizedHeight(H,c,cm,base,K : qcmod_sign)
    // A production caller must establish its sign convention independently.
    // This helper does not calibrate a sign from fitted or reserved points.
    assert qcmod_sign in [-1,1];
    return (K!(qcmod_sign*N17CMNormalizedCoefficient(H,c,cm,base)))*Log(K!17);
end function;
