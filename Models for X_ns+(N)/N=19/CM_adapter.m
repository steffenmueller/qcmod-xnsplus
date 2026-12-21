// Resolve factual N=19/CM_points.txt keys against a freshly computed graph.
// No historical component index, height, correspondence or base is stored.
function N19CMHorizontalIndex(H,cm)
    assert H`level eq 19 and #H`component_dimensions eq 2;
    key:=cm[4];assert key[1] eq 19 and cm[3] mod 19 eq key[2];
    assert KroneckerSymbol(cm[2],19) eq -1;
    assert key in [<19,18,2>,<19,7,1>];
    // BrandtData(19,ell) uses lengths 2*w/(19^2-1), repeated for
    // the one ordinary vertex, and weights w=|Aut(E)/{+1,-1}|.
    weights:=[];
    for i in [1..2] do
        es:=[e:e in H`edges|e[2] eq H`ordinary_count+i];
        assert #es eq H`ordinary_count and #{e[3]:e in es} eq 1;
        Append(~weights,es[1][3]*(19^2-1)/2);
    end for;
    assert Seqset(weights) eq {Rationals()|1,2};
    hit:=[i:i in [1..2]|weights[i] eq key[3]];assert #hit eq 1;
    return H`ordinary_count+hit[1];
end function;

function N19CMNormalizedCoefficient(H,c,cm,base)
    assert c in [1..#H`polys];
    return H`potentials[c,N19CMHorizontalIndex(H,cm)]-
        H`potentials[c,N19CMHorizontalIndex(H,base)];
end function;

function N19CMNormalizedHeight(H,c,cm,base,K : qcmod_sign)
    // A production caller must establish its sign convention independently.
    // This helper does not calibrate a sign from fitted or reserved points.
    assert qcmod_sign in [-1,1];
    return (K!(qcmod_sign*N19CMNormalizedCoefficient(H,c,cm,base)))*Log(K!19);
end function;
