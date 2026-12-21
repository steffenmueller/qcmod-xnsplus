// Resolve factual N=23/CM_points.txt keys against a freshly computed graph.
// No historical component index, height, correspondence or base is stored.
function N23CMHorizontalIndex(H,cm)
    assert H`level eq 23 and #H`component_dimensions eq 3;
    key:=cm[4];assert key[1] eq 23 and cm[3] mod 23 eq key[2];
    assert KroneckerSymbol(cm[2],23) eq -1;
    assert key in [<23,0,3>,<23,3,2>,<23,19,1>];
    // BrandtData(23,ell) uses lengths 2*w/(23^2-1), repeated for
    // the one ordinary vertex, and weights w=|Aut(E)/{+1,-1}|.
    weights:=[];
    for i in [1..3] do
        es:=[e:e in H`edges|e[2] eq H`ordinary_count+i];
        assert #es eq H`ordinary_count and #{e[3]:e in es} eq 1;
        Append(~weights,es[1][3]*(23^2-1)/2);
    end for;
    assert Seqset(weights) eq {Rationals()|1,2,3};
    hit:=[i:i in [1..3]|weights[i] eq key[3]];assert #hit eq 1;
    return H`ordinary_count+hit[1];
end function;

function N23CMNormalizedCoefficient(H,c,cm,base)
    assert c in [1..#H`polys];
    return H`potentials[c,N23CMHorizontalIndex(H,cm)]-
        H`potentials[c,N23CMHorizontalIndex(H,base)];
end function;

function N23CMNormalizedHeight(H,c,cm,base,K : qcmod_sign)
    // A production caller must establish its sign convention independently.
    // This helper does not calibrate a sign from fitted or reserved points.
    assert qcmod_sign in [-1,1];
    return (K!(qcmod_sign*N23CMNormalizedCoefficient(H,c,cm,base)))*Log(K!23);
end function;
