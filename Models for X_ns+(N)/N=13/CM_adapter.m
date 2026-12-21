// Consume the factual N=13/CM_points.txt table with a freshly computed
// NsPlusLocalHeightGraph. Never reads a saved height or correspondence list.
// cm=<stable ID,discriminant,j,<level,supersingular j,coarse automorphism order>>.
function N13CMHorizontalIndex(H,cm)
    assert H`level eq 13 and cm[4] eq <13,5,1>;
    assert cm[3] mod 13 eq 5 and KroneckerSymbol(cm[2],13) eq -1;
    // The fresh component list, not an archived vector ordering, resolves C_1.
    assert #H`component_dimensions eq 1;
    return H`ordinary_count+1;
end function;

function N13CMNormalizedCoefficient(H,c,cm,base)
    assert c in [1..#H`polys];
    index:=N13CMHorizontalIndex(H,cm);
    base_index:=N13CMHorizontalIndex(H,base);
    return H`potentials[c,index]-H`potentials[c,base_index];
end function;

function N13CMNormalizedHeight(H,c,cm,base,K : qcmod_sign:=1)
    assert qcmod_sign in [-1,1];
    // For N13 the coefficient is exactly zero for every base choice. Hence
    // either sign gives the same value; no calibration against points occurs.
    a:=N13CMNormalizedCoefficient(H,c,cm,base);
    return (K!(qcmod_sign*a))*Log(K!13);
end function;
