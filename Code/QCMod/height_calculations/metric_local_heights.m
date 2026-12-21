// Exact graph potentials in the convention of the corrected Betts--Dogra
// formula in the accompanying draft: Delta f = -f'' ds - sum(outgoing f') delta.
// A toric coefficient a on an edge therefore means f''=-a. Edge lengths
// MUST use v_N(N)=1. No fit to rational-point heights enters this calculation.
function MetricHeightPotential(traces, edges, densities, base_vertex)
    K:=Rationals(); nv:=#traces;
    assert #edges eq #densities and base_vertex in [1..nv];
    L:=ZeroMatrix(K,nv,nv); rhs:=Vector(K,traces);
    for i in [1..#edges] do
        u,v,len:=Explode(edges[i]); a:=densities[i];
        assert len gt 0 and u ne v;
        L[u,u]+:=1/len; L[v,v]+:=1/len;
        L[u,v]-:=1/len; L[v,u]-:=1/len;
        rhs[u]+:=a*len/2; rhs[v]+:=a*len/2;
    end for;
    assert &+Eltseq(rhs) eq 0; // full trace zero, including the graph part
    assert Rank(L) eq nv-1;
    gauge:=ZeroMatrix(K,nv,1); gauge[base_vertex,1]:=1;
    values:=Solution(HorizontalJoin(L,gauge),Vector(K,Eltseq(rhs) cat [0]));
    assert values*L eq rhs and values[base_vertex] eq 0;
    // Independently recover every vertex coefficient from the edge slopes.
    recovered:=Vector(K,[0:i in [1..nv]]);
    for i in [1..#edges] do
        u,v,len:=Explode(edges[i]); a:=densities[i];
        slope:=(values[v]-values[u])/len+a*len/2;
        recovered[u]-:=slope; recovered[v]+:=slope-a*len;
    end for;
    assert recovered eq Vector(K,traces);
    return values;
end function;
