// Local-height graph data for X_ns^+(level). Load with the engine directory
// Code/QCMod as the working directory.
// The original quaternionic implementation is an unchanged, hashed copy at
// Code/LocalHeights_nsplus.m.
load "../LocalHeights_nsplus.m";
load "metric_local_heights.m";

NsPlusHeightGraphRF:=recformat<level,hecke_prime,genus,polys,component_dimensions,
    ordinary_count,edges,edge_densities,vertex_traces,potentials,base_vertex>;

function NsPlusLocalHeightGraph(level,ell : polys:=[],base_vertex:=1)
    // This computes the potential on the ENTIRE geometric reduction graph.
    // Retraction of Q_level-points is separate geometric input; the list of
    // vertex values alone is not automatically the full local-height image.
    full_hecke,ordinary_hecke:=ModularData(level,ell);
    g:=Nrows(full_hecke);
    if #polys eq 0 then
        polys:=[x^i-Trace(full_hecke^i)/g:i in [1..g-1]];
    end if;
    assert #polys gt 0;
    bound:=Maximum([Degree(f):f in polys]);
    graph,lengths,special,sizes:=BrandtData(level,ell);
    toric,ordinary,ss,full,labels,sizes2:=LocalHeightPowerVectors(level,ell,bound);
    assert sizes eq sizes2 and full[1] eq 2*g;
    toric:=[Vector(Rationals(),Eltseq(v)):v in toric];
    ordinary:=[Vector(Rationals(),Eltseq(v)):v in ordinary];
    ss:=[Vector(Rationals(),Eltseq(v)):v in ss];
    no:=#Eltseq(ordinary[1]); ns:=#sizes;
    edges:=[* *]; indices:=[];
    // Explicit loops avoid relying on multi-index comprehension ordering.
    for i in [1..ns] do
        for o in [1..no] do
            j:=no*(i-1)+o;
            Append(~edges,<o,no+i,lengths[j]>); Append(~indices,j);
        end for;
    end for;
    densities:=[]; traces:=[]; potentials:=[];
    for f in polys do
        cs:=[Coefficient(f,i):i in [0..bound]];
        assert &+[cs[i+1]*full[i+1]:i in [0..bound]] eq 0;
        a:=&+[cs[i+1]*toric[i+1]:i in [0..bound]];
        tv:=&+[cs[i+1]*ordinary[i+1]:i in [0..bound]];
        sv:=&+[cs[i+1]*ss[i+1]:i in [0..bound]];
        v:=Eltseq(tv) cat Eltseq(sv);
        d:=[a[j]:j in indices];
        value:=MetricHeightPotential(v,edges,d,base_vertex);
        Append(~densities,d); Append(~traces,v); Append(~potentials,Eltseq(value));
    end for;
    return rec<NsPlusHeightGraphRF|level:=level,hecke_prime:=ell,genus:=g,
        polys:=polys,component_dimensions:=sizes,ordinary_count:=no,
        edges:=edges,edge_densities:=densities,vertex_traces:=traces,
        potentials:=potentials,base_vertex:=base_vertex>;
end function;

function NsPlusHeightAtEdge(H,c,e,s)
    // Return the rational coefficient of log_p(level), at arc-length s from
    // the edge's first endpoint. Endpoints agree exactly with the vertex data.
    u,v,len:=Explode(H`edges[e]); assert 0 le s and s le len;
    a:=H`edge_densities[c,e]; A:=H`potentials[c,u]; B:=H`potentials[c,v];
    return A+((B-A)/len+a*len/2)*s-a*s^2/2;
end function;

function NsPlusHeightAtVertex(H,c,v,K)
    // Geometric convention: the graph potential times +log_p(level).
    return (K!H`potentials[c,v])*Log(K!H`level);
end function;

function QCModNsPlusAwayAtVertex(H,c,v,K : convention_scale:=-1)
    // Adapter for the mixed-extension height() convention in this QCMod copy.
    // The sign -1 is the one in h_N(x) = -f(red(x))*log_p(N), the Betts--Dogra
    // formula as stated in Balakrishnan-Mueller-Vonk, "Local heights on non-split
    // Cartan modular curves". No correspondence-dependent or point-dependent fitting
    // factor is permitted. Keep the geometric graph data themselves unchanged.
    assert convention_scale in [Rationals()|1,-1];
    return convention_scale*NsPlusHeightAtVertex(H,c,v,K);
end function;
