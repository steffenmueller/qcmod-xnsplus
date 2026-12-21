////////////////////////////////////////////////////////////
// Hybrid local-splitting Hodge filtration implementation //
////////////////////////////////////////////////////////////

// The original placewise implementation expands directly at non-rational
// places of a function field over Q.  In Magma, initializing those
// completions can be much slower than doing arithmetic in a modest number
// field.  Here each original place P is handled over an optimized
// presentation of k(P), where a degree-one place above P is selected
// explicitly.  All correspondence-independent series are cached, while the
// linear systems are still solved over Q using coefficient coordinates.

hodge_hybrid_extension_format:=recformat<
  K,key,C,cfe,morphism,infplaces,xC,yC>;

hodge_hybrid_ambient_format:=recformat<
  Q,g,d,r,W0,basis,FF,Qx,bpt,prec,guard_digits,
  infplaces,infpoints,
  local_fields,local_places,local_coordinate_degrees,
  raw_degrees,raw_discriminants,maximal_discriminants,
  optimized_polynomials,field_presentation_reused,extension_reused,
  field_optimization_failed,conorm_fallback_used,
  omegax,Omegax,b0funx,xfunx,b0fun,b0_bpt,x_bpt,
  eta_rows,eta_matrix,poleorder_Omegax,gamma_degree_bound,
  shared_local_expansions,
  field_setup_seconds,completion_seconds,series_seconds,total_seconds>;

// Serialization-safe subset used after a restart.  Function fields, places,
// and completion maps are needed only while constructing the local series;
// the correspondence loop consumes the series and rational matrices below.
hodge_hybrid_checkpoint_format:=recformat<
  Q,g,d,basis,prec,guard_digits,infpoints,
  omegax,Omegax,b0funx,xfunx,b0_bpt,x_bpt,eta_matrix,poleorder_Omegax,gamma_degree_bound,
  field_presentation_reused,field_optimization_failed,conorm_fallback_used,
  shared_local_expansions,
  field_setup_seconds,completion_seconds,series_seconds,total_seconds>;

hodge_hybrid_diagnostic_format:=recformat<
  eta_seconds,gx_seconds,solve_seconds,normalize_seconds,validation_seconds,
  matrix_build_seconds,solver_cache_hits,solver_cache_misses,
  total_seconds,degx,poleorder,
  validation_performed,residue_valid,principal_part_valid,basepoint_valid,valid>;

// The gamma-system matrix depends only on the hybrid ambient data, the
// principal-part lower bound, and the trial x-degree.  It does not depend on
// the correspondence.  Keeping these matrices in a separate cache lets a
// QCMod correspondence loop reuse them without making the ambient record
// mutable or changing the exact IsConsistent solution convention.
hodge_hybrid_solver_cache_format:=recformat<
  poleorders,degrees,matrices,hits,misses,build_seconds>;

hodge_hybrid_new_solver_cache:=function()
  C:=rec<hodge_hybrid_solver_cache_format |>;
  C`poleorders:=[];
  C`degrees:=[];
  C`matrices:=[* *];
  C`hits:=0;
  C`misses:=0;
  C`build_seconds:=0;
  return C;
end function;


hodge_hybrid_checkpoint:=function(H)
  C:=rec<hodge_hybrid_checkpoint_format | >;
  C`Q:=H`Q; C`g:=H`g; C`d:=H`d; C`basis:=H`basis;
  C`prec:=H`prec; C`guard_digits:=H`guard_digits;
  C`infpoints:=H`infpoints;
  C`omegax:=H`omegax; C`Omegax:=H`Omegax;
  C`b0funx:=H`b0funx; C`xfunx:=H`xfunx;
  C`b0_bpt:=H`b0_bpt; C`x_bpt:=H`x_bpt;
  C`eta_matrix:=H`eta_matrix;
  C`poleorder_Omegax:=H`poleorder_Omegax;
  try
    if assigned H`gamma_degree_bound then C`gamma_degree_bound:=H`gamma_degree_bound;end if;
  catch legacy_ambient;end try;
  C`field_presentation_reused:=H`field_presentation_reused;
  C`field_optimization_failed:=H`field_optimization_failed;
  C`conorm_fallback_used:=H`conorm_fallback_used;
  C`shared_local_expansions:=H`shared_local_expansions;
  C`field_setup_seconds:=H`field_setup_seconds;
  C`completion_seconds:=H`completion_seconds;
  C`series_seconds:=H`series_seconds; C`total_seconds:=H`total_seconds;
  return C;
end function;

hodge_hybrid_Q_coordinates:=function(c)
  Q:=RationalField();
  K:=Parent(c);
  if Type(K) eq FldRat then
    return [Q!c];
  end if;
  vals:=Eltseq(c);
  e:=Degree(K);
  if #vals lt e then
    vals cat:= [Q!0 : i in [#vals+1..e]];
  end if;
  return [Q!vals[i] : i in [1..e]];
end function;

hodge_hybrid_matrix_height:=function(M)
  if Nrows(M) eq 0 or Ncols(M) eq 0 then
    return 0;
  end if;
  vals:=[];
  for i:=1 to Nrows(M) do
    for j:=1 to Ncols(M) do
      q:=RationalField()!M[i,j];
      Append(~vals,Max(Abs(Numerator(q)),Abs(Denominator(q))));
    end for;
  end for;
  return Max(vals);
end function;

hodge_hybrid_gamma_matrix:=function(H,poleorder,degx)
  Qrat:=RationalField();
  g:=H`g; d:=H`d;
  infplaces:=[1..#H`Omegax];
  Omegax:=H`Omegax; b0funx:=H`b0funx; xfunx:=H`xfunx;

  rows:=[];
  for i:=1 to g do
    row:=[];
    for j:=1 to #infplaces do
      assert AbsolutePrecision(Omegax[j][i+g]) ge 0;
      for ell:=poleorder to -1 do
        row cat:= hodge_hybrid_Q_coordinates(Coefficient(Omegax[j][i+g],ell));
      end for;
    end for;
    Append(~rows,row);
  end for;

  xpowers:=[* *];
  for k:=1 to #infplaces do
    Append(~xpowers,[Parent(xfunx[k])!1]);
    for j:=1 to degx do
      Append(~xpowers[k],xpowers[k][j]*xfunx[k]);
    end for;
  end for;

  for i:=1 to d do
    for j:=0 to degx do
      row:=[];
      for k:=1 to #infplaces do
        bij:=b0funx[k][i]*xpowers[k][j+1];
        // Unknown tails must never become fictitious zero principal parts.
        assert AbsolutePrecision(bij) ge 0;
        for ell:=poleorder to -1 do
          row cat:= hodge_hybrid_Q_coordinates(Coefficient(bij,ell));
        end for;
      end for;
      Append(~rows,row);
    end for;
  end for;
  return Matrix(Qrat,rows);
end function;

hodge_hybrid_cached_gamma_matrix:=function(H,poleorder,degx,C)
  for i:=1 to #C`poleorders do
    if C`poleorders[i] eq poleorder and C`degrees[i] eq degx then
      C`hits +:= 1;
      return C`matrices[i],C,true,0;
    end if;
  end for;

  tbuild:=Cputime();
  A:=hodge_hybrid_gamma_matrix(H,poleorder,degx);
  elapsed:=Cputime()-tbuild;
  Append(~C`poleorders,poleorder);
  Append(~C`degrees,degx);
  Append(~C`matrices,A);
  C`misses +:= 1;
  C`build_seconds +:= elapsed;
  return A,C,false,elapsed;
end function;

// Build the same Hodge ambient record from the certified unramified connection.
// Recompute differential rows in the CURRENT cohomology basis: this handles
// symplectic changes and promotion from H1(X) to H1(Y) without stale forms.
function efr_hodge_connection_data(data,C,base_point_xy : prec:=5,guard_digits:=3,printlevel:=0)
    timer:=coho_profile_start("hodge_connection_ambient",printlevel gt 0);
    tick:=Cputime();g:=data`g;n:=Degree(data`Q);basis:=data`basis;
    assert C`Q eq data`Q and C`r eq data`r and C`W0 eq data`W0;
    assert C`Winf eq data`Winf and C`Ginf eq data`Ginf;
    total:=2*g+n-1;assert #basis ge total;
  v4_hodge_form_rows:=coho_profile_start("v4_hodge_form_rows",printlevel gt 0);
    D:=efr_infinity_form_rows(C,[basis[i]:i in [1..total]]);
    pole:=Maximum(0,-Minimum([efr_order_zero(c):c in Eltseq(D)]));
    // A function with pole bound P has infinity-frame coordinates of pole
    // <=P. Thus its polynomial finite coordinates gamma have degree at most
    // P+pole(V^-1). Here gx-beta*Omega has P<=2*pole(D). Both transitions
    // are needed: a polynomial finite-basis shear can have a much larger
    // inverse degree, even while the differential rows D stay unchanged.
    gamma_bound:=2*pole+C`inverse_transition_pole;
    local_prec:=Maximum(2*pole+4,
      prec+gamma_bound+Maximum(C`weights)+guard_digits);
  coho_profile_end("v4_hodge_form_rows",v4_hodge_form_rows,printlevel gt 0);
    C:=efr_infinity_extend(C,local_prec:profile:=printlevel gt 0);
  v4_hodge_series_and_places:=coho_profile_start("v4_hodge_series_and_places",printlevel gt 0);
    M,U:=efr_infinity_series(C,D,local_prec);
    assert &and[AbsolutePrecision(c) ge local_prec-pole:c in Eltseq(M)];
    assert &and[Coefficient(M[i,j],-1) eq 0:i in [1..2*g],j in [1..n]];
    omega:=[* *];Omega:=[* *];b0:=[* *];xx:=[* *];
    for place_index in [1..#C`fields] do
        v4_place:=coho_profile_start(Sprintf("v4_hodge_place_%o",place_index),printlevel gt 0);
        // Evaluate of a rational function can lose twice its denominator's
        // t-order. Its reduced denominator order is at most the row pole.
        // This extra default precision keeps V(t) known to local_prec-rowpole;
        // the fundamental solution itself remains known to local_prec.
        K:=C`fields[place_index];
        L<t>:=LaurentSeriesRing(K,local_prec+Maximum(C`weights)+2);
        c0:=ChangeRing(C`constants[place_index],L);
        bs:=ChangeRing(U,L)*c0;ws:=ChangeRing(M,L)*c0;
        transition:=Matrix(L,n,n,[Evaluate(c,t):c in Eltseq(C`transition)]);
        bp:=Eltseq(transition*bs);
        if not &and[AbsolutePrecision(bp[j]) ge local_prec-C`weights[j]:j in [1..n]] then
          error Sprintf("Infinity finite-function precision: requested local %o, row poles %o, actual %o; transition %o; infinity values %o",
            local_prec,C`weights,[AbsolutePrecision(c):c in bp],
            [AbsolutePrecision(c):c in Eltseq(transition)],
            [AbsolutePrecision(c):c in Eltseq(bs)]);
        end if;
        op:=[ws[j,1]:j in [1..total]];
        ip:=[Integral(op[j]):j in [1..2*g]];
        for i,j in [1..2*g] do
            assert Minimum(AbsolutePrecision(op[i])+Valuation(ip[j]),AbsolutePrecision(ip[j])+Valuation(op[i])) gt -1;
            assert Minimum(AbsolutePrecision(ip[i])+Valuation(ip[j]),AbsolutePrecision(ip[j])+Valuation(ip[i])) gt -1;
        end for;
        Append(~omega,op);Append(~Omega,ip);Append(~b0,bp);Append(~xx,t^-1);
        coho_profile_end(Sprintf("v4_hodge_place_%o",place_index),v4_place,printlevel gt 0);
    end for;
  coho_profile_end("v4_hodge_series_and_places",v4_hodge_series_and_places,printlevel gt 0);
  v4_hodge_residue_matrix:=coho_profile_start("v4_hodge_residue_matrix",printlevel gt 0);
    rows:=[];
    for j in [1..n-1] do
        row:=[];
        for k in [1..#omega] do row cat:=hodge_hybrid_Q_coordinates(Coefficient(omega[k][2*g+j],-1));end for;
        Append(~rows,row);
    end for;
    eta:=n eq 1 select ZeroMatrix(Rationals(),0,n) else Matrix(Rationals(),rows);
    assert Rank(eta) eq n-1;
  coho_profile_end("v4_hodge_residue_matrix",v4_hodge_residue_matrix,printlevel gt 0);
    x0:=base_point_xy[1];y0:=base_point_xy[2];
    assert Evaluate(Evaluate(data`Q,y0),x0) eq 0;
    bpoint:=[&+[Evaluate(data`W0[i,j],x0)*y0^(j-1):j in [1..n]]:i in [1..n]];
    H:=rec<hodge_hybrid_checkpoint_format|Q:=data`Q,g:=g,d:=n,basis:=basis,
        prec:=prec,guard_digits:=guard_digits,infpoints:=n,
        omegax:=omega,Omegax:=Omega,b0funx:=b0,xfunx:=xx,b0_bpt:=bpoint,x_bpt:=x0,
        eta_matrix:=eta,poleorder_Omegax:=Minimum([0] cat [Valuation(Omega[k][j]):j in [1..2*g],k in [1..#Omega]]),
        gamma_degree_bound:=gamma_bound,
        field_presentation_reused:=[true:k in C`degrees],field_optimization_failed:=[false:k in C`degrees],
        conorm_fallback_used:=[false:k in C`degrees],shared_local_expansions:=true,
        field_setup_seconds:=0,completion_seconds:=0,series_seconds:=Cputime(tick),total_seconds:=Cputime(tick)>;
    coho_profile_end("hodge_connection_ambient",timer,printlevel gt 0);
    return H;
end function;

hodge_hybrid_ambient_data:=function(data,bpt:
    prec:=5, guard_digits:=3, optimize_fields:=true,
    preferred_fields:=[* *], shared_local_cache:=0, infinity_context:=0, base_point_xy:=[], printlevel:=0)

  if not (infinity_context cmpeq 0) then
    return efr_hodge_connection_data(data,infinity_context,base_point_xy:prec:=prec,guard_digits:=guard_digits,printlevel:=printlevel);
  end if;

  ttotal:=Cputime();
  Q:=data`Q; g:=data`g; r:=data`r; W0:=data`W0; basis:=data`basis;
  d:=Degree(Q);
  Qrat:=RationalField();
  Qx:=RationalFunctionField(Qrat);
  Qz:=PolynomialRing(Qrat);
  FF:=fun_field(data);
  infplaces:=InfinitePlaces(FF);
  infpoints:=&+[Degree(P) : P in infplaces];
  total_basis:=2*g+infpoints-1;
  // Completion precision is absolute, while the requested Hodge precision is
  // relative.  At a rational infinity place the large pole orders can consume
  // the small fixed guard before the t^-1 coefficient is even known.  This is
  // the same precision issue already handled adaptively by the hybrid
  // cup-product implementation.
  base_extension_guard:=Maximum(guard_digits,5);
  base_rational_guard:=Maximum(guard_digits,4*g+5);
  use_shared_local:=false;
  if not (shared_local_cache cmpeq 0) then
    try
      use_shared_local:=shared_local_cache`Q eq Q and
        shared_local_cache`g eq g and shared_local_cache`d eq d and
        shared_local_cache`r eq r and shared_local_cache`W0 eq W0 and
        shared_local_cache`prec ge prec and
        #shared_local_cache`place_guard_digits eq #infplaces and
        &and[shared_local_cache`prec+
          shared_local_cache`place_guard_digits[i] ge prec+guard_digits
          : i in [1..#infplaces]] and
        #shared_local_cache`xseries eq #infplaces and
        #shared_local_cache`basis eq 2*g and
        &and[shared_local_cache`basis[i] eq basis[i] : i in [1..2*g]];
    catch shared_cache_error;
      use_shared_local:=false;
    end try;
  end if;

  if printlevel gt 0 then
    printf " Hybrid Hodge ambient: %o original places, total geometric degree %o, precision %o.\n",
      #infplaces,infpoints,prec;
    if use_shared_local then
      print " Hybrid Hodge ambient: reusing cup-product local geometry and H1 expansions.";
    else
      printf " Hybrid Hodge ambient: adaptive guards extension=%o rational=%o.\n",
        base_extension_guard,base_rational_guard;
    end if;
  end if;

  // These functions are needed only to normalize gamma at the rational base
  // point.  Local expansions below are assembled directly from x(t), y(t).
  b0fun:=[];
  for i:=1 to d do
    b0i:=FF!0;
    for j:=1 to d do
      b0i +:= Evaluate(W0[i,j],Qx.1)*FF.1^(j-1);
    end for;
    b0fun[i]:=b0i;
  end for;
  x_bpt:=Evaluate(FF!Qx.1,bpt);
  b0_bpt:=[Evaluate(b0fun[i],bpt) : i in [1..d]];

  local_fields:=[* *];
  local_places:=[* *];
  local_coordinate_degrees:=[];
  raw_degrees:=[];
  raw_discriminants:=[];
  maximal_discriminants:=[];
  optimized_polynomials:=[];
  field_presentation_reused:=[];
  extension_reused:=[];
  field_optimization_failed:=[];
  conorm_fallback_used:=[];
  omegax:=[* *];
  Omegax:=[* *];
  b0funx:=[* *];
  xfunx:=[* *];
  extension_cache:=[* *];

  field_setup_seconds:=0;
  completion_seconds:=0;
  series_seconds:=0;

  for place_idx:=1 to #infplaces do
    P:=infplaces[place_idx];
    raw_degree:=Degree(P);
    raw_degrees[place_idx]:=raw_degree;
    KPraw:=ResidueClassField(P);
    if raw_degree eq 1 then
      raw_discriminants[place_idx]:=1;
      maximal_discriminants[place_idx]:=1;
      optimized_polynomials[place_idx]:="x";
    else
      raw_discriminants[place_idx]:=Integers()!Discriminant(KPraw);
      try
        maximal_discriminants[place_idx]:=Integers()!Discriminant(MaximalOrder(KPraw));
      catch e
        maximal_discriminants[place_idx]:=0;
      end try;
    end if;

    if use_shared_local then
      reused:=true;
      presentation_reused:=true;
      optimization_failed:=shared_local_cache`field_optimization_failed[place_idx];
      used_conorm_fallback:=shared_local_cache`conorm_fallback_used[place_idx];
      optimized_polynomials[place_idx]:=
        shared_local_cache`optimized_polynomials[place_idx];
      field_presentation_reused[place_idx]:=true;
      extension_reused[place_idx]:=true;
      field_optimization_failed[place_idx]:=optimization_failed;
      conorm_fallback_used[place_idx]:=used_conorm_fallback;

      tseries:=Cputime();
      xser:=shared_local_cache`xseries[place_idx];
      yser:=shared_local_cache`yseries[place_idx];
      b0P:=shared_local_cache`b0series[place_idx];
      S:=Parent(xser);
      omegaP:=[S | shared_local_cache`omegaseries[place_idx][i]
        : i in [1..2*g]];
      OmegaP:=[S | shared_local_cache`integralseries[place_idx][i]
        : i in [1..2*g]];
      dxdt:=Derivative(xser);
      zinv:=(S!LeadingCoefficient(r))/Evaluate(r,xser);
      for i:=2*g+1 to total_basis do
        Li:=S!0;
        for j:=1 to d do
          if not IsZero(basis[i][j]) then
            Li +:= Evaluate(basis[i][j],xser)*b0P[j];
          end if;
        end for;
        omegaP[i]:=Li*dxdt*zinv;
      end for;
      local_field_setup_seconds:=0;
      local_completion_seconds:=0;
      local_series_seconds:=Cputime()-tseries;
      series_seconds +:= local_series_seconds;
      Pc:=0;
    else
    tfield:=Cputime();
    reused:=false;
    presentation_reused:=false;
    optimization_failed:=false;
    used_conorm_fallback:=false;
    if raw_degree eq 1 then
      Kloc:=Qrat;
      C:=FF;
      Pc:=P;
      xC:=FF!Qx.1;
      yC:=FF.1;
    else
      Kloc:=KPraw;
      if #preferred_fields ge place_idx then
        try
          preferred_isomorphic,preferred_iso:=IsIsomorphic(
            KPraw,preferred_fields[place_idx]);
        catch e_preferred;
          preferred_isomorphic:=false;
        end try;
        if preferred_isomorphic then
          Kloc:=preferred_fields[place_idx];
          presentation_reused:=true;
        end if;
      end if;
      if optimize_fields and not presentation_reused then
        try
          Kloc,iso_tmp:=OptimizedRepresentation(KPraw);
        catch e
          optimization_failed:=true;
          if printlevel gt 0 then
            printf "  Place %o: field optimization failed; using residue presentation.\n",place_idx;
          end if;
          Kloc:=KPraw;
        end try;
      end if;
      key:=Sprintf("%o",Qz!DefiningPolynomial(Kloc));
      optimized_polynomials[place_idx]:=key;

      cache_idx:=0;
      for j:=1 to #extension_cache do
        if extension_cache[j]`key eq key then
          cache_idx:=j;
          break;
        end if;
      end for;
      // OptimizedRepresentation is not canonical.  Reuse a constant-field
      // extension when two residue presentations define isomorphic fields,
      // just as in the hybrid cup-product path.
      if cache_idx eq 0 then
        for j:=1 to #extension_cache do
          try
            fields_isomorphic,field_iso:=IsIsomorphic(
              Kloc,extension_cache[j]`K);
          catch e_iso;
            fields_isomorphic:=false;
          end try;
          if fields_isomorphic then
            cache_idx:=j;
            break;
          end if;
        end for;
      end if;
      if cache_idx gt 0 then
        ext:=extension_cache[cache_idx];
        Kloc:=ext`K; C:=ext`C; cfe:=ext`cfe;
        ffm:=ext`morphism; infC:=ext`infplaces;
        xC:=ext`xC; yC:=ext`yC;
        reused:=true;
      else
        C,cfe:=ConstantFieldExtension(FF,Kloc);
        xC:=cfe(FF!Qx.1);
        yC:=cfe(FF.1);
        Ecat:=FunctionFieldCategory();
        ok,ffm,msg:=HasMorphismFromImages(Ecat)(FF,C,[yC,xC]);
        if not ok then
          error Sprintf("Could not construct constant-extension morphism: %o",msg);
        end if;
        infC:=InfinitePlaces(C);
        ext:=rec<hodge_hybrid_extension_format |
          K:=Kloc,key:=key,C:=C,cfe:=cfe,morphism:=ffm,
          infplaces:=infC,xC:=xC,yC:=yC>;
        Append(~extension_cache,ext);
      end if;

      // TwoGenerators(P) generate the prime ideal of P.  A place above P is
      // characterized by positive valuation on both images.  This avoids the
      // substantially more expensive generic Conorm computation.
      aP,bP:=TwoGenerators(P);
      aC:=ffm(aP); bC:=ffm(bP);
      candidates:=[q : q in infC |
        Degree(q) eq 1 and Valuation(aC,q) gt 0 and Valuation(bC,q) gt 0];
      if #candidates eq 0 then
        used_conorm_fallback:=true;
        if printlevel gt 0 then
          printf "  Place %o: explicit prime matching failed; using Conorm fallback.\n",place_idx;
        end if;
        supp,mults:=Support(Conorm(ffm,P));
        candidates:=[supp[j] : j in [1..#supp] | Degree(supp[j]) eq 1];
      end if;
      if #candidates eq 0 then
        error Sprintf("No degree-one place found above original infinity place %o",place_idx);
      end if;
      Pc:=candidates[1];
    end if;
    local_field_setup_seconds:=Cputime()-tfield;
    field_setup_seconds +:= local_field_setup_seconds;
    field_presentation_reused[place_idx]:=presentation_reused;
    extension_reused[place_idx]:=reused;
    field_optimization_failed[place_idx]:=optimization_failed;
    conorm_fallback_used[place_idx]:=used_conorm_fallback;

    place_guard:=raw_degree eq 1 select
      base_rational_guard else base_extension_guard;
    place_retry_count:=0;
    repeat
      local_success:=false;
      place_guard_increment:=2*g;
      try
        tcompletion:=Cputime();
        LS,completion_map:=Completion(C,Pc : Precision:=prec+place_guard);
        xser:=completion_map(xC);
        yser:=completion_map(yC);
        local_completion_seconds:=Cputime()-tcompletion;

        tseries:=Cputime();
        S:=Parent(xser);
        dxdt:=Derivative(xser);
        zinv:=(S!LeadingCoefficient(r))/Evaluate(r,xser);

        ypowers:=[S!1];
        for j:=2 to d do
          ypowers[j]:=ypowers[j-1]*yser;
        end for;

        b0P:=[];
        for i:=1 to d do
          bi:=S!0;
          for j:=1 to d do
            if not IsZero(W0[i,j]) then
              bi +:= Evaluate(W0[i,j],xser)*ypowers[j];
            end if;
          end for;
          b0P[i]:=bi;
        end for;

        omegaP:=[];
        for i:=1 to total_basis do
          Li:=S!0;
          for j:=1 to d do
            if not IsZero(basis[i][j]) then
              Li +:= Evaluate(basis[i][j],xser)*b0P[j];
            end if;
          end for;
          omegaP[i]:=Li*dxdt*zinv;
        end for;
        OmegaP:=[Integral(omegaP[i]) : i in [1..2*g]];

        // The correspondence stage needs coefficients of omega*Omega and
        // Omega*Omega through t^-1.  Integral(omega) succeeding only proves
        // that the individual omega residue is known; it does not guarantee
        // enough absolute precision after the later products.  Compute the
        // Laurent product precision bounds without forming every product and
        // retry this place only if the downstream t^-1 coefficient would be
        // unknown.
        product_precision_floor:=Minimum(
          [AbsolutePrecision(omegaP[i]) : i in [1..total_basis]]);
        for i:=1 to 2*g do
          for j:=1 to 2*g do
            omega_Omega_precision:=Minimum(
              AbsolutePrecision(omegaP[i])+Valuation(OmegaP[j]),
              AbsolutePrecision(OmegaP[j])+Valuation(omegaP[i]));
            Omega_Omega_precision:=Minimum(
              AbsolutePrecision(OmegaP[i])+Valuation(OmegaP[j]),
              AbsolutePrecision(OmegaP[j])+Valuation(OmegaP[i]));
            product_precision_floor:=Minimum(product_precision_floor,
              Minimum(omega_Omega_precision,Omega_Omega_precision));
          end for;
        end for;
        if product_precision_floor le -1 then
          place_guard_increment:=Maximum(5,
            Integers()!Ceiling(-RationalField()!product_precision_floor));
          error Sprintf(
            "downstream Hodge products know coefficients only below %o; t^-1 is not available",
            product_precision_floor);
        end if;
        local_series_seconds:=Cputime()-tseries;
        local_success:=true;
      catch e_local;
        if place_retry_count ge 2 then
          error Sprintf(
            "Hybrid Hodge place %o failed after %o local precision retries (guard=%o): %o",
            place_idx,place_retry_count,place_guard,e_local`Object);
        end if;
        place_retry_count +:= 1;
        place_guard +:= place_guard_increment;
        if printlevel gt 0 then
          printf " Hybrid Hodge place %o exhausted local precision; retrying only this place with guard %o (added %o): %o\n",
            place_idx,place_guard,place_guard_increment,e_local`Object;
        end if;
      end try;
    until local_success;
    completion_seconds +:= local_completion_seconds;
    series_seconds +:= local_series_seconds;
    end if;

    Append(~local_fields,BaseRing(S));
    Append(~local_places,Pc);
    local_coordinate_degrees[place_idx]:=Degree(P);
    Append(~xfunx,xser);
    Append(~b0funx,b0P);
    Append(~omegax,omegaP);
    Append(~Omegax,OmegaP);

    if printlevel gt 0 then
      printf "  Place %o/%o: raw degree %o, optimized field %o, reused=%o, guard=%o, retries=%o, setup=%o, completion=%o, series=%o.\n",
        place_idx,#infplaces,raw_degree,optimized_polynomials[place_idx],reused,
        use_shared_local select
          shared_local_cache`place_guard_digits[place_idx] else place_guard,
        use_shared_local select 0 else place_retry_count,
        local_field_setup_seconds,local_completion_seconds,
        local_series_seconds;
    end if;
  end for;

  // The eta coefficient matrix is independent of Z and is reused for every
  // correspondence.  Coordinates in any Q-basis of each local field enforce
  // equality just as the trace pairing does, with much less arithmetic.
  eta_rows:=[];
  for j:=1 to infpoints-1 do
    row:=[];
    for i:=1 to #infplaces do
      row cat:= hodge_hybrid_Q_coordinates(Coefficient(omegax[i][2*g+j],-1));
    end for;
    eta_rows[j]:=row;
  end for;

  poleorder:=0;
  for i:=1 to #infplaces do
    for j:=1 to 2*g do
      poleorder:=Minimum(poleorder,Valuation(Omegax[i][j]));
    end for;
  end for;

  H:=rec<hodge_hybrid_ambient_format |>;
  H`Q:=Q; H`g:=g; H`d:=d; H`r:=r; H`W0:=W0; H`basis:=basis;
  H`FF:=FF; H`Qx:=Qx; H`bpt:=bpt; H`prec:=prec; H`guard_digits:=guard_digits;
  H`infplaces:=infplaces; H`infpoints:=infpoints;
  H`local_fields:=local_fields; H`local_places:=local_places;
  H`local_coordinate_degrees:=local_coordinate_degrees;
  H`raw_degrees:=raw_degrees; H`raw_discriminants:=raw_discriminants;
  H`maximal_discriminants:=maximal_discriminants;
  H`optimized_polynomials:=optimized_polynomials;
  H`field_presentation_reused:=field_presentation_reused;
  H`extension_reused:=extension_reused;
  H`field_optimization_failed:=field_optimization_failed;
  H`conorm_fallback_used:=conorm_fallback_used;
  H`omegax:=omegax; H`Omegax:=Omegax; H`b0funx:=b0funx; H`xfunx:=xfunx;
  H`b0fun:=b0fun; H`b0_bpt:=b0_bpt; H`x_bpt:=x_bpt;
  H`eta_rows:=eta_rows;
  H`eta_matrix:=infpoints eq 1 select ZeroMatrix(Qrat,0,infpoints)
    else Matrix(Qrat,eta_rows);
  H`poleorder_Omegax:=poleorder;
  H`shared_local_expansions:=use_shared_local;
  H`field_setup_seconds:=field_setup_seconds;
  H`completion_seconds:=completion_seconds;
  H`series_seconds:=series_seconds;
  H`total_seconds:=Cputime()-ttotal;

  if printlevel gt 0 then
    printf " Hybrid Hodge ambient complete: total=%o, field_setup=%o, completion=%o, series=%o.\n",
      H`total_seconds,field_setup_seconds,completion_seconds,series_seconds;
  end if;
  return H;
end function;

function hodge_principal_part_factors(omega,Omega,g)
  // The eta/gx equations use residues and principal parts only. Retain the
  // constant term when available. For vL=min val(omega), vR=min val(Omega),
  // these cutoffs give both products precision >=target, where target is
  // 0 or1. The old ambient already requires all negative coefficients known.
  // Full ambient series remain untouched for the polynomial gamma system.
  vL:=Minimum([Valuation(omega[j]):j in [1..2*g]]);
  vR:=Minimum([Valuation(Omega[j]):j in [1..2*g]]);
  assert vL ne Infinity() and vR ne Infinity();
  target:=Minimum([1] cat [AbsolutePrecision(omega[j])+vR:j in [1..2*g]]
    cat [AbsolutePrecision(Omega[j])+Min(vL,vR):j in [1..2*g]]);
  assert target ge 0;
  // A crop below a lower valuation bound would turn a regular form into
  // a less precise O(t^negative) zero. Preserve both global lower bounds.
  left_cut:=Max(vL,target-vR);right_cut:=Max(vR,target-Min(vL,vR));
  assert &and[AbsolutePrecision(omega[j]) ge left_cut and
    AbsolutePrecision(Omega[j]) ge right_cut:j in [1..2*g]];
  left:=[omega[j]+O(Parent(omega[j]).1^left_cut):j in [1..2*g]];
  right:=[Omega[j]+O(Parent(Omega[j]).1^right_cut):j in [1..2*g]];
  assert &and[Minimum(AbsolutePrecision(left[i])+Valuation(right[j]),
    AbsolutePrecision(right[j])+Valuation(left[i])) ge target:i,j in [1..2*g]];
  assert &and[Minimum(AbsolutePrecision(right[i])+Valuation(right[j]),
    AbsolutePrecision(right[j])+Valuation(right[i])) ge target:i,j in [1..2*g]];
  return left,right;
end function;

hodge_hybrid_data_from_ambient_cached_diagnostic:=function(H,Z,solver_cache:
    validate:=false, printlevel:=0)

  ttotal:=Cputime();
  Qrat:=RationalField();
  g:=H`g; d:=H`d;
  infpoints:=H`infpoints; infplaces:=[1..#H`Omegax];
  omegax:=H`omegax; Omegax:=H`Omegax;
  b0funx:=H`b0funx; xfunx:=H`xfunx;
  product_omega:=[* *];product_Omega:=[* *];
  for i in [1..#infplaces] do
    left,right:=hodge_principal_part_factors(omegax[i],Omegax[i],g);
    Append(~product_omega,left);Append(~product_Omega,right);
  end for;

  // Record the nonzero coefficients once.  Both omega*Z*Omega and the
  // quadratic primitive use these rows, so repeated IsZero tests in the
  // local-series loops are unnecessary.
  z_rows:=[[* <k,Z[j,k]> : k in [1..2*g] | not IsZero(Z[j,k]) *]
    : j in [1..2*g]];
  z_right_rows:=[[* <k,Z[j,k]> : k in [g+1..2*g] | not IsZero(Z[j,k]) *]
    : j in [1..2*g]];

  v4_hodge_eta:=coho_profile_start("v4_hodge_eta",printlevel gt 0);
  teta:=Cputime();
  omegaZOmega:=[* *];
  for i:=1 to #infplaces do
    val:=Parent(omegax[i][1])!0;
    for j:=1 to 2*g do
      zOmega:=Parent(Omegax[i][1])!0;
      for entry in z_rows[j] do
        zOmega +:= entry[2]*product_Omega[i][entry[1]];
      end for;
      val +:= product_omega[i][j]*zOmega;
    end for;
    Append(~omegaZOmega,val);
  end for;

  if infpoints eq 1 then
    eta:=Vector(Qrat,[]);
  else
    v:=[];
    for i:=1 to #infplaces do
      assert AbsolutePrecision(omegaZOmega[i]) ge 0;
      v cat:= hodge_hybrid_Q_coordinates(-Coefficient(omegaZOmega[i],-1));
    end for;
    suc,sol_eta:=IsConsistent(H`eta_matrix,Vector(Qrat,v));
    if not suc then
      error "hodge_hybrid_data_from_ambient: inconsistent eta equations";
    end if;
    eta:=Vector(Qrat,[Qrat!sol_eta[i] : i in [1..infpoints-1]]);
  end if;
  coho_profile_end("v4_hodge_eta",v4_hodge_eta,printlevel gt 0);
  eta_seconds:=Cputime()-teta;

  v4_hodge_gx:=coho_profile_start("v4_hodge_gx",printlevel gt 0);
  tgx:=Cputime();
  gx:=[* *];
  for i:=1 to #infplaces do
    dgxi:=omegaZOmega[i];
    for j:=1 to infpoints-1 do
      dgxi +:= eta[j]*omegax[i][2*g+j];
    end for;
    gxi:=Integral(dgxi);
    for j:=1 to 2*g do
      for entry in z_right_rows[j] do
        gxi +:= product_Omega[i][j]*entry[2]*product_Omega[i][entry[1]];
      end for;
    end for;
    Append(~gx,gxi);
  end for;
  coho_profile_end("v4_hodge_gx",v4_hodge_gx,printlevel gt 0);
  gx_seconds:=Cputime()-tgx;

  v4_hodge_gamma_solve:=coho_profile_start("v4_hodge_gamma_solve",printlevel gt 0);
  tsolve:=Cputime();
  poleorder:=H`poleorder_Omegax;
  for i:=1 to #infplaces do
    poleorder:=Minimum(poleorder,Valuation(gx[i]));
  end for;

  xpowers:=[* *];
  for i:=1 to #infplaces do
    Append(~xpowers,[Parent(xfunx[i])!1]);
  end for;

  done:=false;
  degx:=0;
  matrix_build_seconds:=0;
  solver_cache_hits_before:=solver_cache`hits;
  solver_cache_misses_before:=solver_cache`misses;
  while not done do
    if assigned H`gamma_degree_bound then
      if degx gt H`gamma_degree_bound then
        error "Hodge principal-part equations inconsistent within the proved polynomial degree bound";
      end if;
    end if;
    for i:=1 to #infplaces do
      if #xpowers[i] lt degx+1 then
        Append(~xpowers[i],xpowers[i][#xpowers[i]]*xfunx[i]);
      end if;
      for j:=1 to d do
        poleorder:=Minimum(poleorder,
          Valuation(b0funx[i][j])+Valuation(xpowers[i][degx+1]));
      end for;
    end for;

    v:=[];
    for i:=1 to #infplaces do
      assert AbsolutePrecision(gx[i]) ge 0;
      for ell:=poleorder to -1 do
        v cat:= hodge_hybrid_Q_coordinates(Coefficient(gx[i],ell));
      end for;
    end for;

  v4_hodge_gamma_matrix:=coho_profile_start("v4_hodge_gamma_matrix",printlevel gt 0);
    A,solver_cache,cache_hit,build_elapsed:=
      hodge_hybrid_cached_gamma_matrix(H,poleorder,degx,solver_cache);
  coho_profile_end("v4_hodge_gamma_matrix",v4_hodge_gamma_matrix,printlevel gt 0);
    matrix_build_seconds +:= build_elapsed;
  v4_hodge_gamma_linear_solve:=coho_profile_start("v4_hodge_gamma_linear_solve",printlevel gt 0);
    suc,sol:=IsConsistent(A,Vector(Qrat,v));
  coho_profile_end("v4_hodge_gamma_linear_solve",v4_hodge_gamma_linear_solve,printlevel gt 0);
    if suc then
      done:=true;
    else
      degx +:= 1;
    end if;
  end while;

  beta:=Vector(Qrat,[Qrat!sol[i] : i in [1..g]]);
  Qt:=PolynomialRing(Qrat);
  gamma:=[];
  cnt:=g;
  for i:=1 to d do
    poly:=Qt!0;
    for j:=0 to degx do
      cnt +:= 1;
      poly +:= (Qrat!sol[cnt])*Qt.1^j;
    end for;
    Append(~gamma,poly);
  end for;
  coho_profile_end("v4_hodge_gamma_solve",v4_hodge_gamma_solve,printlevel gt 0);
  solve_seconds:=Cputime()-tsolve;

  tnorm:=Cputime();
  gamma_at_bpt:=Parent(H`b0_bpt[1])!0;
  for i:=1 to d do
    gamma_at_bpt +:= Evaluate(gamma[i],H`x_bpt)*H`b0_bpt[i];
  end for;
  gamma[1] -:= Qrat!gamma_at_bpt;
  gamma:=Vector(gamma);
  normalize_seconds:=Cputime()-tnorm;

  residue_valid:=true;
  principal_part_valid:=true;
  basepoint_valid:=true;
  validation_seconds:=0;
  if validate then
    tval:=Cputime();
    for i:=1 to #infplaces do
      eta_residual:=omegaZOmega[i];
      for j:=1 to infpoints-1 do
        eta_residual +:= eta[j]*omegax[i][2*g+j];
      end for;
      assert AbsolutePrecision(eta_residual) ge 0;
      residue_valid and:= IsZero(Coefficient(eta_residual,-1));

      pp_residual:=gx[i];
      for j:=1 to g do
        assert AbsolutePrecision(Omegax[i][g+j]) ge 0;
        pp_residual -:= beta[j]*Omegax[i][g+j];
      end for;
      for j:=1 to d do
        term:=Evaluate(gamma[j],xfunx[i])*b0funx[i][j];
        assert AbsolutePrecision(term) ge 0;
        pp_residual -:= term;
      end for;
      assert AbsolutePrecision(pp_residual) ge 0;
      for ell:=poleorder to -1 do
        principal_part_valid and:= IsZero(Coefficient(pp_residual,ell));
      end for;
    end for;

    gamma_check:=Parent(H`b0_bpt[1])!0;
    for i:=1 to d do
      gamma_check +:= Evaluate(gamma[i],H`x_bpt)*H`b0_bpt[i];
    end for;
    basepoint_valid:=IsZero(gamma_check);
    validation_seconds:=Cputime()-tval;
  end if;

  diag:=rec<hodge_hybrid_diagnostic_format |>;
  diag`eta_seconds:=eta_seconds; diag`gx_seconds:=gx_seconds;
  diag`solve_seconds:=solve_seconds; diag`normalize_seconds:=normalize_seconds;
  diag`validation_seconds:=validation_seconds; diag`total_seconds:=Cputime()-ttotal;
  diag`matrix_build_seconds:=matrix_build_seconds;
  diag`solver_cache_hits:=solver_cache`hits-solver_cache_hits_before;
  diag`solver_cache_misses:=solver_cache`misses-solver_cache_misses_before;
  diag`degx:=degx; diag`poleorder:=poleorder;
  diag`validation_performed:=validate;
  diag`residue_valid:=residue_valid;
  diag`principal_part_valid:=principal_part_valid;
  diag`basepoint_valid:=basepoint_valid;
  diag`valid:=residue_valid and principal_part_valid and basepoint_valid;

  if validate and not diag`valid then
    error Sprintf("Hybrid Hodge validation failed: residue=%o principal=%o basepoint=%o",
      residue_valid,principal_part_valid,basepoint_valid);
  end if;
  if printlevel gt 0 then
    printf " Hybrid Hodge correspondence: total=%o eta=%o gx=%o solve=%o matrix_build=%o cache_hits=%o cache_misses=%o degx=%o validated=%o valid=%o.\n",
      diag`total_seconds,eta_seconds,gx_seconds,solve_seconds,
      matrix_build_seconds,diag`solver_cache_hits,diag`solver_cache_misses,
      degx,diag`validation_performed,diag`valid;
  end if;

  return eta,beta,gamma,Integers()!H`poleorder_Omegax,diag,solver_cache;
end function;

hodge_hybrid_data_from_ambient_diagnostic:=function(H,Z:
    validate:=false, printlevel:=0)
  solver_cache:=hodge_hybrid_new_solver_cache();
  eta,beta,gamma,loss,diag,solver_cache:=
    hodge_hybrid_data_from_ambient_cached_diagnostic(H,Z,solver_cache:
      validate:=validate,printlevel:=printlevel);
  return eta,beta,gamma,loss,diag;
end function;

hodge_hybrid_data_from_ambient:=function(H,Z:
    validate:=false, printlevel:=0)
  eta,beta,gamma,loss,diag:=hodge_hybrid_data_from_ambient_diagnostic(H,Z:
    validate:=validate,printlevel:=printlevel);
  return eta,beta,gamma,loss;
end function;

hodge_data_hybrid:=function(data,Z,bpt:
    prec:=5, ambient:=0, guard_digits:=3, optimize_fields:=true,
    validate:=false, printlevel:=0)
  if ambient cmpeq 0 then
    H:=hodge_hybrid_ambient_data(data,bpt:
      prec:=prec,guard_digits:=guard_digits,optimize_fields:=optimize_fields,
      printlevel:=printlevel);
  else
    H:=ambient;
  end if;
  return hodge_hybrid_data_from_ambient(H,Z:
    validate:=validate,printlevel:=printlevel);
end function;
