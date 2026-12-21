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
  eta_rows,eta_matrix,poleorder_Omegax,
  shared_local_expansions,
  field_setup_seconds,completion_seconds,series_seconds,total_seconds>;

// Serialization-safe subset used after a restart.  Function fields, places,
// and completion maps are needed only while constructing the local series;
// the correspondence loop consumes the series and rational matrices below.
hodge_hybrid_checkpoint_format:=recformat<
  Q,g,d,basis,prec,guard_digits,infpoints,
  omegax,Omegax,b0funx,xfunx,b0_bpt,x_bpt,eta_matrix,poleorder_Omegax,
  field_presentation_reused,field_optimization_failed,conorm_fallback_used,
  shared_local_expansions,
  field_setup_seconds,completion_seconds,series_seconds,total_seconds>;

hodge_hybrid_diagnostic_format:=recformat<
  eta_seconds,gx_seconds,solve_seconds,normalize_seconds,validation_seconds,
  matrix_build_seconds,solver_cache_hits,solver_cache_misses,
  total_seconds,degx,poleorder,
  validation_performed,residue_valid,principal_part_valid,basepoint_valid,valid,
  exact_check_seconds,degx_start,gamma_solves>;


// The gamma-system matrix depends only on the hybrid ambient data, the
// principal-part lower bound, and the trial x-degree.  It does not depend on
// the correspondence.  Keeping these matrices in a separate cache lets a
// QCMod correspondence loop reuse them without making the ambient record
// mutable or changing the exact IsConsistent solution convention.
// v15: the cache also keeps the final degx of the previous correspondence
// (the next search starts there) and, per (poleorder,degx), whether the
// left kernel of the gamma matrix is exactly the constants.
hodge_hybrid_solver_cache_format:=recformat<
  poleorders,degrees,matrices,hits,misses,build_seconds,
  last_degx,kernel_poleorders,kernel_degrees,kernel_constant,kernel_seconds>;

hodge_hybrid_new_solver_cache:=function()
  C:=rec<hodge_hybrid_solver_cache_format |>;
  C`poleorders:=[];
  C`degrees:=[];
  C`matrices:=[* *];
  C`hits:=0;
  C`misses:=0;
  C`build_seconds:=0;
  C`last_degx:=-1;
  C`kernel_poleorders:=[];
  C`kernel_degrees:=[];
  C`kernel_constant:=[];
  C`kernel_seconds:=0;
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

// v15: true iff the left kernel of the gamma matrix A is exactly the
// constants: the row of b0_1*x^0 (row g+1) is zero, which holds when b0_1 = 1
// (checked again by the exact checks), and Rank(A) = Nrows(A)-1.  Then the
// solution of packed*A = v is unique up to the constant in gamma_1, which the
// base-point normalisation removes.  A depends only on the ambient and on
// (poleorder,degx), so the answer is cached under the same key.  The zero
// row gives Rank(A) <= Nrows(A)-1; the rank of A modulo a prime that divides
// no denominator is a lower bound for Rank(A), so a modular rank of
// Nrows(A)-1 proves equality.  Otherwise the exact rank decides.
V15HodgeKernelIsConstants:=function(A,poleorder,degx,g,C)
  for i:=1 to #C`kernel_poleorders do
    if C`kernel_poleorders[i] eq poleorder and C`kernel_degrees[i] eq degx then
      return C`kernel_constant[i],C;
    end if;
  end for;
  tkernel:=Cputime();
  r:=Nrows(A)-1;
  ok:=Nrows(A) gt g and IsZero(A[g+1]);
  if ok then
    modular:=false;
    try
      modular:=Rank(ChangeRing(A,GF(NextPrime(2^31)))) eq r;
    catch e_modular
      modular:=false;
    end try;
    ok:=modular or Rank(A) eq r;
  end if;
  Append(~C`kernel_poleorders,poleorder);
  Append(~C`kernel_degrees,degx);
  Append(~C`kernel_constant,ok);
  C`kernel_seconds +:= Cputime()-tkernel;
  return ok,C;
end function;

// v15: a priori upper bound for the minimal consistent degx, or -1 when its
// hypotheses cannot be checked from H.  Suppose x = 1/t in every local
// expansion (infinity unramified, t a uniformizer at every place above it;
// this is the efr/rational-infinity ambient, where xfunx = t^-1).  Put
// w_i = -min_k val_k(b0_i) and let r_i be the Q-coordinates, over all
// places, of the t^-w_i coefficient of b0_i.  If r_1..r_d are independent,
// then for f = sum f_i(x)*b0_i and M = max_i(deg f_i + w_i) the t^-M
// coefficients of f are sum lc(f_i)*r_i over the i attaining M, which is
// nonzero: min_k val_k(f) = -M.  The solution gamma has the principal parts
// of gx - sum beta_j*Omega_{g+j}, so min_k val_k(gamma) >= poleorder0, hence
// deg gamma_i <= -poleorder0 - w_i.  On the efr ambient the r_i are the
// values at infinity of the O_inf-basis Winf (U(0) = I), so they are
// independent, and the w_i are C`weights.  The bound only chooses where the
// search starts; the caller never relies on it for correctness.
V15HodgeAprioriDegree:=function(H,poleorder0)
  Qrat:=RationalField();
  d:=H`d;
  try
    for k:=1 to #H`xfunx do
      xk:=H`xfunx[k];
      if Valuation(xk) ne -1 or not IsWeaklyZero(xk-Parent(xk).1^-1) then
        return -1;
      end if;
    end for;
    weights:=[];
    rows:=[];
    for i:=1 to d do
      w:=-Minimum([Valuation(H`b0funx[k][i]) : k in [1..#H`b0funx]]);
      Append(~weights,w);
      row:=[];
      for k:=1 to #H`b0funx do
        row cat:= hodge_hybrid_Q_coordinates(Coefficient(H`b0funx[k][i],-w));
      end for;
      Append(~rows,row);
    end for;
    if Rank(Matrix(Qrat,rows)) ne d then
      return -1;
    end if;
  catch e_apriori
    return -1;
  end try;
  return Maximum(0,-poleorder0-Minimum(weights));
end function;

// v15: one trial of the v14 degx loop, unchanged except that it can start
// above degx = 0: x^0..x^degx are formed as needed and the powers
// kdone+1..degx are folded into poleorder, so poleorder is the same running
// minimum the v14 loop has at this degx.
V15HodgeGammaAttempt:=function(H,gx,xpowers,poleorder,kdone,degx,solver_cache,printlevel)
  Qrat:=RationalField();
  d:=H`d; xfunx:=H`xfunx; b0funx:=H`b0funx;
  for i:=1 to #xfunx do
    while #xpowers[i] lt degx+1 do
      Append(~xpowers[i],xpowers[i][#xpowers[i]]*xfunx[i]);
    end while;
  end for;
  for k:=kdone+1 to degx do
    for i:=1 to #xfunx do
      for j:=1 to d do
        poleorder:=Minimum(poleorder,
          Valuation(b0funx[i][j])+Valuation(xpowers[i][k+1]));
      end for;
    end for;
  end for;

  v:=[];
  for i:=1 to #xfunx do
    for ell:=poleorder to -1 do
      v cat:= hodge_hybrid_Q_coordinates(Coefficient(gx[i],ell));
    end for;
  end for;

  v4_hodge_gamma_matrix:=coho_profile_start("v4_hodge_gamma_matrix",printlevel gt 0);
  A,solver_cache,cache_hit,build_elapsed:=
    hodge_hybrid_cached_gamma_matrix(H,poleorder,degx,solver_cache);
  coho_profile_end("v4_hodge_gamma_matrix",v4_hodge_gamma_matrix,printlevel gt 0);
  v4_hodge_gamma_linear_solve:=coho_profile_start("v4_hodge_gamma_linear_solve",printlevel gt 0);
  suc,sol:=IsConsistent(A,Vector(Qrat,v));
  coho_profile_end("v4_hodge_gamma_linear_solve",v4_hodge_gamma_linear_solve,printlevel gt 0);
  if not suc then
    sol:=0;
  end if;
  return suc,sol,A,v,poleorder,xpowers,solver_cache,build_elapsed;
end function;

// Build the same Hodge ambient record from the certified unramified connection.
// Recompute differential rows in the CURRENT cohomology basis: this handles
// symplectic changes and promotion from H1(X) to H1(Y) without stale forms.
function efr_hodge_connection_data(data,C,base_point_xy : prec:=5,guard_digits:=3,initial_prec:=0,printlevel:=0)
    timer:=coho_profile_start("hodge_connection_ambient",printlevel gt 0);
    tick:=Cputime();g:=data`g;n:=Degree(data`Q);basis:=data`basis;
    assert C`Q eq data`Q and C`r eq data`r and C`W0 eq data`W0;
    assert C`Winf eq data`Winf and C`Ginf eq data`Ginf;
    total:=2*g+n-1;assert #basis ge total;
  v4_hodge_form_rows:=coho_profile_start("v4_hodge_form_rows",printlevel gt 0);
    D:=efr_infinity_form_rows(C,[basis[i]:i in [1..total]]);
    pole:=Maximum(0,-Minimum([efr_order_zero(c):c in Eltseq(D)]));
    // v15: these series have exact number-field coefficients; local_prec is a
    // t-adic length, not a p-adic one. The correspondence stage reads
    // coefficients only through t^-1: products of omega and Omega (valuations
    // >= -pole and >= 1-pole) need about 2*pole terms, and b0_j*x^degx needs
    // local_prec >= weights[j]+degx with degx <= 2*pole-2. Any shortfall
    // raises a Magma "beyond precision" error (see the assertions below),
    // never a wrong digit, and the Hodge retry loop then raises prec. So
    // only the retry increment prec-initial_prec is added (the driver passes
    // initial_prec:=N). hodge_loss = poleorder_Omegax uses only negative
    // valuations of Omega, which are known exactly at either length. The
    // default initial_prec:=0 gives v14's local_prec.
    local_prec:=Maximum(2*pole+4,
      prec-initial_prec+2*pole+Maximum(C`weights)+guard_digits);
  coho_profile_end("v4_hodge_form_rows",v4_hodge_form_rows,printlevel gt 0);
    C:=efr_infinity_extend(C,local_prec:profile:=printlevel gt 0);
  v4_hodge_series_and_places:=coho_profile_start("v4_hodge_series_and_places",printlevel gt 0);
    M,U:=efr_infinity_series(C,D,local_prec);
    assert &and[AbsolutePrecision(c) ge local_prec-pole:c in Eltseq(M)];
    assert &and[Coefficient(M[i,j],-1) eq 0:i in [1..2*g],j in [1..n]];
    omega:=[* *];Omega:=[* *];b0:=[* *];xx:=[* *];
    for place_index in [1..#C`fields] do
        v4_place:=coho_profile_start(Sprintf("v4_hodge_place_%o",place_index),printlevel gt 0);
        K:=C`fields[place_index];L<t>:=LaurentSeriesRing(K,local_prec+2);
        c0:=ChangeRing(C`constants[place_index],L);
        bs:=ChangeRing(U,L)*c0;ws:=ChangeRing(M,L)*c0;
        bp:=[bs[j,1]*t^-C`weights[j]:j in [1..n]];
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
        field_presentation_reused:=[true:k in C`degrees],field_optimization_failed:=[false:k in C`degrees],
        conorm_fallback_used:=[false:k in C`degrees],shared_local_expansions:=true,
        field_setup_seconds:=0,completion_seconds:=0,series_seconds:=Cputime(tick),total_seconds:=Cputime(tick)>;
    coho_profile_end("hodge_connection_ambient",timer,printlevel gt 0);
    return H;
end function;

hodge_hybrid_ambient_data:=function(data,bpt:
    prec:=5, guard_digits:=3, optimize_fields:=true,
    preferred_fields:=[* *], shared_local_cache:=0, infinity_context:=0, base_point_xy:=[],
    initial_prec:=0, printlevel:=0)

  // v15: initial_prec (the precision of the first Hodge attempt) is used only
  // on the efr path; see efr_hodge_connection_data.
  if not (infinity_context cmpeq 0) then
    return efr_hodge_connection_data(data,infinity_context,base_point_xy:prec:=prec,guard_digits:=guard_digits,initial_prec:=initial_prec,printlevel:=printlevel);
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
  // v14: as on the efr path, eta must be unique (hence linear in Z).
  assert infpoints eq 1 or Rank(H`eta_matrix) eq infpoints-1;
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

// v14: cheap exact checks run for every correspondence, whether or not the
// opt-in series validation is enabled. They re-use the exact rational data
// already computed. They do NOT re-derive A from the series (A comes from the
// solver cache, keyed by poleorder and degx; the opt-in validation is the
// independent check of A). What they do check:
//  * H`eta_matrix is the residue matrix of H`omegax (rebuilt here; this
//    catches a restored ambient whose eta matrix disagrees with omegax) and
//    has rank infpoints-1, so eta is unique and linear in Z;
//  * the returned (beta,gamma) reproduce the principal parts: packed*A eq v.
//    This also checks the unpacking of the solution and that the base-point
//    normalisation (a multiple of the row of b0_1) left them unchanged;
//  * b0_1 has no pole at infinity and equals 1 at the base point, so b0_1 is
//    the constant 1 and the normalisation only moves gamma by a constant;
//  * the normalised gamma vanishes at the base point.
hodge_hybrid_exact_checks:=function(H,omegax,eta,beta,gamma,A,v,degx,g,d,infpoints)
  Qrat:=RationalField();
  if infpoints gt 1 then
    rows:=[];
    for j:=1 to infpoints-1 do
      row:=[];
      for i:=1 to #omegax do
        row cat:= hodge_hybrid_Q_coordinates(Coefficient(omegax[i][2*g+j],-1));
      end for;
      Append(~rows,row);
    end for;
    if Matrix(Qrat,rows) ne H`eta_matrix then
      return false,"eta_matrix differs from the residues of omegax";
    end if;
    if Rank(H`eta_matrix) ne infpoints-1 then
      return false,"eta_matrix does not have rank infpoints-1";
    end if;
  end if;
  packed:=Eltseq(beta);
  for i:=1 to d do
    packed cat:= [Coefficient(gamma[i],j):j in [0..degx]];
  end for;
  if #packed ne Nrows(A) or Vector(Qrat,packed)*A ne Vector(Qrat,v) then
    return false,"(beta,gamma) do not reproduce the principal parts";
  end if;
  for i:=1 to #H`b0funx do
    if Valuation(H`b0funx[i][1]) lt 0 then
      return false,"b0_1 has a pole at infinity";
    end if;
  end for;
  if H`b0_bpt[1] ne 1 then
    return false,"b0_1 is not 1 at the base point";
  end if;
  check:=Parent(H`b0_bpt[1])!0;
  for i:=1 to d do
    check +:= Evaluate(gamma[i],H`x_bpt)*H`b0_bpt[i];
  end for;
  if not IsZero(check) then
    return false,"normalised gamma does not vanish at the base point";
  end if;
  return true,"";
end function;

hodge_hybrid_data_from_ambient_cached_diagnostic:=function(H,Z,solver_cache:
    validate:=false, printlevel:=0)

  ttotal:=Cputime();
  Qrat:=RationalField();
  g:=H`g; d:=H`d;
  infpoints:=H`infpoints; infplaces:=[1..#H`Omegax];
  omegax:=H`omegax; Omegax:=H`Omegax;
  b0funx:=H`b0funx; xfunx:=H`xfunx;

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
        zOmega +:= entry[2]*Omegax[i][entry[1]];
      end for;
      val +:= omegax[i][j]*zOmega;
    end for;
    Append(~omegaZOmega,val);
  end for;

  if infpoints eq 1 then
    eta:=Vector(Qrat,[]);
  else
    v:=[];
    for i:=1 to #infplaces do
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
    // v15: sum_k Omega_j*Z[j,k]*Omega_k = Omega_j*(sum_k Z[j,k]*Omega_k),
    // as for eta: 2g series products per place instead of up to 2g*g.  The
    // coefficients are exact, so they are unchanged; the absolute precision
    // can only rise (cancellation inside the sum), and only coefficients
    // through t^-1 are read below.  Rows with no entry still add nothing.
    for j:=1 to 2*g do
      if #z_right_rows[j] gt 0 then
        zOmega_right:=Parent(Omegax[i][1])!0;
        for entry in z_right_rows[j] do
          zOmega_right +:= entry[2]*Omegax[i][entry[1]];
        end for;
        gxi +:= Omegax[i][j]*zOmega_right;
      end if;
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
  poleorder0:=poleorder;

  xpowers:=[* *];
  for i:=1 to #infplaces do
    Append(~xpowers,[Parent(xfunx[i])!1]);
  end for;

  // v15: v14 tried degx = 0,1,2,... until the system was consistent, one
  // exact IsConsistent per degree. The system at degx says exactly that the
  // principal parts agree (poleorder is below every term's valuation), so
  // it is consistent iff degx >= D, the minimal degree, and every solution
  // is the unique (beta,gamma) up to a constant in gamma_1. The search now
  // starts at the previous correspondence's final degx and, when
  // V15HodgeAprioriDegree applies (efr ambient), at most at its bound.
  //  * Inconsistent at the start: D > start, and the growing loop continues
  //    from start+1 with the same poleorder and matrices as v14, so it ends
  //    at D with v14's A, v and solution.
  //  * Consistent at once (start > 0): D <= start. If the left kernel of A
  //    is exactly the constants (V15HodgeKernelIsConstants, cached per
  //    matrix), our solution is v14's plus a constant in gamma_1, so beta
  //    and the normalised gamma are identical, and D = max(0, max deg
  //    gamma_i). Otherwise, or if the start trial raises an error, the v14
  //    loop runs from 0.
  // degx and poleorder are reported as v14's (at D); the exact checks
  // below use the system actually solved.
  degx_prev:=-1;
  if assigned solver_cache`last_degx then
    degx_prev:=solver_cache`last_degx;
  end if;
  degx_apriori:=V15HodgeAprioriDegree(H,poleorder0);
  if degx_prev ge 0 and degx_apriori ge 0 then
    degx_start:=Minimum(degx_prev,degx_apriori);
  elif degx_prev ge 0 then
    degx_start:=degx_prev;
  else
    degx_start:=Maximum(0,degx_apriori);
  end if;

  done:=false;
  degx:=0;
  kdone:=-1;
  start_accepted:=false;
  gamma_solves:=0;
  matrix_build_seconds:=0;
  solver_cache_hits_before:=solver_cache`hits;
  solver_cache_misses_before:=solver_cache`misses;
  if degx_start gt 0 then
    start_ran:=false;
    try
      suc,sol,A,v,poleorder_start,xpowers_start,solver_cache_start,build_elapsed:=
        V15HodgeGammaAttempt(H,gx,xpowers,poleorder0,-1,degx_start,
          solver_cache,printlevel);
      start_ran:=true;
    catch e_start
      start_ran:=false;
    end try;
    if start_ran then
      gamma_solves +:= 1;
      solver_cache:=solver_cache_start;
      xpowers:=xpowers_start;
      matrix_build_seconds +:= build_elapsed;
      if not suc then
        degx:=degx_start+1;
        poleorder:=poleorder_start;
        kdone:=degx_start;
      else
        kernel_constant,solver_cache:=V15HodgeKernelIsConstants(A,
          poleorder_start,degx_start,g,solver_cache);
        if kernel_constant then
          done:=true;
          start_accepted:=true;
          degx:=degx_start;
          poleorder:=poleorder_start;
        elif printlevel gt 0 then
          printf " V15_HODGE_DEGX_START fallback=kernel degx_start=%o: growing from 0.\n",degx_start;
        end if;
      end if;
    elif printlevel gt 0 then
      printf " V15_HODGE_DEGX_START fallback=error degx_start=%o: growing from 0.\n",degx_start;
    end if;
  end if;
  while not done do
    suc,sol,A,v,poleorder,xpowers,solver_cache,build_elapsed:=
      V15HodgeGammaAttempt(H,gx,xpowers,poleorder,kdone,degx,
        solver_cache,printlevel);
    kdone:=degx;
    gamma_solves +:= 1;
    matrix_build_seconds +:= build_elapsed;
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
  // v15: degx_report/poleorder_report are what the v14 loop ends with.
  degx_report:=degx;
  poleorder_report:=poleorder;
  if start_accepted then
    degx_report:=Maximum([0] cat [Degree(gamma[i]) : i in [1..d]]);
    poleorder_report:=poleorder0;
    for k:=0 to degx_report do
      for i:=1 to #infplaces do
        for j:=1 to d do
          poleorder_report:=Minimum(poleorder_report,
            Valuation(b0funx[i][j])+Valuation(xpowers[i][k+1]));
        end for;
      end for;
    end for;
  end if;
  solver_cache`last_degx:=degx_report;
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

  texact:=Cputime();
  exact_ok,exact_reason:=hodge_hybrid_exact_checks(H,omegax,eta,beta,gamma,
    A,v,degx,g,d,infpoints);
  if not exact_ok then
    error "Hybrid Hodge exact check failed: " cat exact_reason;
  end if;
  exact_check_seconds:=Cputime()-texact;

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
      residue_valid and:= IsZero(Coefficient(eta_residual,-1));

      pp_residual:=gx[i];
      for j:=1 to g do
        pp_residual -:= beta[j]*Omegax[i][g+j];
      end for;
      for j:=1 to d do
        pp_residual -:= Evaluate(gamma[j],xfunx[i])*b0funx[i][j];
      end for;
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
  diag`exact_check_seconds:=exact_check_seconds;
  diag`matrix_build_seconds:=matrix_build_seconds;
  diag`solver_cache_hits:=solver_cache`hits-solver_cache_hits_before;
  diag`solver_cache_misses:=solver_cache`misses-solver_cache_misses_before;
  // v15: v14's final degx and poleorder (see the degx search above).
  diag`degx:=degx_report; diag`poleorder:=poleorder_report;
  diag`degx_start:=degx_start; diag`gamma_solves:=gamma_solves;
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
    printf " Hybrid Hodge correspondence: total=%o eta=%o gx=%o solve=%o matrix_build=%o cache_hits=%o cache_misses=%o degx=%o degx_start=%o solves=%o exact_checks=%o validated=%o valid=%o.\n",
      diag`total_seconds,eta_seconds,gx_seconds,solve_seconds,
      matrix_build_seconds,diag`solver_cache_hits,diag`solver_cache_misses,
      degx_report,degx_start,gamma_solves,exact_check_seconds,
      diag`validation_performed,diag`valid;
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
