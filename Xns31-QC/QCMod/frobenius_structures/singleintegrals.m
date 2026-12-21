load "curve_geometry/model_precompute.m";

load "precision_accounting/working_precision.m";


function QC_internal_timing_enabled(path)
  return Type(path) eq MonStgElt and #path gt 0;
end function;


procedure QCInternalRecordTiming(path,label,stage,index,seconds,p,N,g,notes)
  if QC_internal_timing_enabled(path) then
    F:=Open(path,"a");
    fprintf F,"%o\t%o\t%o\t%o\t%o\t%o\t%o\t%o\n",
      label,stage,index,seconds,p,N,g,notes;
    delete F;
  end if;
end procedure;


// Recovery is opt-in. A present unreadable or malformed file is an error,
// never a cache miss; absent per-form files are computed normally.
function EFRRecoveryFileExists(path)
  return Pipe("if test -e " cat efr_shell_quote(path) cat
    "; then printf yes; else printf no; fi", "") eq "yes";
end function;

function EFRRecoveryReadLift(path,setup,N,Nmax)
  file:=Open(path,"r"); value:=ReadObject(file); delete file;
  assert Type(value) eq Tup and #value eq 8;
  assert value[1] cmpeq "qcmod-v5-frobenius-lift";
  assert value[2] eq setup`Q and value[3] eq setup`p;
  assert value[4] eq N and value[5] eq Nmax;
  assert value[6] eq setup`r and value[7] eq setup`W0;
  assert Nrows(value[8]) eq Degree(setup`Q) and
    Ncols(value[8]) eq Degree(setup`Q);
  return value[8];
end function;

load "frobenius_structures/form_jobs.m";


frobmatrix:=function(Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,frobmatb0r,red_list_fin,red_list_inf,basis,integrals,quo_map :
    timing_file:="",timing_label:="",printlevel:=0,
    reduction_method:="prepared",reduction_context:=0)
  F,f0list,finflist,fendlist,frob_basis_images:=frobmatrix_with_images(
    Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,frobmatb0r,red_list_fin,
    red_list_inf,basis,integrals,quo_map : timing_file:=timing_file,
    timing_label:=timing_label,printlevel:=printlevel,
    reduction_method:=reduction_method,reduction_context:=reduction_context);
  return F,f0list,finflist,fendlist;
end function;



cohomology_static_format:=recformat<Q,p,N,g,r,Delta,s,W0,W0inv,Winf,Winfinv,W,G,G0,Ginf,Jinf,Tinf,Tinfinv,J0,T0,T0inv,e0,einf,delta,normalized_algebra>;

cohomology_setup_format:=recformat<Q,p,N,g,r,Delta,s,W0,W0inv,Winf,Winfinv,W,G,G0,Ginf,Jinf,Tinf,Tinfinv,J0,T0,T0inv,e0,einf,delta,useU,useY,basis0,basis1,basis2,basis,integrals,quo_map>;

// Kept separate from cohomology_setup_format so old serialized setup records
// remain readable.  This record retains both sides of the full exact ambient
// basis change.  It can be produced for free during a fresh basis_coho call or
// reconstructed once from a legacy setup's quotient map.
cohomology_ambient_basis_format:=recformat<
  version,Q,r,d,deg_bound_E0,dimH1X,dimH1Y,source_p,source_useU,source_useY,
  linear_algebra_method,basis_matrix,quo_map,integrals>;


cohomology_basis_dimensions:=function(obj)
  d:=Degree(obj`Q);
  W:=obj`W;
  deg_bound_E0:=Degree(obj`r)-ord_0_mat(W)-ord_inf_mat(W)-2;
  return d,deg_bound_E0,d*(deg_bound_E0+1);
end function;


cohomology_ambient_row_to_form:=function(row,d,deg_bound_E0)
  Qx<x>:=PolynomialRing(RationalField());
  Qxd:=RSpace(Qx,d);
  form:=Qxd!0;
  width:=deg_bound_E0+1;
  if #Eltseq(row) ne d*width then
    error "Ambient row has an unexpected length";
  end if;
  for i:=1 to d do
    for j:=0 to deg_bound_E0 do
      form[i]+:=row[(i-1)*width+j+1]*x^j;
    end for;
  end for;
  return form;
end function;


cohomology_ambient_cache_record:=function(static,basis_matrix,quo_map,integrals,
    dimH1Y,source_useU,source_useY,linear_algebra_method)
  d,deg_bound_E0,dimE0:=cohomology_basis_dimensions(static);
  if Nrows(basis_matrix) lt dimH1Y or Ncols(basis_matrix) ne dimE0 then
    error "Ambient basis matrix has an unexpected dimension";
  end if;
  cache:=rec<cohomology_ambient_basis_format|>;
  cache`version:=2; cache`Q:=static`Q; cache`r:=static`r;
  cache`d:=d; cache`deg_bound_E0:=deg_bound_E0;
  cache`dimH1X:=2*static`g; cache`dimH1Y:=dimH1Y;
  cache`source_p:=static`p; cache`source_useU:=source_useU;
  cache`source_useY:=source_useY;
  cache`linear_algebra_method:=linear_algebra_method;
  // Promotion only consumes the H1(Y) rows, not the ambient complements.
  cache`basis_matrix:=source_useU select basis_matrix else RowSubmatrix(basis_matrix,1,dimH1Y);
  cache`quo_map:=quo_map;
  cache`integrals:=integrals;
  return cache;
end function;

cohomology_static_data:=function(Q,p,N : printlevel := 0,
    automatic_bases:=true,balance_bases:=true,reduce_basis_heights:=true,
    preparation_checkpoint_prefix:="",prepare_normalized_algebra:=false,
    balance_repair:=true,balance_multimodular_kernel:=true) // v15: see QCModAffine
  // Compute the Q,p dependent cohomology data which is shared by h1_basis
  // and coleman_data.  This avoids recomputing genus, W0, Winf, connection
  // matrices and Jordan data when QCModAffine first constructs a symplectic
  // basis and then constructs Coleman data.

  if not IsIrreducible(Q) then
    error "Curve is not irreducible";
  end if;

  pl:=printlevel;
  d:=Degree(Q);

  t1:=Cputime();
  g:=genus(Q,p);
  t2:=Cputime();
  if pl gt 1 then print "time for genus: ", t2-t1; print "computed genus "; end if;

  r,Delta,s:=auxpolys(Q);
  if (FiniteField(p)!LeadingCoefficient(Delta) eq 0) or (Degree(r) lt 1) or (not smooth(r,p)) then
    error "bad prime";
  end if;

  t1:=Cputime();
  if automatic_bases then
    W0,Winf,W0inv,Winfinv,W,compactQ:=efr_model_bases(Q,p:
      balance:=balance_bases,reduce_heights:=reduce_basis_heights,profile:=pl gt 0,
      checkpoint_prefix:=preparation_checkpoint_prefix,
      balance_repair:=balance_repair,multimodular_kernel:=balance_multimodular_kernel);
  else
    W0:=mat_W0(Q);W0inv:=W0^-1;
    Winf:=mat_Winf(Q);Winfinv:=Winf^-1;
    W:=Winf*W0inv;compactQ:=0;
  end if;
  if not (is_integral(W0,p) and is_integral(W0inv,p) and
          is_integral(Winf,p) and is_integral(Winfinv,p)) then
    error "bad prime: integral basis condition";
  end if;
  if pl gt 0 then printf "EFR_STATIC bases_cpu=%o\n",Cputime(t1);end if;

  t1 :=Cputime();
  phase_timer:=coho_profile_start("static_connection",pl gt 0);
  G:=con_mat(Q,Delta,s);
  coho_profile_end("static_connection",phase_timer,pl gt 0);
  t2 := Cputime();
  if pl gt 1 then print "time for G: ", t2-t1; print "computed G"; end if;

  t1 := Cputime();
  phase_timer:=coho_profile_start("static_gauge_connections",pl gt 0);
  G0:=(W0*Evaluate(G,Parent(W0[1,1]).1)+ddx_mat(W0))*W0inv;
  // Gauge transformation through the known diagonal monomial transition.
  // This is the identity (W*G0+W')*W^-1, without a second dense product.
  K:=BaseRing(W);xx:=K.1;
  diagonal:=&and[W[i,j] eq 0:i,j in [1..d]|i ne j];
  if diagonal then
    Ginf:=Matrix(K,[[W[i,i]*G0[i,j]/W[j,j]:j in [1..d]]:i in [1..d]]);
    for i in [1..d] do Ginf[i,i]+:=Derivative(W[i,i])/W[i,i];end for;
  else
    Ginf:=(W*G0+ddx_mat(W))*W^-1;
  end if;
  t2 := Cputime();
  coho_profile_end("static_gauge_connections",phase_timer,pl gt 0);
  if pl gt 1 then print "time for G0, Ginf ", t2-t1; print "computed G0, Ginf"; end if;

  t1:=Cputime();
  phase_timer:=coho_profile_start("static_residue_jordan",pl gt 0);
  Jinf,Tinf,Tinfinv:=jordan_inf(Ginf);
  J0,T0,T0inv:=FastJordan0(r,G0:CompactQ:=compactQ,W0:=W0);
  e0,einf:=ram(J0,Jinf);
  t2:=Cputime();
  coho_profile_end("static_residue_jordan",phase_timer,pl gt 0);
  if pl gt 1 then print "Jordan times: ", t2-t1; end if;

  delta:=flog(p,-(ord_0_mat(W)+1)*einf)+flog(p,(Floor((2*g-2)/d)+1)*einf);

  out:=rec<cohomology_static_format|>;
  out`Q:=Q; out`p:=p; out`N:=N; out`g:=g; out`r:=r; out`Delta:=Delta; out`s:=s;
  out`W0:=W0; out`W0inv:=W0inv; out`Winf:=Winf; out`Winfinv:=Winfinv; out`W:=W;
  out`G:=G; out`G0:=G0; out`Ginf:=Ginf;
  // The established power lift does not consume this optional diagnostic.
  // Intrinsic callers still construct and certify it explicitly on demand.
  if prepare_normalized_algebra then
    algebra_timer:=coho_profile_start("alternative_normalized_algebra",pl gt 0);
    out`normalized_algebra:=AlternativeNormalizedAlgebra(Q,W0,p:connection:=G0,known_inverse:=W0inv,known_discriminant:=Delta,profile:=pl gt 0);
    coho_profile_end("alternative_normalized_algebra",algebra_timer,pl gt 0);
  end if;
  out`Jinf:=Jinf; out`Tinf:=Tinf; out`Tinfinv:=Tinfinv; out`J0:=J0; out`T0:=T0; out`T0inv:=T0inv;
  out`e0:=e0; out`einf:=einf; out`delta:=delta;
  return out;
end function;

cohomology_setup_and_ambient_from_static:=function(static :
    useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],printlevel:=0,
    linear_algebra_method:="deferred",validate_linear_algebra:=false,
    prepared_residues:=true,profile:=false,checkpoint:=[* *],
    finite_validation_method:="local",lattice_saturation:="p_local",
    differential_shortening_digits:=192)
  // Add the chosen cohomology basis and quotient map to static cohomology data.
  // The expensive algebraic setup in cohomology_static_data is reused.

  pl:=printlevel;
  if pl gt 1 then print "starting basis_coho"; end if;
  t1:=Cputime();
  basis,integrals,quo_map,cached_basis2,ambient_basis_matrix:=basis_coho(static`Q,static`p,static`r,static`W0,static`Winf,static`G0,static`Ginf,
                                      static`J0,static`Jinf,static`T0inv,static`Tinfinv,
                                      useU,useY,basis0,basis1,basis2 :
                                      linear_algebra_method:=linear_algebra_method,
                                      validate_linear_algebra:=validate_linear_algebra,
                                      prepared_residues:=prepared_residues,profile:=profile,
                                      finite_validation_method:=finite_validation_method,
                                      lattice_saturation:=lattice_saturation,
                                      differential_shortening_digits:=differential_shortening_digits,
                                      jordan_bases:=static`T0,transition_matrix:=static`W,checkpoint:=checkpoint);
  t2:=Cputime();
  if pl gt 1 then print "time for basis coho: ",t2-t1; end if;

  out:=rec<cohomology_setup_format|>;
  out`Q:=static`Q; out`p:=static`p; out`N:=static`N; out`g:=static`g; out`r:=static`r; out`Delta:=static`Delta; out`s:=static`s;
  out`W0:=static`W0; out`W0inv:=static`W0inv; out`Winf:=static`Winf; out`Winfinv:=static`Winfinv; out`W:=static`W;
  out`G:=static`G; out`G0:=static`G0; out`Ginf:=static`Ginf;
  out`Jinf:=static`Jinf; out`Tinf:=static`Tinf; out`Tinfinv:=static`Tinfinv; out`J0:=static`J0; out`T0:=static`T0; out`T0inv:=static`T0inv;
  out`e0:=static`e0; out`einf:=static`einf; out`delta:=static`delta;
  out`useU:=useU; out`useY:=useY; out`basis0:=basis0; out`basis1:=basis1;
  // Store the actual H^1(Y)/H^1(X) rows computed by basis_coho.  On an
  // H^1(X)-only setup these are deliberately left in the normalization used
  // by the full ambient matrix and serve as the promotion cache below.
  out`basis2:=cached_basis2;
  out`basis:=basis; out`integrals:=integrals; out`quo_map:=quo_map;
  ambient_cache:=cohomology_ambient_cache_record(static,ambient_basis_matrix,
    quo_map,integrals,2*static`g+#cached_basis2,useU,useY,
    linear_algebra_method);
  return out,ambient_cache;
end function;


cohomology_setup_from_static:=function(static :
    useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],printlevel:=0,
    linear_algebra_method:="deferred",validate_linear_algebra:=false,
    prepared_residues:=true,profile:=false,checkpoint:=[* *],
    finite_validation_method:="local",lattice_saturation:="p_local",
    differential_shortening_digits:=192)
  setup,ambient_cache:=cohomology_setup_and_ambient_from_static(static :
    useU:=useU,useY:=useY,basis0:=basis0,basis1:=basis1,basis2:=basis2,
    printlevel:=printlevel,linear_algebra_method:=linear_algebra_method,
    validate_linear_algebra:=validate_linear_algebra,
    prepared_residues:=prepared_residues,profile:=profile,checkpoint:=checkpoint,
    finite_validation_method:=finite_validation_method,
    lattice_saturation:=lattice_saturation,
    differential_shortening_digits:=differential_shortening_digits);
  // The standalone wrapper also accepts recovery callbacks, as the public
  // H1(Y) fallback already supplied them.
  return setup;
end function;

cohomology_h1y_extra_dimension:=function(setup)
  // The residue space at infinity has one coordinate for every geometric
  // point over infinity.  The sum-of-residues relation removes one class.
  residue_dimension:=#[i : i in [1..Nrows(setup`Jinf)] |
    IsZero(setup`Jinf[i,i])];
  extra_dimension:=residue_dimension-1;
  if extra_dimension lt 0 then extra_dimension:=0; end if;
  return extra_dimension;
end function;

cohomology_p_normalize_form:=function(form,p,deg_bound_E0)
  flat:=polys_to_vec(Eltseq(form),deg_bound_E0);
  valdenom:=0;
  for c in Eltseq(flat) do
    valdenom:=Minimum(valdenom,Valuation(c,p));
  end for;
  return p^(-valdenom)*form;
end function;


cohomology_validate_ambient_cache:=procedure(obj,cache)
  d,deg_bound_E0,dimE0:=cohomology_basis_dimensions(obj);
  if not cache`version in {1,2} or cache`Q ne obj`Q or cache`r ne obj`r or
      cache`d ne d or cache`deg_bound_E0 ne deg_bound_E0 then
    error "Ambient-basis cache does not match this plane model";
  end if;
  if cache`dimH1X ne 2*obj`g or
      Nrows(cache`basis_matrix) lt cache`dimH1Y or
      Ncols(cache`basis_matrix) ne dimE0 or
      Nrows(cache`quo_map) ne dimE0 or not Ncols(cache`quo_map) in {dimE0,cache`dimH1Y+#cache`integrals} then
    error "Ambient-basis cache has incompatible dimensions";
  end if;
end procedure;


cohomology_upgrade_legacy_h1_setup:=function(h1_setup :
    printlevel:=0,validate:=true)
  // Legacy H1 setup checkpoints contain the full inverse ambient basis but
  // not the ambient rows themselves.  Invert once, retain the complete
  // rational basis for future reuse, and attach the H1(Y)/H1(X) rows needed
  // by the inexpensive promotion path.
  if h1_setup`useU or h1_setup`useY then
    error "Legacy upgrade expects an H1(X)-only setup";
  end if;
  d,deg_bound_E0,dimE0:=cohomology_basis_dimensions(h1_setup);
  if printlevel gt 0 then
    printf " Reconstructing %o-row rational ambient basis from legacy quotient map.\n",
      dimE0;
  end if;
  tupgrade:=Cputime();
  if Ncols(h1_setup`quo_map) ne dimE0 then
    error "A selected quotient map requires its matching ambient-basis checkpoint";
  end if;
  ambient_basis_matrix:=h1_setup`quo_map^(-1);
  expected_extra:=cohomology_h1y_extra_dimension(h1_setup);
  dimH1Y:=2*h1_setup`g+expected_extra;
  cache:=cohomology_ambient_cache_record(h1_setup,ambient_basis_matrix,
    h1_setup`quo_map,h1_setup`integrals,dimH1Y,false,false,
    "legacy_upgrade");

  upgraded:=h1_setup;
  Qx<x>:=PolynomialRing(RationalField());
  Qxd:=RSpace(Qx,d);
  upgraded`basis2:=[Qxd |
    cohomology_ambient_row_to_form(ambient_basis_matrix[i],d,deg_bound_E0)
      : i in [2*h1_setup`g+1..dimH1Y]];

  if validate then
    old_h1_matrix:=Matrix(RationalField(),[
      Eltseq(polys_to_vec(Eltseq(v),deg_bound_E0))
        : v in h1_setup`basis]);
    if old_h1_matrix ne
        Submatrix(ambient_basis_matrix,1,1,2*h1_setup`g,dimE0) then
      error "Legacy quotient-map inversion did not recover the saved H1 basis";
    end if;
    leading_inverse:=Submatrix(h1_setup`quo_map,1,1,dimE0,dimH1Y);
    if Submatrix(ambient_basis_matrix,1,1,dimH1Y,dimE0)
        *leading_inverse ne IdentityMatrix(RationalField(),dimH1Y) then
      error "Recovered ambient basis failed exact leading-block validation";
    end if;
  end if;
  if printlevel gt 0 then
    printf " Legacy ambient upgrade complete in %o seconds; cached %o H1(Y) forms.\n",
      Cputime()-tupgrade,expected_extra;
  end if;
  return upgraded,cache;
end function;


cohomology_setup_and_ambient_from_cache:=function(static,source_cache :
    printlevel:=0,validate:=true)
  // Reuse a complete rational ambient basis for an H1(X) setup.  A source
  // basis normalized at another prime is still a valid rational basis; only
  // negative valuations at the target prime need to be cleared.  Row scaling
  // is mirrored by inverse column scaling, so no new full inverse is needed.
  cohomology_validate_ambient_cache(static,source_cache);
  d,deg_bound_E0,dimE0:=cohomology_basis_dimensions(static);
  expected_extra:=#[i : i in [1..Nrows(static`Jinf)] |
    IsZero(static`Jinf[i,i])]-1;
  if expected_extra lt 0 then expected_extra:=0; end if;
  dimH1X:=2*static`g;
  dimH1Y:=dimH1X+expected_extra;
  if source_cache`dimH1Y ne dimH1Y then
    error "Ambient-basis cache has an incompatible H1(Y) dimension";
  end if;

  ambient_basis_matrix:=Matrix(source_cache`basis_matrix);
  quo_map:=Matrix(source_cache`quo_map);
  for i:=1 to dimH1X do
    valdenom:=0;
    for j:=1 to dimE0 do
      valdenom:=Minimum(valdenom,Valuation(ambient_basis_matrix[i,j],static`p));
    end for;
    scale:=RationalField()!(static`p^(-valdenom));
    if scale ne 1 then
      for j:=1 to dimE0 do
        ambient_basis_matrix[i,j]*:=scale;
        quo_map[j,i]/:=scale;
      end for;
    end if;
  end for;

  Qx<x>:=PolynomialRing(RationalField());
  Qxd:=RSpace(Qx,d);
  basis:=[Qxd |
    cohomology_ambient_row_to_form(ambient_basis_matrix[i],d,deg_bound_E0)
      : i in [1..dimH1X]];
  cached_basis2:=[Qxd |
    cohomology_ambient_row_to_form(ambient_basis_matrix[i],d,deg_bound_E0)
      : i in [dimH1X+1..dimH1Y]];

  if validate then
    selected_matrix:=Submatrix(ambient_basis_matrix,1,1,dimH1Y,dimE0);
    selected_inverse:=Submatrix(quo_map,1,1,dimE0,dimH1Y);
    if selected_matrix*selected_inverse ne
        IdentityMatrix(RationalField(),dimH1Y) then
      error "Reused ambient basis failed exact leading-block validation";
    end if;
  end if;

  out:=rec<cohomology_setup_format|>;
  out`Q:=static`Q; out`p:=static`p; out`N:=static`N;
  out`g:=static`g; out`r:=static`r; out`Delta:=static`Delta;
  out`s:=static`s; out`W0:=static`W0; out`W0inv:=static`W0inv;
  out`Winf:=static`Winf; out`Winfinv:=static`Winfinv;
  out`W:=static`W; out`G:=static`G; out`G0:=static`G0;
  out`Ginf:=static`Ginf; out`Jinf:=static`Jinf;
  out`Tinf:=static`Tinf; out`Tinfinv:=static`Tinfinv;
  out`J0:=static`J0; out`T0:=static`T0; out`T0inv:=static`T0inv;
  out`e0:=static`e0; out`einf:=static`einf; out`delta:=static`delta;
  out`useU:=false; out`useY:=false; out`basis0:=[];
  out`basis1:=[]; out`basis2:=cached_basis2; out`basis:=basis;
  out`integrals:=source_cache`integrals; out`quo_map:=quo_map;

  target_cache:=cohomology_ambient_cache_record(static,ambient_basis_matrix,
    quo_map,source_cache`integrals,dimH1Y,false,false,
    source_cache`linear_algebra_method cat "_reused");
  if printlevel gt 0 then
    printf " Reused rational ambient basis for H1(X): dimension %o, target p=%o.\n",
      dimE0,static`p;
  end if;
  return out,target_cache;
end function;

// Exact, block-aware promotion of H1(X) to H1(Y).  The cached selected
// quotient columns P are a right inverse of the old H1(Y) row basis M.
// Thus C = Mnew*P determines a proposed basis change; C*M=Mnew certifies
// membership, and an exact inverse of C certifies equality of the spans.
// QCMod normally supplies C before p-normalization, so no recovery is needed.

cohomology_h1y_transform_product:=function(C,M)
  // Copy/scalings of unchanged basis rows are common.  Multiply the remaining
  // rows as one block, restricted to columns of C that actually occur.
  out:=ZeroMatrix(Rationals(),Nrows(C),Ncols(M));
  mixed:=[];
  for i in [1..Nrows(C)] do
    support:=[j:j in [1..Ncols(C)]|C[i,j] ne 0];
    if #support eq 1 then
      out[i]:=C[i,support[1]]*M[support[1]];
    elif #support gt 1 then
      Append(~mixed,i);
    end if;
  end for;
  if #mixed gt 0 then
    support:=[j:j in [1..Ncols(C)]|exists{i:i in mixed|C[i,j] ne 0}];
    block:=Submatrix(C,mixed,support)*RowSubmatrix(M,support);
    for k in [1..#mixed] do out[mixed[k]]:=block[k];end for;
  end if;
  return out;
end function;

cohomology_h1y_inverse_transform:=function(C,g : profile:=false)
  // The usual transform is lower triangular on H1(X): a diagonal scaling
  // of holomorphic forms and an arbitrary complementary g-by-g block.
  // Logarithmic forms are only rescaled.  Invert that small block, with a
  // general exact fallback for callers that request another H1(Y) basis.
  n:=Nrows(C);assert Ncols(C) eq n;
  block_form:=n ge 2*g and &and[C[i,j] eq 0:
    i,j in [1..n] | (i le g and i ne j) or
      (i gt 2*g and i ne j) or (i le 2*g and j gt 2*g)];
  if block_form then
    if not &and[C[i,i] ne 0:i in [1..g] cat [2*g+1..n]] then
      error "Singular H1Y basis scaling";
    end if;
    D:=Submatrix(C,g+1,g+1,g,g);
    Di:=efr_crt_solve(D,IdentityMatrix(Rationals(),g):profile:=profile);
    X:=ZeroMatrix(Rationals(),n,n);
    for i in [1..g] cat [2*g+1..n] do X[i,i]:=1/C[i,i];end for;
    InsertBlock(~X,Di,g+1,g+1);
    lower:=-Di*Submatrix(C,g+1,1,g,g);
    for j in [1..g],i in [1..g] do lower[i,j]/:=C[j,j];end for;
    InsertBlock(~X,lower,g+1,1);
  else
    X:=efr_crt_solve(C,IdentityMatrix(Rationals(),n):profile:=profile);
  end if;
  assert C*X eq IdentityMatrix(Rationals(),n);
  if profile then printf "EFR_H1Y_INVERSE dimension=%o solved=%o block=%o certified=true\n",
    n,block_form select g else n,block_form;end if;
  return X;
end function;

cohomology_setup_Y_from_h1_setup:=function(h1_setup :
    basis0:=[],basis1:=[],basis2:=[],printlevel:=0,validate:=true,
    h1_basis_change:=0,profile:=false)
  // h1_basis_change, when supplied, acts on the 2g source rows BEFORE the
  // p-integral row normalization below.  It is a hint, never trusted without
  // an exact basis identity.  The generic path uses the certified dual map.
  // No new record fields or checkpoint formats are introduced in v3.
  if h1_setup`useU or h1_setup`useY then
    error "H1-to-H1Y promotion requires a source setup with useU=false and useY=false";
  end if;
  g:=h1_setup`g;p:=h1_setup`p;d:=Degree(h1_setup`Q);
  if #h1_setup`basis ne 2*g then error "Unexpected projective H1 basis dimension";end if;
  expected_extra:=cohomology_h1y_extra_dimension(h1_setup);
  if #h1_setup`basis2 ne expected_extra then error "Incompatible H1Y promotion cache";end if;

  timer:=coho_profile_start("h1y_cached_transition",profile);
  // W and W0inv were certified during static preparation.  Do not recompute
  // a rational-function matrix inverse just to determine pole bounds.
  W:=h1_setup`W;
  assert Nrows(W) eq d and Ncols(W) eq d;
  if validate then
    diagonal:=&and[W[i,j] eq 0:i,j in [1..d]|i ne j];
    if diagonal then
      assert &and[W[i,i]*h1_setup`W0[i,j] eq h1_setup`Winf[i,j]:i,j in [1..d]];
    else
      assert W*h1_setup`W0 eq h1_setup`Winf;
    end if;
  end if;
  deg_bound_E0:=Degree(h1_setup`r)-ord_0_mat(W)-ord_inf_mat(W)-2;
  dimE0:=d*(deg_bound_E0+1);
  coho_profile_end("h1y_cached_transition",timer,profile);

  timer:=coho_profile_start("h1y_assemble_rows",profile);
  Qx<x>:=PolynomialRing(RationalField());Qxd:=RSpace(Qx,d);
  if basis0 eq [] and basis1 eq [] then
    new_h1:=[Qxd|Qxd!v:v in h1_setup`basis];
  else
    if #basis0 ne g or #basis1 ne g then error "Unexpected supplied H1 basis dimension";end if;
    new_h1:=[Qxd|Qxd!v:v in basis0 cat basis1];
  end if;
  if basis2 eq [] then
    new_extra:=[Qxd|Qxd!v:v in h1_setup`basis2];
  else
    if #basis2 ne expected_extra then error "Unexpected logarithmic basis dimension";end if;
    new_extra:=[Qxd|Qxd!v:v in basis2];
  end if;
  new_selected:=[Qxd|];scales:=[Rationals()|];
  for v in new_h1 cat new_extra do
    // polys_to_vec truncates above its bound.  Reject such input rather
    // than accidentally certifying only a truncated differential.
    if exists{f:f in Eltseq(v)|Degree(f) gt deg_bound_E0} then
      error "Requested H1Y differential exceeds the ambient degree bound";
    end if;
    coefficients:=Eltseq(polys_to_vec(Eltseq(v),deg_bound_E0));
    valdenom:=Minimum([0] cat [Valuation(c,p):c in coefficients|c ne 0]);
    scale:=p^(-valdenom);Append(~scales,scale);Append(~new_selected,scale*v);
  end for;
  old_selected:=[Qxd|Qxd!v:v in h1_setup`basis cat h1_setup`basis2];
  assert &and[&and[Degree(f) le deg_bound_E0:f in Eltseq(v)]:v in old_selected];
  dimH1Y:=#old_selected;
  assert dimH1Y eq 2*g+expected_extra;
  old_matrix:=Matrix(Rationals(),[Eltseq(polys_to_vec(Eltseq(v),deg_bound_E0)):v in old_selected]);
  new_matrix:=Matrix(Rationals(),[Eltseq(polys_to_vec(Eltseq(v),deg_bound_E0)):v in new_selected]);
  assert Ncols(old_matrix) eq dimE0;
  old_quo_map:=h1_setup`quo_map;
  if Nrows(old_quo_map) ne dimE0 or not Ncols(old_quo_map) in {dimE0,dimH1Y+#h1_setup`integrals} then
    error "Source quotient map has an unexpected dimension";
  end if;
  P:=ColumnSubmatrix(old_quo_map,1,dimH1Y);
  // Removing zero rows here is exact.  The unselected primitive columns in
  // old_quo_map are retained unchanged, including in the legacy square map.
  active:=[i:i in [1..dimE0]|not IsZero(P[i])];
  Pc:=RowSubmatrix(P,active);
  Mc:=ColumnSubmatrix(old_matrix,active);
  if profile then printf "EFR_H1Y_DIMENSIONS ambient=%o forms=%o active_dual_rows=%o supplied_transform=%o\n",
    dimE0,dimH1Y,#active,not (h1_basis_change cmpeq 0);end if;
  coho_profile_end("h1y_assemble_rows",timer,profile);

  timer:=coho_profile_start("h1y_old_duality",profile);
  // This identity certifies independence of the old rows; rational Rank(M)
  // is unnecessary.  It also rejects an incompatible/corrupted dual cache.
  if Mc*Pc ne IdentityMatrix(Rationals(),dimH1Y) then error "Invalid cached H1Y dual map";end if;
  coho_profile_end("h1y_old_duality",timer,profile);

  timer:=coho_profile_start("h1y_basis_transform",profile);
  if not (h1_basis_change cmpeq 0) then
    if Nrows(h1_basis_change) ne 2*g or Ncols(h1_basis_change) ne 2*g then
      error "Supplied H1 basis change has the wrong dimension";
    end if;
    transform:=IdentityMatrix(Rationals(),dimH1Y);
    InsertBlock(~transform,ChangeRing(h1_basis_change,Rationals()),1,1);
    if basis2 ne [] then
      extra_transform:=RowSubmatrix(ColumnSubmatrix(new_matrix,active),[2*g+1..dimH1Y])*Pc;
      for i in [2*g+1..dimH1Y] do transform[i]:=extra_transform[i-2*g]/scales[i];end for;
    end if;
    for i in [1..dimH1Y] do transform[i]:=scales[i]*transform[i];end for;
  else
    transform:=ColumnSubmatrix(new_matrix,active)*Pc;
  end if;
  coho_profile_end("h1y_basis_transform",timer,profile);
  timer:=coho_profile_start("h1y_span_certificate",profile);
  if cohomology_h1y_transform_product(transform,old_matrix) ne new_matrix then
    error "Requested H1Y basis or supplied transformation does not match the cached span";
  end if;
  coho_profile_end("h1y_span_certificate",timer,profile);

  timer:=coho_profile_start("h1y_small_inverse",profile);
  inverse:=cohomology_h1y_inverse_transform(transform,g:profile:=profile);
  coho_profile_end("h1y_small_inverse",timer,profile);
  timer:=coho_profile_start("h1y_quotient_update",profile);
  // Retain the established explicit checkpoint/API representation while
  // doing the multiplication only on nonzero rows of the selected map.
  Pnewc:=Transpose(cohomology_h1y_transform_product(Transpose(inverse),Transpose(Pc)));
  new_first_columns:=ZeroMatrix(Rationals(),dimE0,dimH1Y);
  for i in [1..#active] do new_first_columns[active[i]]:=Pnewc[i];end for;
  new_quo_map:=Matrix(old_quo_map);InsertBlock(~new_quo_map,new_first_columns,1,1);
  coho_profile_end("h1y_quotient_update",timer,profile);
  timer:=coho_profile_start("h1y_new_duality",profile);
  if validate then
    if ColumnSubmatrix(new_matrix,active)*Pnewc ne IdentityMatrix(Rationals(),dimH1Y) then
      error "Promoted quotient map failed its exact leading-block validation";
    end if;
  end if;
  coho_profile_end("h1y_new_duality",timer,profile);

  out:=rec<cohomology_setup_format|>;
  out`Q:=h1_setup`Q; out`p:=h1_setup`p; out`N:=h1_setup`N;
  out`g:=h1_setup`g; out`r:=h1_setup`r; out`Delta:=h1_setup`Delta;
  out`s:=h1_setup`s; out`W0:=h1_setup`W0; out`W0inv:=h1_setup`W0inv;
  out`Winf:=h1_setup`Winf; out`Winfinv:=h1_setup`Winfinv;
  out`W:=h1_setup`W; out`G:=h1_setup`G; out`G0:=h1_setup`G0;
  out`Ginf:=h1_setup`Ginf; out`Jinf:=h1_setup`Jinf;
  out`Tinf:=h1_setup`Tinf; out`Tinfinv:=h1_setup`Tinfinv;
  out`J0:=h1_setup`J0; out`T0:=h1_setup`T0;
  out`T0inv:=h1_setup`T0inv; out`e0:=h1_setup`e0;
  out`einf:=h1_setup`einf; out`delta:=h1_setup`delta;
  out`useU:=false; out`useY:=true; out`basis0:=basis0;
  out`basis1:=basis1; out`basis2:=new_selected[2*g+1..dimH1Y];
  out`basis:=new_selected; out`integrals:=h1_setup`integrals;
  out`quo_map:=new_quo_map;

  if printlevel gt 0 then
    printf " Promoted cached H1(X) setup to H1(Y): dimensions %o -> %o (ambient %o).\n",
      2*g,dimH1Y,dimE0;
  end if;
  return out;
end function;

cohomology_setup:=function(Q,p,N : useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],printlevel:=0, cohomology_static := 0)
  static := cohomology_static cmpeq 0 select cohomology_static_data(Q,p,N : printlevel := printlevel) else cohomology_static;
  return cohomology_setup_from_static(static : useU:=useU,useY:=useY,basis0:=basis0,basis1:=basis1,basis2:=basis2,printlevel:=printlevel);
end function;

function h1_basis(Q,p,N : cohomology_static := 0, printlevel := 0)
  // Compute a basis for H^1(X), reusing static cohomology data if supplied.
  static := cohomology_static cmpeq 0 select cohomology_static_data(Q,p,N : printlevel := printlevel) else cohomology_static;
  setup := cohomology_setup_from_static(static : useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],printlevel:=printlevel);
  return setup`basis, static`g, static`r, static`W0;
end function;

coleman_data_with_frob_images_from_setup:=function(setup : N := 0, printlevel := 0,
    timing_file := "", timing_label := "",
    reduction_method := "prepared", frobenius_backend := "auto", frobenius_checkpoint_path := "", checkpoint_prefix := "",
    restore_checkpoint_prefix := "")
  // Complete Coleman data from a precomputed cohomology setup.
  // This is the second half of the old coleman_data function.

  if IsZero(N) then N:=setup`N; end if;
  Q:=setup`Q; p:=setup`p; g:=setup`g; r:=setup`r; Delta:=setup`Delta; s:=setup`s;
  W0:=setup`W0; Winf:=setup`Winf; G0:=setup`G0; Ginf:=setup`Ginf;
  J0:=setup`J0; Jinf:=setup`Jinf; T0:=setup`T0; Tinf:=setup`Tinf; T0inv:=setup`T0inv; Tinfinv:=setup`Tinfinv;
  e0:=setup`e0; einf:=setup`einf; delta:=setup`delta;
  basis:=setup`basis; integrals:=setup`integrals; quo_map:=setup`quo_map;

  t1:=Cputime();
  tstage:=Cputime();
  Nmax:=max_prec(Q,p,N,g,W0,Winf,e0,einf:transition_matrix:=setup`W);
  QCInternalRecordTiming(timing_file,timing_label,"coleman_max_precision",0,
    Cputime()-tstage,p,N,g,Sprintf("Nmax=%o",Nmax));
  tstage:=Cputime();
  assert frobenius_backend in {"auto","power","normalized"};
  // v7.1: automatic execution must not pay for an unbounded experimental
  // generator search. The established power-basis lift is the production
  // default. Intrinsic lifting remains explicitly available for experiments.
  // Both paths retain precisely the same Nmax computation above.
  use_normalized:=frobenius_backend eq "normalized";
  if printlevel gt 0 then
    printf "EFR71_BACKEND requested=%o selected=%o generator_search=%o\n",
      frobenius_backend,use_normalized select "normalized" else "power",use_normalized;
  end if;
  restored_lift:=#restore_checkpoint_prefix gt 0;
  if restored_lift then
    // Recovery requires the saved lift; never silently pay for a new lift.
    assert not use_normalized;
    frobmatb0r:=EFRRecoveryReadLift(
      restore_checkpoint_prefix cat "_coleman_frobenius_lift.bin",setup,N,Nmax);
    printf "C17_RECOVERY_LIFT_RESTORED N=%o Nmax=%o\n",N,Nmax;
  elif use_normalized then
    frobmatb0r:=AlternativeIntrinsicLift(Q,p,Nmax-1,r,W0:profile:=printlevel gt 1 or QC_internal_timing_enabled(timing_file));
  else
    frobmatb0r:=froblift(Q,p,Nmax-1,r,Delta,s,W0:W0_inverse:=setup`W0inv,profile:=printlevel gt 1 or QC_internal_timing_enabled(timing_file));
  end if;
  QCInternalRecordTiming(timing_file,timing_label,"coleman_frobenius_lift",0,
    Cputime()-tstage,p,N,g,Sprintf("Nmax=%o",Nmax));
  if #frobenius_checkpoint_path gt 0 and not restored_lift then
    // Preserve a completed lift immediately, before the later reduction and
    // differential-matrix stages. Metadata permit exact validation before reuse.
    tc:=coho_profile_start("checkpoint_coleman_frobenius_lift",printlevel gt 0);
    try
      efr_atomic_write(frobenius_checkpoint_path,
        <"qcmod-v5-frobenius-lift",Q,p,N,Nmax,r,W0,frobmatb0r>);
    catch checkpoint_error
      printf "WARNING: optional Frobenius-lift checkpoint failed: %o\n",checkpoint_error`Object;
    end try;
    coho_profile_end("checkpoint_coleman_frobenius_lift",tc,printlevel gt 0);
  end if;
  tstage:=Cputime();
  red_list_fin,red_list_inf:=red_lists(Q,p,Nmax,r,W0,Winf,G0,Ginf,e0,einf,J0,Jinf,T0,Tinf,T0inv,Tinfinv:transition_matrix:=setup`W);
  QCInternalRecordTiming(timing_file,timing_label,"coleman_reduction_lists",0,
    Cputime()-tstage,p,N,g,
    Sprintf("finite=%o,infinite=%o",#red_list_fin,#red_list_inf));
  reduction_context:=0;
  if reduction_method eq "prepared" then
    tstage:=Cputime();
    reduction_context:=prepare_reduction_context(Q,p,N,Nmax,r,W0,Winf,
      G0,Ginf,red_list_fin,red_list_inf,basis,integrals,quo_map :
      prepare_finite_quotient_operator:=true,transition_matrix:=setup`W);
    QCInternalRecordTiming(timing_file,timing_label,
      "coleman_reduction_context",0,Cputime()-tstage,p,N,g,
      Sprintf("ambient=%o,selected=%o",Nrows(quo_map),
        Ncols(reduction_context`quo_selected)));
  end if;
  tstage:=Cputime();
  F,f0list,finflist,fendlist,frob_basis_images:=frobmatrix_with_images(
    Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,frobmatb0r,red_list_fin,
    red_list_inf,basis,integrals,quo_map :
    timing_file:=timing_file,timing_label:=timing_label,
    printlevel:=printlevel,reduction_method:=reduction_method,
    reduction_context:=reduction_context,checkpoint_prefix:=checkpoint_prefix,
    restore_checkpoint_prefix:=restore_checkpoint_prefix);
  QCInternalRecordTiming(timing_file,timing_label,"coleman_frobenius_matrix",0,
    Cputime()-tstage,p,N,g,Sprintf("forms=%o",#basis));
  t2:=Cputime();
  QCInternalRecordTiming(timing_file,timing_label,"coleman_completion_total",0,
    t2-t1,p,N,g,Sprintf("Nmax=%o,forms=%o",Nmax,#basis));
  if printlevel gt 1 then print "time for Frobenius/Coleman completion: ", t2-t1; end if;

  format:=recformat<Q,p,N,g,W0,Winf,r,Delta,s,G0,Ginf,e0,einf,delta,basis,quo_map,integrals,F,f0list,finflist,fendlist,Nmax,red_list_fin,red_list_inf,minpolys,cpm,subspace,ordinary,frobmatb0r,cohomology_setup,prepared_reduction_context>;
  out:=rec<format|>;
  out`Q:=Q; out`p:=p; out`N:=N; out`g:=g; out`W0:=W0; out`Winf:=Winf; out`r:=r; out`Delta:=Delta; out`s:=s; out`G0:=G0; out`Ginf:=Ginf;
  out`e0:=e0; out`einf:=einf; out`delta:=delta; out`basis:=basis; out`quo_map:=quo_map; out`integrals:=integrals; out`F:=F; out`f0list:=f0list;
  out`finflist:=finflist; out`fendlist:=fendlist; out`Nmax:=Nmax; out`red_list_fin:=red_list_fin; out`red_list_inf:=red_list_inf;
  out`frobmatb0r:=frobmatb0r; out`cohomology_setup:=setup;
  out`prepared_reduction_context:=reduction_context;

  return out,frob_basis_images;
end function;


coleman_data_from_setup:=function(setup : N := 0, printlevel := 0,
    timing_file := "", timing_label := "",
    reduction_method := "prepared")
  out,frob_basis_images:=coleman_data_with_frob_images_from_setup(setup :
    N:=N,printlevel:=printlevel,timing_file:=timing_file,
    timing_label:=timing_label,reduction_method:=reduction_method);
  return out;
end function;

coleman_data:=function(Q,p,N:useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],heights:=false, cohomology_static := 0, cohomology_setup := 0, printlevel := 0, reduction_method := "prepared")
  // Takes a polynomial Q in two variables x,y over the rationals which is monic in y.
  // Returns the Coleman data of the curve at p to p-adic precision N.
  // If cohomology_static or cohomology_setup is supplied, the common setup from
  // h1_basis is reused instead of recomputed.

  setup := cohomology_setup;
  if setup cmpeq 0 then
    static := cohomology_static cmpeq 0 select cohomology_static_data(Q,p,N : printlevel := printlevel) else cohomology_static;
    setup := cohomology_setup_from_static(static : useU:=useU,useY:=useY,basis0:=basis0,basis1:=basis1,basis2:=basis2,printlevel:=printlevel);
  end if;
  return coleman_data_from_setup(setup : N:=N, printlevel:=printlevel,
    reduction_method:=reduction_method);
end function;

load "disk_computations/coleman_integrals.m";
