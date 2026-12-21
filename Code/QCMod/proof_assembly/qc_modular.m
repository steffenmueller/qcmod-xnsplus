load "native_profile.m";
// July 21: JSM/JB added precision estimates
// August 21: ND added use_polys

load "coleman.m";
load "symplectic_basis.m";
load "hecke_correspondence.m";
load "frobenius_structures/hecke_algebra.m";
load "curve_geometry/modular_holomorphic.m";
load "hodge.m";
load "infinity_connection.m";
load "hodge_hybrid.m";
load "frobenius.m"; 
load "heights.m";
load "second_patch_quartic.m";
load "height_pairing.m";
load "local_height_contract.m";
load "joint_targets.m";
load "disk_computations/finite_splitting.m";
load "check_Z.m";

frob_basis_images_checkpoint_format:=recformat<Q,p,N,Nmax,basis,images>;

// A Coleman checkpoint contains its static geometry as well as cohomology.
// Losing that geometry on resume silently selects generic place construction
// and the expensive generic Hodge path. Recover it before choosing a backend.
// Only missing legacy data may fall back: mismatched supplied data fail closed.
function QC_resume_static_geometry(data,Q,p,N,supplied : profile:=false)
  timer:=coho_profile_start("v9_resume_static_geometry",profile);
  assert data`Q eq Q and data`p eq p and data`N eq N;
  S:=supplied; origin:="supplied";
  if S cmpeq 0 then
    origin:="embedded Coleman setup";
    try
      S:=data`cohomology_setup;
    catch missing_legacy_setup
      S:=0;
    end try;
  end if;
  if S cmpeq 0 then
    coho_profile_end("v9_resume_static_geometry",timer,profile);
    return 0,"legacy record without static geometry";
  end if;
  assert S`Q eq Q and S`p eq p and S`N eq N and S`g eq data`g;
  assert S`r eq data`r and S`Delta eq data`Delta and S`s eq data`s;
  assert S`W0 eq data`W0 and S`Winf eq data`Winf;
  assert S`G0 eq data`G0 and S`Ginf eq data`Ginf;
  assert S`e0 eq data`e0 and S`einf eq data`einf and S`delta eq data`delta;
  n:=Degree(Q); I:=IdentityMatrix(BaseRing(S`W0),n);
  assert Nrows(S`W0inv) eq n and Ncols(S`W0inv) eq n;
  assert Nrows(S`Winfinv) eq n and Ncols(S`Winfinv) eq n;
  assert S`W0*S`W0inv eq I and S`Winf*S`Winfinv eq I;
  assert S`W eq S`Winf*S`W0inv;
  coho_profile_end("v9_resume_static_geometry",timer,profile);
  return S,origin;
end function;

// This fallback is deliberately lazy. The rational infinity Hodge backend
// evaluates its basis at base_xy directly and does not need a generic place.
function QC_generic_base_place(data,base_xy : profile:=false)
  timer:=coho_profile_start("v9_generic_base_function_field",profile);
  FF:=fun_field(data);
  coho_profile_end("v9_generic_base_function_field",timer,profile);
  timer:=coho_profile_start("v9_generic_base_common_zeros",profile);
  places:=CommonZeros([FF!x-base_xy[1],FF.1-base_xy[2]]);
  assert #places gt 0;
  bpt:=places[1];
  coho_profile_end("v9_generic_base_common_zeros",timer,profile);
  return bpt;
end function;

function QC_checkpoint_enabled(prefix)
  return Type(prefix) eq MonStgElt and #prefix gt 0;
end function;

procedure QC_write_checkpoint(prefix, suffix, obj, pl)
  if QC_checkpoint_enabled(prefix) then
    path := prefix cat "_" cat suffix cat ".bin";
    try
      timer:=coho_profile_start("checkpoint_" cat suffix,pl gt 0);
      if suffix eq "frob_basis_images" then
        fields:=[*"qcmod-v8-basis-images",<obj`Q,obj`p,obj`N,obj`Nmax,obj`basis>*];
        for row in obj`images do Append(~fields,row);end for;
        efr6_atomic_write_fields(path,fields);
      elif #suffix ge 10 and suffix[1..10] eq "hodge_corr" and Type(obj) eq Tup and #obj eq 6 then
        efr6_atomic_write_fields(path,[*"qcmod-v8-hodge-fields"*] cat [*obj[i]:i in [1..6]*]);
      elif Type(obj) eq Tup and #obj eq 2 and V8IsFactoredFrobenius(obj[1]) then
        G:=obj[1];meta:=<G`Q,G`p,G`N,G`Nmax,G`bpt,G`basis,G`F,G`Z,G`c,G`radical>;
        fields:=[*"qcmod-v8-factored-G-fields",meta,obj[2],G`h*];
        for v in G`f do Append(~fields,v);end for;
        efr6_atomic_write_fields(path,fields);
      else
        efr_atomic_write(path,obj);
      end if;
      coho_profile_end("checkpoint_" cat suffix,timer,pl gt 0);
      if pl gt 0 then printf " Wrote checkpoint %o.\n", path; end if;
    catch checkpoint_error
      if assigned F then delete F; end if;
      // Checkpoints are an optional recovery aid.  In particular, ambient
      // Hodge records can contain Magma maps that WriteObject cannot
      // serialize; this must not turn a successful computation into a
      // numerical Hodge failure.
      if pl gt 0 then
        printf " WARNING: unable to serialize optional checkpoint %o: %o\n",
          path, checkpoint_error`Object;
      end if;
    end try;
  end if;
end procedure;

// Validate the scalar layout without treating exact representatives as
// infinitely accurate. The actual precision is stored separately in the file.
function QC_factored_checkpoint_scalar_layout(O,p,Nmax)
  if Type(O) eq FldPad then return Prime(O) eq p and Precision(O) ge Nmax;end if;
  if Characteristic(O) eq 0 then return Type(O) eq FldRat;end if;
  return Characteristic(O) eq p^Nmax;
end function;

function QC_read_checkpoint(prefix, suffix, pl)
  if not QC_checkpoint_enabled(prefix) then
    return false,0;
  end if;
  path:=prefix cat "_" cat suffix cat ".bin";
  try
    F:=Open(path,"r");
    obj:=ReadObject(F);
    if Type(obj) eq Tup and #obj eq 2 and obj[1] cmpeq "QCMod-independent-fields-v1" then
      fields:=[*ReadObject(F):i in [1..obj[2]]*];
      assert #fields ge 2;
      if fields[1] eq "qcmod-v8-basis-images" then
        m:=fields[2];images:=[*fields[i]:i in [3..#fields]*];
        assert #m eq 5 and #images le #m[5];
        assert &and[#row eq Degree(m[1]):row in images];
        obj:=rec<frob_basis_images_checkpoint_format|Q:=m[1],p:=m[2],N:=m[3],Nmax:=m[4],basis:=m[5],images:=images>;
      elif fields[1] eq "qcmod-v8-hodge-fields" then
        assert #fields eq 7;
        obj:=<fields[2],fields[3],fields[4],fields[5],fields[6],fields[7]>;
      elif fields[1] eq "qcmod-v8-factored-G-fields" then
        m:=fields[2];assert #m eq 10 and #fields eq 4+Nrows(m[7]);
        R:=Parent(fields[4]);fs:=[R!fields[i]:i in [5..#fields]];
        G:=rec<V8FactoredFrobeniusRF|version:="qcmod-v8-factored-G",
          Q:=m[1],p:=m[2],N:=m[3],Nmax:=m[4],bpt:=m[5],basis:=m[6],F:=m[7],
          Z:=m[8],c:=m[9],radical:=m[10],h:=fields[4],f:=fs>;
        // Rational representatives retain the SAVED finite accuracy fields[3].
        // The guard accepts only the native producer coefficient layouts.
        assert QC_factored_checkpoint_scalar_layout(BaseRing(BaseRing(BaseRing(R))),G`p,G`Nmax);
        obj:=<G,fields[3]>;
      else error "Unknown independent-field QC checkpoint schema";end if;
    end if;
    delete F;
    // References keep the quotient map in one shared H1 bundle. Legacy plain
    // checkpoints are still readable. A missing/incomplete bundle is a miss.
    if Type(obj) eq Tup and #obj eq 4 and obj[1] cmpeq "qcmod-v2-h1-reference" then
      F:=Open(prefix cat "_h1_bundle.bin","r");bundle:=ReadObject(F);delete F;
      assert bundle[1] eq "qcmod-v2-h1-bundle";
      assert bundle[2]`Q eq obj[2] and bundle[2]`p eq obj[3];
      restored:=obj[4] eq 1 select bundle[2] else bundle[3];
      restored`quo_map:=bundle[4];obj:=restored;
    end if;
    if pl gt 0 then printf " Restored checkpoint %o.\n",path; end if;
    return true,obj;
  catch checkpoint_error
    if assigned F then delete F; end if;
    return false,0;
  end try;
end function;

procedure QC_write_h1_bundle(prefix,setup,ambient,pl)
  if not QC_checkpoint_enabled(prefix) then return;end if;
  assert setup`quo_map eq ambient`quo_map;
  quot:=setup`quo_map;S:=setup;A:=ambient;S`quo_map:=0;A`quo_map:=0;
  QC_write_checkpoint(prefix,"h1_bundle",<"qcmod-v2-h1-bundle",S,A,quot>,pl);
  QC_write_checkpoint(prefix,"h1_setup",<"qcmod-v2-h1-reference",setup`Q,setup`p,1>,pl);
  QC_write_checkpoint(prefix,"h1_ambient_basis",<"qcmod-v2-h1-reference",setup`Q,setup`p,2>,pl);
end procedure;

function QC_timing_enabled(path)
  return Type(path) eq MonStgElt and #path gt 0;
end function;

function QC_cohomology_checkpoints(prefix,phase,method,pl)
  // The cohomology routine validates equation, prime, integral bases, chosen
  // forms and method before restoring a pre-inverse state. Separate phases
  // avoid collisions between H1(X) and a separately recomputed H1(Y).
  if not QC_checkpoint_enabled(prefix) or method notin
      {"deferred","crt_inverse","crt_fast","crt_lifts","crt_tuned"} then
    return [* *];
  end if;
  path:=prefix cat "_" cat phase;
  // Probe files before entering routines with enormous matrices as arguments.
  // Constructing an Open exception deep inside such a call can itself be
  // expensive in Magma. A cache miss in the reader below is just a lookup.
  saved:=AssociativeArray();
  for stage in ["preinverse","inverse","inverse_selected","inverse_core",
                "inverse_topmiddle","inverse_topunits"] do
    found,value:=QC_read_checkpoint(path,stage,pl);
    saved[stage]:=<found,value>;
  end for;
  reader:=function(stage)
    return saved[stage];
  end function;
  writer:=function(stage,value)
    QC_write_checkpoint(path,stage,value,pl);
    return true;
  end function;
  return [*reader,writer*];
end function;

procedure QCInitTimingFile(path)
  if QC_timing_enabled(path) then
    F := Open(path, "w");
    fprintf F, "label\tstage\tcorrespondence\tseconds\tp\tN\tgenus\tnotes\n";
    delete F;
  end if;
end procedure;

procedure QCRecordTiming(path, label, stage, correspondence, seconds, p, N, g, notes)
  // Export cumulative per-routine timings at major completed phases.
  if stage in {"cohomology_static","h1_basis_setup","cup_product_matrix",
      "symplectic_basis","coleman_data","rational_point_search","qp_point_lifts",
      "hecke_operator","height_pairing_basis","hodge_filtration","frobenius",
      "heights_and_local_series","height_coefficients","root_finding","total"} then
    QCNativeSnapshot(stage cat "_" cat IntegerToString(correspondence));
  end if;
  if QC_timing_enabled(path) then
    // Mirror the TSV in the launcher log so an uploaded log remains useful.
    printf "EF_TIMING stage=%o correspondence=%o cpu=%o p=%o N=%o\n",
      stage,correspondence,seconds,p,N;
    F := Open(path, "a");
    fprintf F, "%o\t%o\t%o\t%o\t%o\t%o\t%o\t%o\n",
      label, stage, correspondence, seconds, p, N, g, notes;
    delete F;
  end if;
end procedure;




function QC_frob_basis_images_checkpoint(data,images)
  C:=rec<frob_basis_images_checkpoint_format | >;
  C`Q:=data`Q; C`p:=data`p; C`N:=data`N; C`Nmax:=data`Nmax;
  C`basis:=data`basis; C`images:=images;
  return C;
end function;

function QC_frob_basis_images_from_checkpoint(obj,data,g)
  // New checkpoints carry enough metadata to reject a reused prefix for a
  // different curve, precision, or basis.  Raw image lists written by the
  // first implementation remain readable for backward compatibility.
  try
    if obj`Q eq data`Q and obj`p eq data`p and obj`N eq data`N and
        obj`Nmax eq data`Nmax and obj`basis eq data`basis and
        #obj`images ge 2*g and #obj`images le #data`basis and
        &and[#row eq Degree(data`Q):row in obj`images] then
      return true,obj`images;
    end if;
    return false,[* *];
  catch checkpoint_type_error
    if #obj ge 2*g then return true,obj; end if;
    return false,[* *];
  end try;
end function;


function QC_exact_basis_block_matches(data_basis,saved_basis,first_index)
  // A Coleman-data basis is a typed sequence of RSpace elements, whereas the
  // separately checkpointed basis0/basis1 objects are sequences of coefficient
  // sequences.  Comparing the outer sequences directly raises "Incompatible
  // sequences" in Magma even when every polynomial coefficient is identical.
  // Compare coefficient-by-coefficient after coercion to the exact parent used
  // by the Coleman-data basis.
  if first_index lt 1 or #data_basis lt first_index+#saved_basis-1 then
    return false;
  end if;
  for i:=1 to #saved_basis do
    data_vector:=Eltseq(data_basis[first_index+i-1]);
    saved_vector:=saved_basis[i];
    if #data_vector ne #saved_vector then
      return false;
    end if;
    for j:=1 to #data_vector do
      try
        saved_entry:=Parent(data_vector[j])!saved_vector[j];
      catch coercion_error
        return false;
      end try;
      if data_vector[j] ne saved_entry then
        return false;
      end if;
    end for;
  end for;
  return true;
end function;


function QC_explicit_base_point_supplied(base_point)
  // The public sentinel is the scalar 0.  A coordinate pair such as [0,0]
  // is an explicit point, even though Magma's IsZero([0,0]) returns true.
  return Type(base_point) eq SeqEnum and #base_point eq 2;
end function;


function QC_local_points_equal(P1,P2)
  // Magma records do not support equality, even when they have the same
  // recformat.  Check the intrinsic point coordinates instead.  Keeping this
  // comparison here also lets old serialized transport checkpoints be reused
  // after the QC driver record itself has been reloaded.
  try
    return P1`inf eq P2`inf and P1`x eq P2`x and P1`b eq P2`b;
  catch point_comparison_error
    return false;
  end try;
end function;


function QC_hodge_hybrid_ambient_matches(H,data,base_point_xy,N)
  // Lean hybrid-Hodge checkpoints do not retain the function-field place,
  // but they do retain its exact x and W0-basis evaluations.  Checking those
  // values prevents a costly ambient normalized at one rational base point
  // from being reused at another.
  try
    if H`Q ne data`Q or H`g ne data`g or H`basis ne data`basis or
        H`prec lt N or H`x_bpt ne base_point_xy[1] then
      return false;
    end if;
    d:=Degree(data`Q);
    if #H`b0_bpt ne d then return false; end if;
    for i:=1 to d do
      expected:=RationalField()!0;
      for j:=1 to d do
        expected +:= Evaluate(data`W0[i,j],base_point_xy[1])*
          base_point_xy[2]^(j-1);
      end for;
      if H`b0_bpt[i] ne expected then return false; end if;
    end for;
    return true;
  catch checkpoint_type_error
    return false;
  end try;
end function;


function QC_cyclic_basis_from_vectors(E1_vectors,Tq_small,Ncurrent:
    coefficient_bound:=0,printlevel:=0)
  // A single rational-point logarithm need not be a cyclic vector for Tq.
  // Search the projective lines generated by the available logarithms, plus
  // a deterministic Vandermonde family.  This preserves the original basis
  // convention while avoiding a false failure when a small combination is
  // cyclic.  Candidate determinants are compared at one common precision.
  if #E1_vectors eq 0 then
    return false,0,[],Ncurrent,[],Ncurrent;
  end if;
  g:=Ncols(Tq_small);
  K0:=BaseRing(Parent(E1_vectors[1]));
  p:=Prime(K0);
  common_precision:=Minimum([Ncurrent] cat
    [minprec(v):v in E1_vectors]);
  if common_precision le 0 then
    return false,0,[],common_precision,[],common_precision;
  end if;
  K:=pAdicField(p,common_precision);
  V:=VectorSpace(K,g);
  vectors:=[V![K!c:c in Eltseq(v)]:v in E1_vectors];
  T:=ChangeRing(Tq_small,K);
  n:=#vectors;
  bound:=IsZero(coefficient_bound) select p-1 else coefficient_bound;
  coefficient_values:=[];
  for c:=1 to bound do
    Append(~coefficient_values,c);
    Append(~coefficient_values,-c);
  end for;
  candidates:=[];

  for i:=1 to n do
    coeffs:=[Integers()|0:j in [1..n]];
    coeffs[i]:=1;
    Append(~candidates,coeffs);
  end for;
  for i:=1 to n do
    for j:=i+1 to n do
      for c in coefficient_values do
        coeffs:=[Integers()|0:k in [1..n]];
        coeffs[i]:=1; coeffs[j]:=c;
        if coeffs notin candidates then Append(~candidates,coeffs); end if;
      end for;
    end for;
  end for;
  if n gt 2 then
    for c in [0] cat coefficient_values do
      coeffs:=[Integers()|c^(j-1):j in [1..n]];
      if coeffs notin candidates then Append(~candidates,coeffs); end if;
    end for;
  end if;

  found:=false;
  best_vector:=V!0;
  best_basis:=[];
  best_val:=common_precision;
  best_coeffs:=[Integers()|];
  for coeffs in candidates do
    v:=V!0;
    for j:=1 to n do v +:= (K!coeffs[j])*vectors[j]; end for;
    rows:=[Eltseq(v*(T^i)):i in [0..g-1]];
    basis_i:=Matrix(K,rows);
    det_i:=Determinant(basis_i);
    val_i:=IsZero(det_i) select common_precision
      else Integers()!Valuation(det_i);
    if printlevel gt 1 then
      printf " Cyclic-basis candidate coefficients=%o determinant_valuation=%o precision=%o.\n",
        coeffs,val_i,common_precision;
    end if;
    if val_i lt best_val then
      found:=true;
      best_vector:=v;
      best_basis:=[Eltseq(basis_i[i]):i in [1..g]];
      best_val:=val_i;
      best_coeffs:=coeffs;
      // Tq and the tested vectors are integral in the QC applications, so a
      // unit determinant is optimal and no later candidate can improve it.
      if best_val eq 0 then break; end if;
    end if;
  end for;
  if printlevel gt 0 then
    if found then
      printf " Cyclic-basis search accepted coefficients=%o determinant_valuation=%o precision=%o candidates=%o.\n",
        best_coeffs,best_val,common_precision,#candidates;
    else
      printf " Cyclic-basis search found no determinant known below precision %o after %o candidates.\n",
        common_precision,#candidates;
    end if;
  end if;
  return found,best_vector,best_basis,best_val,best_coeffs,
    common_precision;
end function;


function QC_exact_ambient_cyclic_conditioning(Tq_small,p:
    coefficient_bound:=0,search_precision:=100,printlevel:=0)
  // Tq_small is an exact rational matrix.  Search for a rational cyclic
  // generator, using high-precision Q_p arithmetic only to rank candidates by
  // conditioning.  The winning determinant and inverse are then recomputed
  // exactly over Q.  This distinguishes "determinant invisible at the current
  // working precision" from "non-cyclic" and quantifies the real loss caused
  // by the inverse power-basis matrix.
  QQ:=RationalField();
  T:=ChangeRing(Tq_small,QQ);
  g:=Ncols(T);
  bound:=IsZero(coefficient_bound) select p-1 else coefficient_bound;
  coefficient_values:=[];
  for c:=1 to bound do
    Append(~coefficient_values,c);
    Append(~coefficient_values,-c);
  end for;
  candidates:=[];
  for i:=1 to g do
    coeffs:=[Integers()|0:j in [1..g]]; coeffs[i]:=1;
    Append(~candidates,coeffs);
  end for;
  for i:=1 to g do
    for j:=i+1 to g do
      for c in coefficient_values do
        coeffs:=[Integers()|0:k in [1..g]];
        coeffs[i]:=1; coeffs[j]:=c;
        Append(~candidates,coeffs);
      end for;
    end for;
  end for;
  if g gt 2 then
    for c in [0] cat coefficient_values do
      Append(~candidates,[Integers()|c^(j-1):j in [1..g]]);
    end for;
  end if;

  K:=pAdicField(p,search_precision);
  TK:=ChangeRing(T,K);
  VK:=VectorSpace(K,g);
  orbit_matrices:=[* *];
  for j:=1 to g do
    ej:=Basis(VK)[j];
    Append(~orbit_matrices,
      Matrix(K,[Eltseq(ej*(TK^i)):i in [0..g-1]]));
  end for;

  found:=false;
  best_coeffs:=[Integers()|];
  best_det_val:=search_precision;
  best_inverse_min_val:=-search_precision;
  tested:=0;
  for coeffs in candidates do
    tested +:= 1;
    C:=ZeroMatrix(K,g,g);
    for j:=1 to g do
      if coeffs[j] ne 0 then C +:= (K!coeffs[j])*orbit_matrices[j]; end if;
    end for;
    detC:=Determinant(C);
    if not IsZero(detC) then
      det_val:=Integers()!Valuation(detC);
      inverse_min_val:=Integers()!minval(C^(-1));
      if not found or inverse_min_val gt best_inverse_min_val or
          (inverse_min_val eq best_inverse_min_val and
           det_val lt best_det_val) then
        found:=true;
        best_coeffs:=coeffs;
        best_det_val:=det_val;
        best_inverse_min_val:=inverse_min_val;
        if printlevel gt 0 then
          printf " Exact cyclic diagnostic improved: candidate=%o determinant_valuation=%o inverse_minimum_valuation=%o tested=%o.\n",
            coeffs,det_val,inverse_min_val,tested;
        end if;
      end if;
      if best_inverse_min_val ge 0 then break; end if;
    end if;
    if printlevel gt 0 and tested mod 250 eq 0 then
      printf " Exact cyclic diagnostic progress: tested=%o/%o best_det=%o best_inverse_min=%o.\n",
        tested,#candidates,best_det_val,best_inverse_min_val;
    end if;
  end for;
  if not found then
    return false,0,[],search_precision,-search_precision,[],tested;
  end if;

  VQ:=VectorSpace(QQ,g);
  vQ:=VQ!best_coeffs;
  CQ:=Matrix(QQ,[Eltseq(vQ*(T^i)):i in [0..g-1]]);
  detQ:=Determinant(CQ);
  assert not IsZero(detQ);
  exact_det_val:=Integers()!Valuation(detQ,p);
  exact_inverse_min_val:=Integers()!minvalp(CQ^(-1),p);
  assert exact_det_val eq best_det_val;
  assert exact_inverse_min_val eq best_inverse_min_val;
  return true,vQ,[Eltseq(CQ[i]):i in [1..g]],exact_det_val,
    exact_inverse_min_val,best_coeffs,tested;
end function;


function QC_saturated_equivariant_bilinear_basis(Tq_small,p:
    printlevel:=0)
  // Construct the integral lattice of symmetric bilinear forms B satisfying
  //       T B = B T^t.
  // For a regular Hecke action this space has dimension g.  Working with its
  // p-saturated lattice avoids the discriminant/index loss of a cyclic power
  // basis.  Its flattened reductions remain independent modulo p.
  QQ:=RationalField(); ZZ:=IntegerRing();
  T:=ChangeRing(Tq_small,QQ);
  g:=Nrows(T);
  assert Ncols(T) eq g;
  pair_index:=ZeroMatrix(ZZ,g,g);
  pairs:=[];
  count:=0;
  for i:=1 to g do
    for j:=i to g do
      count +:= 1;
      pair_index[i,j]:=count; pair_index[j,i]:=count;
      Append(~pairs,<i,j>);
    end for;
  end for;
  m:=count;
  equations:=[];
  for i:=1 to g do
    for j:=1 to g do
      row:=[QQ|0:k in [1..m]];
      for k:=1 to g do
        row[pair_index[k,j]] +:= T[i,k];
        row[pair_index[i,k]] -:= T[j,k];
      end for;
      Append(~equations,row);
    end for;
  end for;
  equation_matrix:=Matrix(QQ,equations);
  solution_space:=Nullspace(Transpose(equation_matrix));
  if Dimension(solution_space) ne g then
    error Sprintf(
      "Expected %o symmetric T-equivariant bilinear forms, found %o",
      g,Dimension(solution_space));
  end if;
  // Start with primitive integral representatives of the rational nullspace.
  // Saturate only at p: whenever a nonzero F_p-combination of the current
  // rows vanishes modulo p, divide that integral combination by p and replace
  // a participating row.  This enlarges the lattice by index p.  Iteration
  // stops exactly when its reduction has full row rank, i.e. when the lattice
  // is p-saturated.  It is substantially faster than a global Smith form on
  // the large rational coefficients produced by X_ns^+(23).
  integer_row_sequences:=[];
  for v in Basis(solution_space) do
    entries:=Eltseq(v);
    denominator:=LCM([Denominator(c):c in entries]);
    integer_entries:=[ZZ!(denominator*c):c in entries];
    row_val:=Minimum([Valuation(c,p):c in integer_entries | c ne 0]);
    if row_val gt 0 then
      integer_entries:=[c div p^row_val:c in integer_entries];
    end if;
    Append(~integer_row_sequences,integer_entries);
  end for;
  saturated_rows:=Matrix(ZZ,integer_row_sequences);
  saturation_steps:=0;
  Fp:=FiniteField(p);
  repeat
    reduced_rows:=ChangeRing(saturated_rows,Fp);
    reduced_rank:=Rank(reduced_rows);
    if reduced_rank eq g then break; end if;
    dependencies:=Nullspace(reduced_rows);
    assert Dimension(dependencies) gt 0;
    dependency:=Basis(dependencies)[1];
    coefficients:=[ZZ!(Integers()!dependency[i]):i in [1..g]];
    replacement_index:=Index([c ne 0:c in coefficients],true);
    assert replacement_index gt 0;
    new_row:=[ZZ|0:j in [1..m]];
    for i:=1 to g do
      if coefficients[i] ne 0 then
        for j:=1 to m do
          new_row[j] +:= coefficients[i]*saturated_rows[i,j];
        end for;
      end if;
    end for;
    assert &and[IsDivisibleBy(c,p):c in new_row];
    for j:=1 to m do
      saturated_rows[replacement_index,j]:=new_row[j] div p;
    end for;
    saturation_steps +:= 1;
    if saturation_steps gt 10000 then
      error "p-saturation of the equivariant bilinear lattice exceeded 10000 steps";
    end if;
    if printlevel gt 0 and saturation_steps mod 10 eq 0 then
      printf " Equivariant bilinear p-saturation: steps=%o current_mod_%o_rank=%o/%o.\n",
        saturation_steps,p,reduced_rank,g;
    end if;
  until false;
  assert IsZero(equation_matrix*
    Transpose(ChangeRing(saturated_rows,QQ)));
  assert Rank(ChangeRing(saturated_rows,FiniteField(p))) eq g;

  bilinear_basis:=[* *];
  for r:=1 to g do
    B:=ZeroMatrix(ZZ,g,g);
    for index:=1 to m do
      i:=pairs[index,1]; j:=pairs[index,2];
      B[i,j]:=saturated_rows[r,index];
      B[j,i]:=saturated_rows[r,index];
    end for;
    assert ChangeRing(T,QQ)*ChangeRing(B,QQ) eq
      ChangeRing(B,QQ)*Transpose(ChangeRing(T,QQ));
    Append(~bilinear_basis,B);
  end for;
  if printlevel gt 0 then
    max_bits:=Maximum([0] cat
      [#IntegerToString(Abs(c)):c in Eltseq(saturated_rows) | c ne 0]);
    printf " Saturated equivariant bilinear basis: dimension=%o coordinates=%o mod_%o_rank=%o saturation_steps=%o max_decimal_digits=%o.\n",
      g,m,p,Rank(ChangeRing(saturated_rows,FiniteField(p))),
      saturation_steps,max_bits;
  end if;
  return bilinear_basis,saturated_rows;
end function;


function QC_E1_tensor_E2_equivariant(Phi,betafil,bilinear_basis,data)
  S:=BaseRing(Phi); g:=data`g;
  E1:=Vector(S,[Phi[i,1]:i in [2..g+1]]);
  E2:=Vector(S,[Phi[2*g+2,g+1+j]-betafil[j]:j in [1..g]]);
  return Vector(S,#bilinear_basis,
    [DotProduct(E1*ChangeRing(B,S),E2):B in bilinear_basis]);
end function;


function QC_admissible_Z_basis(g)
  // Z-basis (hence Z_p-basis, with p-integral entries) of the saturated lattice
  // of integer matrices satisfying (b)-(d) of [BDM+19, 4.4] for the standard
  // symplectic cup product: antisymmetric, zero non-holomorphic block, and
  // sum_i Z[i,g+i] = 0.
  B := [];
  for i in [1..2*g] do
    for j in [i+1..2*g] do
      if (i gt g and j gt g) or j eq g+i then continue; end if;
      E := ZeroMatrix(Rationals(),2*g,2*g); E[i,j] := 1; E[j,i] := -1; Append(~B,E);
    end for;
  end for;
  for i in [2..g] do
    E := ZeroMatrix(Rationals(),2*g,2*g);
    E[1,g+1] := 1; E[g+1,1] := -1; E[i,g+i] := -1; E[g+i,i] := 1; Append(~B,E);
  end for;
  return B;
end function;

function QCModAffine(Q, p : N := 15, prec := 2*N, basis0 := [], basis1 := [], basis2 := [], 
    number_of_correspondences := 0, printlevel := 0, debug := false, base_point := 0, 
    frobenius_backend := "auto", hecke_prime := 0, hecke_holomorphic_operators := [], hecke_holomorphic_provider := 0,
    unit_root_splitting := false, eqsplit := 0,
  height_coeffs := [], rho := 0, use_log_basis := false, polys:=[],
    number_of_height_correspondences := 0,
    height_pairing_basis_method := "auto",
    height_pairing_operators := [* *], height_pairing_min_precision := 3,
    height_pairing_min_heldout := 0, height_pairing_holdout_rows := [],
    height_pairing_holdout_points := [], height_pairing_training_points := [],
    height_pairing_training_only := false, root_recovery_points := [],
    away_height_function := 0, height_pairing_max_points := 2,
    height_preparation_only := false, joint_target_vectors := [* *],
    requested_fit_precision := 1, certified_hecke_minpoly := 0,
    target_values_list := [* *], rational_points := [],
    qp_skip_disk_indices := [], qp_skip_affine_residues := [],
    qp_allow_expensive_minpoly_lift := true,
    qp_max_lift_attempts := 4,
    hodge_method := "hybrid", hodge_split := false, hodge_fallback_split := true,
    hodge_validate := false, hodge_guard_digits := 5,
    hodge_reuse_ambient := true,
    precomputed_hodge_ambient := 0, precomputed_hodge_hybrid_ambient := 0,
    precomputed_hodge_correspondences := [* *],
    cup_product_split := 0, share_cup_hodge_local_expansions := true,
    precomputed_cpm := 0, precomputed_cohomology_static := 0,
    precomputed_cohomology_setup := 0, precomputed_h1_ambient_basis := 0,
    precomputed_data := 0, precomputed_frob_basis_images := 0,
    precomputed_frob_ambient := 0,
    precomputed_frobenius_structures := [* *],
    automatic_bases := true, balance_bases := true, reduce_basis_heights := true,
    cohomology_linear_algebra_method := "deferred",
    cohomology_prepared_residues := true, cohomology_profile := false,
    validate_cohomology_linear_algebra := false,
    cohomology_finite_validation_method := "local",
    cohomology_lattice_saturation := "p_local",
    cohomology_shortening_digits := 192,
    upgrade_legacy_h1_setup := true,
    reuse_h1y_setup := true, validate_h1y_setup_reuse := true,
    coleman_reduction_method := "prepared",
    frobenius_zf_method := "packed",
    frobenius_reduction_method := "prepared",
    frob_transport_method := "cached", frob_validate := false,
    transport_contraction_method := "batched",
    height_algebra_method := "auto", height_algebra_validate := false,
    frobenius_algebra_method := "auto", frobenius_fused_method := "auto",
    frobenius_factored := true, frobenius_reuse_boundary := true,
    frob_reuse_ambient := true,
    hodge_max_prec := 30, checkpoint_prefix := "", resume_checkpoint_prefix := "",
    timing_file := "", timing_label := "",
    qc_series_sample_file := "", qc_series_sample_correspondence := 0,
    qc_series_sample_disk := 0, qc_series_sample_precision := 8,
    qc_zeroes_output_file := "", qc_zeroes_text_file := "");
//nice_correspondences := [], away_contributions := [0], 

// INPUT
//  * Q is a bivariate polynomial with integer coefficients, defining a smooth affine plane curve
//    such that its smooth projective model X and J = Jac(X) satisfy
//    * rk(J/Q) = g(X) 
//    * J has RM over Q
//    These conditions are not checked!
//  * p is a prime of good reduction, satisfying some additional Tuitman conditions (these
//    are checked).
//
//  OPIONAL PARAMETERS
//  * N is the p-adic precision used in the computations
//  * prec is the t-adic precision used for power series computations
//  * basis0 is a basis of the holomorphic differentials
//  * basis1 is a set of g independent meromorphic differentials s.t. basis0 and basis1
//     generate H^1_dR(X).
//  * Together with basis0, basis1, the sequence basis2 forms a basis of H^1_dR(U), where 
//    U is the affine patch we work on (bad disks removed).
//  * number_of_correspondences is the number of quadratic Chabauty functions used for
//    finding the rational points. The default is Min(2,rho-1); increase this
//    if the returned affine result still contains unresolved candidates. 
//  * printlevel determines how much information is printed during the computation. 
//  * debug is a boolean determining whether some additional checks should be performed.
//  * if debug is true, some additional checks and included and additional information is
//    printed 
//  * base_point is a pair [x,y] specifying a rational point on X to be used as a base
//    point for Abel Jacobi. If base_point = 0, the first good affine rational point found
//    is used.
//  * hecke_prime is a prime number q such that the Hecke operator Tq is used to construct
//    nice correspondences and (if use_log_basis is false) a basis of the bilinear pairings.
//    If hecke_prime is 0, we use q=p. The automatic height fit does not require
//    powers of Tq to generate the full Hecke algebra. Constructing enough nice
//    correspondences is a separate requirement.
//  * if use_log_basis is false, we determine a basis of bilinear pairings as the dual
//    basis of the E1\otimes E2-basis for sufficiently many rational points on X. Otherwise we
//    use a basis given by products of logs (i.e. single integrals of holomorphic forms). 
//    The latter is necessary if there are not enough rational points on X.
//  * height_coeffs specifies the coefficient of the height pairing in terms of a basis of
//    bilinear pairings as in use_log_basis.
//  * height_pairing_basis_method selects "auto", "cyclic", or "equivariant"
//    when use_log_basis is false. "auto" and "equivariant" construct the full
//    finite-precision space of symmetric B satisfying T B = B T^t. Its inferred
//    dimension, not the genus, determines how many height equations are needed.
//    "cyclic" explicitly requests the old power-basis path.
//  * height_pairing_operators optionally adds Hecke matrices in THE SAME de Rham
//    holomorphic basis as Tq_small, certified at least to Ncorr. Modular-symbol
//    matrices in an unidentified basis must not be supplied here.
//  * height_pairing_min_precision is the required basis/check precision (default 3).
//    height_pairing_min_heldout requests a minimum count of unused equations.
//    height_pairing_holdout_rows reserves 1-based observation indices before
//    rank selection; the default is no prescribed holdout. Every unused equation
//    is checked, even after full rank is reached.
//  * height_pairing_holdout_points reserves every height observation at each
//    listed affine rational point, and requires these points to be observed.
//  * height_pairing_training_points is an optional strict whitelist of non-base
//    training points. All observations elsewhere are held out, across every Z.
//  * away_height_function(l,P) supplies the SUM of local heights away from p
//    for correspondence l and rational point P, normalized to zero at the base.
//    The height-fit right hand side is h_p(P)+away_height_function(l,P).
//    Its own p-adic precision is propagated. target_values_list must separately
//    contain a justified superset of these values for the root search.
//    Only the certified generic fitting path accepts these options.
//  * qp_skip_affine_residues identifies omitted finite bad disks by (x,y)
//    modulo p. Every requested residue is checked; disc-good disks cannot be
//    skipped through this option. Omitted disks still need another patch.
//  * target_values_list optionally gives one sequence of allowed away-height
//    target values per correspondence.  The root stage solves F_k = target
//    for every supplied target.  The default empty list preserves the usual
//    behavior F_k = 0 for every correspondence.
//  * qp_skip_disk_indices passes a documented list of F_p disk indices to
//    Qp_points.  This is useful when a complementary affine patch is intended
//    to cover disks that are deliberately excluded from the current patch.
//  * qp_allow_expensive_minpoly_lift controls the legacy unbounded exact
//    minpoly fallback when x is not a local coordinate.  A bounded
//    two-variable Newton lift is always attempted first.
//  * qp_max_lift_attempts bounds the precision-retry loop around Qp_points.
//    Persistent errors are reported instead of being silently retried forever.
//  * eqsplit is a 2g x g matrix representing an equivariant splitting of the Hodge
//    filtration wrt the given basis.
//  * unit_root_splitting is true if we need to use the unit root splitting, else false.
//  * hodge_method selects "hybrid" (default), "placewise", or "split".
//    The hybrid method uses optimized residue fields, one explicit completion
//    per infinite place, and a Z-independent ambient cache.
//  * hodge_split is the backward-compatible boolean override for
//    hodge_method := "split".
//  * hodge_fallback_split allows a fallback to the original splitting-field Hodge
//    computation if the selected local computation fails after several precision attempts.
//  * hodge_validate enables the exact hybrid residue, principal-part, and
//    base-point checks.  They are also enabled automatically in debug mode and
//    after a failed attempt forces a precision increase.
//  * hodge_guard_digits is the extra local-series precision used by the hybrid
//    completion maps.
//  * hodge_reuse_ambient controls whether correspondence-independent Hodge
//    ambient data are reused.  The default true is the production path; false
//    is intended for controlled legacy-path timing comparisons.
//  * precomputed_hodge_ambient can be set to the output of hodge_ambient_data(data,bpt)
//    to resume or share the legacy placewise expansions.
//  * precomputed_hodge_hybrid_ambient can be set to the output of
//    hodge_hybrid_ambient_data(data,bpt) to resume or share hybrid expansions.
//  * cup_product_split controls the cup-product strategy: 0 means auto, true forces
//    the split-place method, and false forces the cached placewise method.
//    share_cup_hodge_local_expansions asks the hybrid cup-product calculation
//    to work at Hodge precision and passes its local geometry, differentials,
//    and primitives through the exact symplectic basis change to Hodge.
//  * precomputed_cpm, precomputed_cohomology_static, precomputed_cohomology_setup,
//    precomputed_data, precomputed_frob_basis_images, and
//    precomputed_frob_ambient allow checkpointing and reuse of the expensive
//    stages across runs.
//    With precomputed_data, matching static geometry is recovered automatically
//    from its embedded setup. Inconsistent metadata or inverse certificates
//    are errors; old records without a setup retain the generic fallback.
//  * precomputed_h1_ambient_basis accepts the full rational ambient-basis
//    cache written by this version.  It reconstructs an H^1(X) setup using
//    row normalization and inverse-column scaling, without repeating the
//    rational subspace construction or full inverse.
//  * The engine defaults to "deferred": exact constraints in raw-generator
//    coordinates, certified modular solves, delayed ambient lifts.
//    The inherited "incremental" method uses cached
//    residue kernels plus echelon-pivot complements. The "joined" and "legacy"
//    methods are also retained for timing controls.
//    Experimental "ambient" avoids nested subspace membership solves;
//    "restricted" also applies remaining constraints inside the finite kernel.
//    "coordinates" additionally selects complement rows using pivot coordinates
//    without reconstructing their known echelon subspaces.
//    "infinity_first" computes finite residues only inside E0 intersect Einf,
//    with the same pivot-coordinate complements.
//    "crt" constructs the finite kernel factorwise by exact CRT and restricts
//    it to the infinity-regular space before canonical ambient row reduction.
//    "crt_canonical" replaces just the finite kernel by its canonical CRT basis.
//    "crt_constraints" also shares infinity constraints in finite-kernel coordinates.
//    "crt_inverse" uses the structured full inverse with the EF-03 constraints.
//    "crt_fast" combines shared constraints and the structured full inverse.
//    "crt_lifts" additionally selects canonical rows before lifting to the ambient space.
//    "crt_tuned" also reuses Jordan bases for CRT lifts and uses the native log kernel.
//    These retain the full exact quotient map and are opt-in.
//    validate_cohomology_linear_algebra enables expensive direct complement
//    checks.
//  * upgrade_legacy_h1_setup reconstructs a full rational ambient-basis
//    cache when an old H^1 checkpoint has no H^1(Y)/H^1(X) rows.  This costs
//    one exact inverse, then enables promotion and future ambient reuse.
//  * reuse_h1y_setup promotes the first H^1(X) setup to H^1(Y) after
//    symplectic normalization instead of repeating basis_coho.  The first
//    setup caches the H^1(Y)/H^1(X) logarithmic rows required for this exact
//    block change of basis.  validate_h1y_setup_reuse checks the transformed
//    quotient-map block.  If promotion is unavailable or fails, QCModAffine
//    reports the reason and falls back to the original full recomputation.
//  * coleman_reduction_method is "prepared" (default) or "legacy".  The
//    prepared path replaces the hot finite-pole polynomial products by an
//    exact coefficient-level quotient operator built once per run.
//  * frobenius_zf_method is "packed" (default), "batched" or "legacy".  The batched
//    path accumulates all products before one exact reduction modulo Q.
//    frobenius_reduction_method selects the prepared or legacy reducer for
//    each correspondence Frobenius structure.
//  * frob_transport_method selects "legacy" or "cached" disk-local transport
//    evaluation. The cached method reuses correspondence-independent local
//    series. frob_validate compares cached and legacy outputs exactly.
//  * transport_contraction_method is "batched" (default) or "legacy".
//    The batched path forms each inner matrix-vector sum before multiplying
//    local series, reducing 4g^2 expensive products to 4g.
//  * frob_reuse_ambient controls reuse of the correspondence-independent
//    Frobenius-structure ambient.  The default true is the production path.
//  * checkpoint_prefix writes reusable checkpoints for expensive intermediate
//    stages.  Hodge and transport use lean ambient formats; Frobenius stores
//    the raw basis-image seed and rebuilds its native modular-ring ambient.
//  * timing_file appends tab-separated timing rows for major stages of the
//    algorithm. Call QCInitTimingFile(timing_file) before the first run if you
//    want a fresh file with a header.
//  * timing_label identifies this affine run in the timing file.
//  * qc_series_sample_* optionally writes one truncated QC power-series
//    expansion.  A disk value of 0 selects the first nonzero good disk.
//  * qc_zeroes_output_file optionally serializes all roots found by the QC
//    root stage.  The certificate is indexed by correspondence, allowed
//    target, and processed residue disk, and includes both the local parameter
//    and the resulting affine p-adic point.  qc_zeroes_text_file writes the
//    same information in a readable, line-oriented form.  Each processed
//    disk is also labelled by the internal [x,b_2] residue used by Qp_points.
//
//  OUTPUT:
//  ** good_affine_rat_pts_xy, bool, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints **
//  where
//  * good_affine_rat_pts_xy is a list of rational points (x,y) such that Q(x,y)=0 living
//    in good residue disks (terminology as in Balakrishnan-Tuitman, Explicit Coleman integration for curves 
//  * bool is true iff the computation proves that good_affine_rat_pts_xy is the complete
//    list of affine rational points in good residue disks
//  * bad_affine_rat_pts_xy is a list of bad rational points (x,y) such that Q(x,y)=0. 
//  * data is the Coleman data at p used in the algorithm.
//  * fake_rat_pts is a list of solutions to the quadratic Chabauty equations which appear
//    to be non-rational. This should be empty iff bool is true.
//  * bad_Qppoints is a list of Qppoints representing bad residue disks.
//  
//  EXAMPLE
//  f67  := x^6 + 2*x^5 +   x^4 - 2*x^3 + 2*x^2 - 4*x + 1; 
//  good_pts, bool, bad_pts, data, fake_rat_pts, bad_disks := QCModAffine(y^2-f67, 7);
//


  assert IsPrime(p);

  hodge_method_eff := hodge_split select "split" else hodge_method;
  if not hodge_method_eff in {"hybrid","placewise","split"} then
    error "hodge_method must be one of \"hybrid\", \"placewise\", or \"split\".";
  end if;
  if not frob_transport_method in {"legacy","cached"} then
    error "frob_transport_method must be \"legacy\" or \"cached\".";
  end if;
  if not height_pairing_basis_method in {"auto","cyclic","equivariant"} then
    error "height_pairing_basis_method must be auto, cyclic, or equivariant.";
  end if;
  assert height_pairing_min_precision ge 1 and height_pairing_min_heldout ge 0;
  assert height_pairing_max_points ge 1;
  assert requested_fit_precision ge 1;
  if height_preparation_only and height_pairing_basis_method notin {"auto","equivariant"} then
    error "Height preparation requires precision-certified equivariant fitting";
  end if;
  if #height_pairing_training_points gt height_pairing_max_points then
    error "Training whitelist exceeds the declared non-base point budget";
  end if;
  assert &and[i ge 1:i in height_pairing_holdout_rows];
  if use_log_basis and #height_coeffs eq 0 then
    error "use_log_basis requires supplied height coefficients; use auto to fit the pairing from points";
  end if;
  if #height_coeffs gt 0 and not use_log_basis and height_pairing_basis_method ne "cyclic" then
    error "External non-log height coefficients need an explicit basis contract; select cyclic for legacy coefficients, or let auto fit the pairing";
  end if;
  if #height_pairing_operators gt 0 and (height_pairing_basis_method eq "cyclic" or use_log_basis) then
    error "Extra height operators require the auto/equivariant fitting method";
  end if;
  if (#height_pairing_holdout_rows gt 0 or #height_pairing_holdout_points gt 0 or #height_pairing_training_points gt 0 or not (away_height_function cmpeq 0) or height_pairing_min_heldout gt 0) and
      (height_pairing_basis_method eq "cyclic" or use_log_basis) then
    error "Held-out checks require the auto/equivariant fitting method";
  end if;

  timing_label_eff := timing_label;
  if #timing_label_eff eq 0 then
    timing_label_eff := Sprintf("QCModAffine_p%o_N%o", p, N);
  end if;
  qc_total_time := Cputime();
  v7total:=V7PhaseBegin("proof_assembly","QCModAffine");
  v7phase:=V7PhaseBegin("precision_accounting","initial_precision");

  // ==========================================================
  // ===                  INITIALIZATION                    ===
  // ==========================================================

  // Increase precision if it's too small compared to p-adic precision
  while  prec - 2*Log(p, prec) le N+5 do  // Needed for root finding.
                                          // 5 is a rough estimate, we
                                          // check this again carefully below.
    prec +:= 1; 
  end while;
    
  QQ := Rationals();
  Qp := pAdicField(p,N);
  tstage := Cputime();
  V7PhaseSwitch(~v7phase,"curve_geometry","static_and_cohomology");
  r,Delta,s := auxpolys(Q);

  pl := printlevel;
  if debug then pl := 3; end if;
  QCRecordTiming(timing_file, timing_label_eff, "auxpolys", 0, Cputime()-tstage, p, N, 0, "");

  // ==========================================================
  // ===          COHOMOLOGY SETUP / SYMPLECTIC BASIS          ===
  // ==========================================================

  if pl gt 1 then print " Computing shared cohomology setup"; end if;

  cohomology_static_cache := precomputed_cohomology_static;
  cohomology_setup_cache := precomputed_cohomology_setup;
  h1_ambient_basis_cache := precomputed_h1_ambient_basis;
  h1_setup_for_promotion := 0;

  if not (precomputed_data cmpeq 0) then
    data := precomputed_data;
    trecover:=Cputime();
    cohomology_static_cache,static_origin:=QC_resume_static_geometry(
      data,Q,p,N,cohomology_static_cache:profile:=cohomology_profile);
    QCRecordTiming(timing_file,timing_label_eff,"resume_static_geometry",0,
      Cputime()-trecover,p,N,data`g,static_origin);
    if pl gt 0 then printf "EFR9_RESUME_GEOMETRY source=%o available=%o\n",
      static_origin,not (cohomology_static_cache cmpeq 0);end if;
    g := data`g;
    r := data`r;
    W0 := data`W0;
    h1basis := [data`basis[i] : i in [1..2*g]];
    if pl gt 1 then print " Using precomputed Coleman data."; end if;
  else
    if cohomology_static_cache cmpeq 0 then
      if not (cohomology_setup_cache cmpeq 0) then
        // A cohomology setup contains all static fields as well.
        cohomology_static_cache := cohomology_setup_cache;
      else
        tstage := Cputime();
        cohomology_static_cache := cohomology_static_data(Q,p,N : printlevel := pl,
          automatic_bases:=automatic_bases,balance_bases:=balance_bases,
          reduce_basis_heights:=reduce_basis_heights,
          preparation_checkpoint_prefix:=QC_checkpoint_enabled(checkpoint_prefix) select checkpoint_prefix cat "_model" else "");
        QC_write_checkpoint(checkpoint_prefix, "cohomology_static", cohomology_static_cache, pl);
        QCRecordTiming(timing_file, timing_label_eff, "cohomology_static", 0, Cputime()-tstage, p, N, cohomology_static_cache`g, "");
      end if;
    end if;
    g := cohomology_static_cache`g;
    r := cohomology_static_cache`r;
    W0 := cohomology_static_cache`W0;

    if not (cohomology_setup_cache cmpeq 0) and
        not cohomology_setup_cache`useU and not cohomology_setup_cache`useY then
      h1_setup_for_promotion := cohomology_setup_cache;
      expected_h1y_extra:=cohomology_h1y_extra_dimension(
        h1_setup_for_promotion);
      if reuse_h1y_setup and upgrade_legacy_h1_setup and
          #h1_setup_for_promotion`basis2 ne expected_h1y_extra then
        tlegacy_upgrade:=Cputime();
        if h1_ambient_basis_cache cmpeq 0 then
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_upgrade_legacy_h1_setup(h1_setup_for_promotion :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          legacy_upgrade_note:="inverted legacy quotient map";
        else
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_cache(
              cohomology_static_cache,h1_ambient_basis_cache :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          legacy_upgrade_note:="used supplied ambient cache";
        end if;
        QC_write_checkpoint(checkpoint_prefix,"h1_setup_upgraded",
          h1_setup_for_promotion,pl);
        QC_write_checkpoint(checkpoint_prefix,"h1_ambient_basis",
          h1_ambient_basis_cache,pl);
        QCRecordTiming(timing_file,timing_label_eff,
          "h1_legacy_ambient_upgrade",0,Cputime()-tlegacy_upgrade,p,N,g,
          Sprintf("ambient=%o,extra=%o,%o",
            Nrows(h1_ambient_basis_cache`basis_matrix),expected_h1y_extra,
            legacy_upgrade_note));
      end if;
    end if;

    if #basis0*#basis1 gt 0 then
      h1basis := basis0 cat basis1;
    else
      // Only compute the H^1 basis if it was not supplied.  This avoids the old
      // h1_basis call followed by immediately replacing its result.
      if h1_setup_for_promotion cmpeq 0 then
        tstage := Cputime();
        if h1_ambient_basis_cache cmpeq 0 then
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_static(
              cohomology_static_cache : useU:=false,useY:=false,
              basis0:=[],basis1:=[],basis2:=[],printlevel:=pl,
              linear_algebra_method:=cohomology_linear_algebra_method,
              validate_linear_algebra:=validate_cohomology_linear_algebra,
              prepared_residues:=cohomology_prepared_residues,
              finite_validation_method:=cohomology_finite_validation_method,
              lattice_saturation:=cohomology_lattice_saturation,
              differential_shortening_digits:=cohomology_shortening_digits,
              profile:=cohomology_profile,
              checkpoint:=QC_cohomology_checkpoints(checkpoint_prefix,"h1_internal",
                cohomology_linear_algebra_method,pl));
          h1_stage_name:="h1_basis_setup";
          h1_stage_notes:=Sprintf("linear_algebra=%o",
            cohomology_linear_algebra_method);
        else
          h1_ambient_source_p:=h1_ambient_basis_cache`source_p;
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_cache(
              cohomology_static_cache,h1_ambient_basis_cache :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          h1_stage_name:="h1_basis_ambient_reuse";
          h1_stage_notes:=Sprintf("source_p=%o,ambient=%o",
            h1_ambient_source_p,
            Nrows(h1_ambient_basis_cache`basis_matrix));
        end if;
        QC_write_h1_bundle(checkpoint_prefix,h1_setup_for_promotion,
          h1_ambient_basis_cache,pl);
        QCRecordTiming(timing_file,timing_label_eff,h1_stage_name,0,
          Cputime()-tstage,p,N,g,h1_stage_notes);
      elif pl gt 1 then
        print " Using precomputed H^1(X) setup.";
      end if;
      h1_setup := h1_setup_for_promotion;
      h1basis := h1_setup`basis;
    end if;
  end if;
  QC_write_checkpoint(checkpoint_prefix, "h1basis", h1basis, pl);
  QC_write_checkpoint(checkpoint_prefix, "g", g, pl);
  QC_write_checkpoint(checkpoint_prefix, "r", r, pl);
  QC_write_checkpoint(checkpoint_prefix, "W0", W0, pl);

  if pl gt 2 then printf " genus = %o.\n", g; end if;
  if IsZero(rho) then
    rho := g;       //If not given, we assume that the Picard number is equal to the genus.
  end if;

  if number_of_correspondences eq 0 then
    number_of_correspondences := Min(2,rho-1);
  end if;

  // h1basis is a basis of H^1 such that the first g elements span the regular
  // differentials. Construct a symplectic basis by changing the last g elements of h1basis.
  standard_sympl_mat := ZeroMatrix(Rationals(),2*g,2*g);
  for i in [1..g] do
    standard_sympl_mat[i,g+i] := 1; standard_sympl_mat[g+i,i] := -1;
  end for;

  V7PhaseSwitch(~v7phase,"hodge_structures","cup_and_symplectic");
  if pl gt 2 then print " Computing the cup product matrix"; end if;
  cpm_prec := 2*g;
  cpm_method := "precomputed";
  cpm_notes := "";
  cpm_hybrid_diag := 0;
  cpm_shared_local_cache := 0;
  infinity_context := 0;
  if cup_product_split cmpeq 0 and not (cohomology_static_cache cmpeq 0) then
    try
      infinity_context:=efr_infinity_context(cohomology_static_cache:profile:=cohomology_profile);
    catch infinity_error;
      if pl gt 0 then printf " Rational infinity path unavailable; retaining generic method: %o\n",infinity_error`Object;end if;
    end try;
  end if;
  if pl gt 0 then printf "EFR9_HODGE_GEOMETRY rational_infinity=%o method=%o\n",
    not (infinity_context cmpeq 0),hodge_method_eff;end if;
  tstage := Cputime();
  if not (precomputed_cpm cmpeq 0) then
    cpm := precomputed_cpm;
    if pl gt 1 then print " Using precomputed cup product matrix."; end if;
  else
    repeat
      try
        if not (infinity_context cmpeq 0) then
          cpm,infinity_context:=efr_rational_trace_cup(infinity_context,h1basis:profile:=cohomology_profile);
          cpm_method:="rational-trace";
          cpm_notes:=Sprintf("infinity_degrees=%o",infinity_context`degrees);
        elif cup_product_split cmpeq 0 then
          cpm_shared_local_cache:=0;
          cpm,cpm_xexp,cpm_method,cpm_notes,cpm_hybrid_diag :=
            cup_product_matrix_auto_diagnostic(
            h1basis, Q, g, r, W0 : prec := cpm_prec,
            shared_prec := share_cup_hodge_local_expansions select N else 0,
            printlevel := pl);
          if share_cup_hodge_local_expansions and cpm_method eq "hybrid" then
            cpm_shared_local_cache:=cpm_hybrid_diag`local_expansion_cache;
          end if;
        elif cup_product_split cmpeq true then
          if pl gt 0 then print "trying cup product with split = true"; end if;
          cpm := cup_product_matrix(h1basis, Q, g, r, W0 : prec := cpm_prec, split := true, printlevel := pl);
          cpm_method := "split";
        else
          if pl gt 0 then print "trying cup product with cached split = false"; end if;
          cpm := cup_product_matrix(h1basis, Q, g, r, W0 : prec := cpm_prec, split := false, printlevel := pl);
          cpm_method := "placewise";
        end if;
      catch e;
        if not (infinity_context cmpeq 0) then error e`Object;end if;
        cpm_prec +:= g;
        if pl gt 3 then print "try again"; end if;
      end try;
    until assigned cpm;
    QC_write_checkpoint(checkpoint_prefix, "cpm", cpm, pl);
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "cup_product_matrix", 0,
    Cputime()-tstage, p, N, g,
    Sprintf("method=%o,final_prec=%o,%o",cpm_method,cpm_prec,cpm_notes));

  if pl gt 2 then print " Cup product matrix", cpm; end if;
  sympl_basis_change:=IdentityMatrix(Rationals(),2*g);
  prepared_cup_basis:=h1basis;
  cup_is_standard := cpm eq standard_sympl_mat;
  if cpm ne standard_sympl_mat then
    tstage := Cputime();
    if not (precomputed_data cmpeq 0) then
      error "precomputed_data uses a non-standard cup-product basis; please supply matching precomputed_cpm/eqsplit or recompute data after symplectic normalization";
    end if;
    coefficients := symplectic_complement(cpm);
    // Retain the exact change for H1(Y) promotion instead of recovering it
    // by rational row reduction of the wide ambient differential matrix.
    for i in [1..g],j in [1..2*g] do
      sympl_basis_change[g+i,j]:=coefficients[i,j];
    end for;
    new_complementary_basis := [&+[coefficients[i,j]*h1basis[j] : j in [1..2*g]] : i in [1..g]];
    sympl_basis := [h1basis[i] : i in [1..g]] cat new_complementary_basis;
    cup_is_standard := true;  // symplectic_complement asserts T*cpm*T^T = standard
    prepared_cup_basis:=sympl_basis;
    if not (cpm_shared_local_cache cmpeq 0) then
      cpm_basis_change:=ZeroMatrix(RationalField(),2*g,2*g);
      for i:=1 to g do cpm_basis_change[i,i]:=1; end for;
      for i:=1 to g do
        for j:=1 to 2*g do
          cpm_basis_change[g+i,j]:=coefficients[i,j];
        end for;
      end for;
      cpm_shared_local_cache:=cup_product_hybrid_local_cache_change_basis(
        cpm_shared_local_cache,sympl_basis,cpm_basis_change);
    end if;
    // hecke_corr already requires every basis coefficient to be integral.
    // Check that same precondition here, before costly Coleman work; the old
    // guard inspected only the first finite-basis component of each form.
    sympl_min_valuation:=Minimum([0] cat &cat[[Valuation(c,p):
      c in &cat[Coefficients(a):a in Eltseq(w)]|c ne 0]:w in sympl_basis]);
    if sympl_min_valuation lt 0 then
      error Sprintf("The computed symplectic basis is not integral (minimum coefficient valuation %o). Please try a different prime or a different basis.",sympl_min_valuation);
    end if;
    if pl gt 2 then print " Symplectic basis of H^1", sympl_basis; end if;
    basis0 := [[sympl_basis[i,j] : j in [1..Degree(Q)]] : i in [1..g]]; // basis of regular differentials
    basis1 := [[sympl_basis[i,j] : j in [1..Degree(Q)]] : i in [g+1..2*g]];  // basis of complementary subspace
    QC_write_checkpoint(checkpoint_prefix, "basis0", basis0, pl);
    QC_write_checkpoint(checkpoint_prefix, "basis1", basis1, pl);
    QCRecordTiming(timing_file, timing_label_eff, "symplectic_basis", 0, Cputime()-tstage, p, N, g, "");
  end if;

  V7PhaseSwitch(~v7phase,"curve_geometry","cohomology_promotion");
  frob_basis_images_cache := [* *];
  if precomputed_data cmpeq 0 then
    t1:=Cputime();
    if not (cohomology_setup_cache cmpeq 0) and cohomology_setup_cache`useY then
      data_setup := cohomology_setup_cache;
    else
      data_setup := 0;
      if reuse_h1y_setup and not (h1_setup_for_promotion cmpeq 0) then
        tpromote:=Cputime();
        try
          data_setup:=cohomology_setup_Y_from_h1_setup(
            h1_setup_for_promotion : basis0:=basis0,basis1:=basis1,
            basis2:=basis2,printlevel:=pl,
            validate:=validate_h1y_setup_reuse,
            h1_basis_change:=sympl_basis_change,profile:=cohomology_profile);
          QCRecordTiming(timing_file,timing_label_eff,
            "h1y_basis_promotion",0,Cputime()-tpromote,p,N,g,
            "reused H1(X) ambient basis and quotient map");
        catch promotion_error
          if pl gt 0 then
            printf " WARNING: H1(X)-to-H1(Y) promotion failed; recomputing basis_coho: %o\n",
              promotion_error`Object;
          end if;
          data_setup:=0;
        end try;
      end if;
      if data_setup cmpeq 0 then
        trecompute:=Cputime();
        data_setup := cohomology_setup_from_static(cohomology_static_cache :
          useU:=false,useY:=true,basis0:=basis0,basis1:=basis1,
          basis2:=basis2,printlevel:=pl,
          linear_algebra_method:=cohomology_linear_algebra_method,
          validate_linear_algebra:=validate_cohomology_linear_algebra,
          prepared_residues:=cohomology_prepared_residues,
          finite_validation_method:=cohomology_finite_validation_method,
          lattice_saturation:=cohomology_lattice_saturation,
          differential_shortening_digits:=cohomology_shortening_digits,
          profile:=cohomology_profile,
          checkpoint:=QC_cohomology_checkpoints(checkpoint_prefix,"h1y_internal",
            cohomology_linear_algebra_method,pl));
        QCRecordTiming(timing_file,timing_label_eff,
          "h1y_basis_recompute",0,Cputime()-trecompute,p,N,g,
          reuse_h1y_setup select "promotion unavailable or failed" else
            "reuse disabled");
      end if;
      QC_write_checkpoint(checkpoint_prefix, "data_setup", data_setup, pl);
    end if;
    V7PhaseSwitch(~v7phase,"frobenius_structures","coleman_data");
    data,frob_basis_images_cache :=
      coleman_data_with_frob_images_from_setup(data_setup : N:=N,
      printlevel:=pl,timing_file:=timing_file,
      timing_label:=timing_label_eff,
      reduction_method:=coleman_reduction_method,frobenius_backend:=frobenius_backend,
      checkpoint_prefix:=checkpoint_prefix,
        frobenius_checkpoint_path:=QC_checkpoint_enabled(checkpoint_prefix)
        select checkpoint_prefix cat "_coleman_frobenius_lift.bin" else "");
    QC_write_checkpoint(checkpoint_prefix,"frob_basis_images",
      QC_frob_basis_images_checkpoint(data,frob_basis_images_cache),pl);
    QC_write_checkpoint(checkpoint_prefix, "data", data, pl);
    QC_write_checkpoint(checkpoint_prefix, "basis2", data_setup`basis2, pl);
    t2:=Cputime();
    if pl gt 1 then printf " Computed Coleman data at p=%o to precision %o.\n", p,N; end if;
    print "time for Coleman data: ", t2-t1;
    QCRecordTiming(timing_file, timing_label_eff, "coleman_data", 0, t2-t1, p, N, g, "");
  else
    if pl gt 1 then printf " Reusing Coleman data at p=%o to precision %o.\n", p,data`N; end if;
    QCRecordTiming(timing_file, timing_label_eff, "coleman_data", 0, 0, p, N, g, "precomputed");
    accepted_images:=false;
    if not (precomputed_frob_basis_images cmpeq 0) then
      accepted_images,frob_basis_images_cache:=
        QC_frob_basis_images_from_checkpoint(
          precomputed_frob_basis_images,data,g);
      if not accepted_images then
        error "Supplied precomputed Frobenius basis images do not match the precomputed Coleman data";
      end if;
    else
      restored_images,restored_frob_images:=QC_read_checkpoint(
        checkpoint_prefix,"frob_basis_images",pl);
      if restored_images then
        accepted_images,frob_basis_images_cache:=
          QC_frob_basis_images_from_checkpoint(restored_frob_images,data,g);
      end if;
    end if;
    if accepted_images then
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_image_checkpoint_restore",0,0,p,N,g,
        Sprintf("images=%o",#frob_basis_images_cache));
    end if;
  end if;

  // The original matrix preceded symplectic normalization. Reuse only its
  // exact transform in the actual promoted Coleman basis; otherwise retain
  // the established fresh cup computation in the final QC call.
  prepared_cpm:=0;
  if &and[prepared_cup_basis[i,j] eq data`basis[i,j]:
      i in [1..2*g],j in [1..Degree(Q)]] then
    prepared_cpm:=sympl_basis_change*cpm*Transpose(sympl_basis_change);
    assert prepared_cpm eq standard_sympl_mat;
  end if;

  V7PhaseSwitch(~v7phase,"precision_accounting","point_series_bound");
  point_tadic_timer:=coho_profile_start("point_series_precision",true);
  // 23 Oct 2026: floor 2*N instead of the former hard-coded 100 (the loop
  // above and tadicprec still enforce the N-dependent minimum).
  // This floor relies on the truncation checks being active: the tail check of
  // Lemma 4.7 in the root isolation (applications.m) and tiny_integral_prec
  // (coleman_integrals.m), which certify what a truncated series loses. If those
  // checks are ever disabled, raise the floor again (the old value was 100).
  prec := Max([prec, 2*N, tadicprec(data, 1)]);
  coho_profile_end("point_series_precision",point_tadic_timer,true);
  S    := LaurentSeriesRing(Qp,prec);
  

  // ==========================================================
  // ===                    POINTS                       ===
  // ==========================================================
  V7PhaseSwitch(~v7phase,"disk_computations","points_and_disks");
  search_bound := 1000;
  tstage := Cputime();
  point_search_timer:=coho_profile_start("rational_point_search_total",true);
  Qpoints  := Q_points(data,search_bound:known_points:=rational_points); // small Q-rational points
  QCRecordTiming(timing_file, timing_label_eff, "rational_point_search", 0, Cputime()-tstage, p, N, g, Sprintf("bound=%o", search_bound));
  coho_profile_end("rational_point_search_total",point_search_timer,true);
  Nfactor := 1.5; // Additional precision for root finding in Qp_points
  computed_Qp_points := false;
  qp_lift_attempts := 0;
  qp_last_error := "";
  tstage := Cputime();
  while not computed_Qp_points and
        qp_lift_attempts lt qp_max_lift_attempts do
    qp_lift_attempts +:= 1;
    try
      Qppoints,data := Qp_points(data : points:=Qpoints, W0_inverse:=data`cohomology_setup`W0inv, Nfactor := Nfactor, printlevel := pl,
        skip_disk_indices := qp_skip_disk_indices,
        skip_affine_residues := qp_skip_affine_residues,
        allow_expensive_minpoly_lift :=
          qp_allow_expensive_minpoly_lift); // One Q_p-point for every retained residue disk.
      computed_Qp_points := true;
    catch e;
      qp_last_error := Sprint(e`Object);
      printf "WARNING: Qp_points attempt %o/%o failed at Nfactor=%o: %o\n",
        qp_lift_attempts,qp_max_lift_attempts,Nfactor,qp_last_error;
      Nfactor +:= 0.5;
    end try;
  end while;
  if not computed_Qp_points then
    error Sprintf(
      "Qp_points failed after %o attempts; last error: %o",
      qp_lift_attempts,qp_last_error);
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "qp_point_lifts", 0,
    Cputime()-tstage, p, N, g,
    Sprintf("Nfactor=%o,attempts=%o,skip_disk_indices=%o,allow_expensive_minpoly_lift=%o",
      Nfactor,qp_lift_attempts,qp_skip_disk_indices,
      qp_allow_expensive_minpoly_lift));
  tstage := Cputime();

  Fp := FiniteField(p);

  // Affine points where Frobenius lift isn't defined:
  bad_Qppoints := [P : P in Qppoints | is_bad(P, data) and not P`inf];
  bad_Qpoints := [P : P in Qpoints | is_bad(P, data) and not P`inf];
  bad_Qpindices := [i : i in [1..#Qppoints] | is_bad(Qppoints[i], data) 
                                            and not Qppoints[i]`inf];

  // Affine points where Frobenius lift is defined:
  good_Qpoints := [P : P in Qpoints | not is_bad(P, data) and not P`inf];
  good_Q_Qp_indices := [FindQpointQp(P,Qppoints) : P in good_Qpoints];
  numberofpoints := #Qppoints;

  // Find xy-coordinates of the small affine rational points as rational numbers.
  // Use LLL for this.
  point_timer:=coho_profile_start("v9_rational_coordinate_recovery",cohomology_profile);
  good_coordinates := [xy_coordinates(P,data:profile:=cohomology_profile) : P in good_Qpoints];
  good_affine_rat_pts_xy := [[lindepQp(P[1]), lindepQp(P[2])] : P in good_coordinates]; 
  bad_coordinates := [xy_coordinates(P,data:profile:=cohomology_profile) : P in bad_Qpoints];
  // TODO: This might not always work for very bad points
  bad_affine_rat_pts_xy := [[lindepQp(P[1]), lindepQp(P[2])] : P in bad_coordinates]; 
  coho_profile_end("v9_rational_coordinate_recovery",point_timer,cohomology_profile);

  if pl gt 1 then 
    print "\n Good affine rational points:", good_affine_rat_pts_xy;  
    print "\n Bad affine rational points:", bad_affine_rat_pts_xy;  
  end if;

  base_timer:=coho_profile_start("v9_base_point_record",cohomology_profile);
  if not QC_explicit_base_point_supplied(base_point) then
    // No coordinate pair was given, so take the first possible point.  Do
    // not use IsZero here: Magma regards the valid point [0,0] as zero.
    if not IsZero(base_point) then
      error "base_point must be the scalar 0 or a coordinate pair [x,y]";
    end if;
    global_base_point_index := 1;
    bQ := good_Qpoints[global_base_point_index]; // base point as Qpoint
    bQ_xy := good_affine_rat_pts_xy[global_base_point_index];  // xy-coordinates of base point
  else 
    bQ := set_point(base_point[1], base_point[2], data); // base point given
    bQ_xy := base_point;
    global_base_point_index := Index(good_affine_rat_pts_xy, base_point);
    if IsZero(global_base_point_index) then
      error Sprintf("The requested base point %o is not a good affine rational point on this patch.",base_point);
    end if;
  end if;
  coho_profile_end("v9_base_point_record",base_timer,cohomology_profile);
  base_timer:=coho_profile_start("v9_base_disk_lookup",cohomology_profile);
  local_base_point_index := FindQpointQp(bQ,Qppoints);       // Index of global base point in list of local points.
  coho_profile_end("v9_base_disk_lookup",base_timer,cohomology_profile);

  bpt:=0; // Construct a function-field place lazily, only for generic Hodge paths.
  if infinity_context cmpeq 0 or hodge_method_eff ne "hybrid" then
    bpt:=QC_generic_base_place(data,bQ_xy:profile:=cohomology_profile);
  end if;
  if pl gt 1 then printf "\n Using the base point %o.\n", bQ_xy; end if;
  good_affine_rat_pts_xy_no_bpt := Remove(good_affine_rat_pts_xy, global_base_point_index);
  QC_check_height_point_contract(height_pairing_training_points,
    height_pairing_holdout_points,bQ_xy,good_affine_rat_pts_xy_no_bpt); 

  ks := Exclude(good_Q_Qp_indices, local_base_point_index);  // indices in Qppoints of good affine 
                                                             // rational points with base point removed
  

  // compute Teichmueller representatives of good points
  point_timer:=coho_profile_start("v9_teichmueller_representatives",cohomology_profile);
  teichpoints := [**]; 
  for i := 1 to numberofpoints do
    disk_timer:=coho_profile_start(Sprintf("v9_teichmueller_disk_%o",i),cohomology_profile);
    teichpoints[i] := is_bad(Qppoints[i],data) select 0  else teichmueller_pt(Qppoints[i],data); // No precision loss
    coho_profile_end(Sprintf("v9_teichmueller_disk_%o",i),disk_timer,cohomology_profile);
  end for;
  coho_profile_end("v9_teichmueller_representatives",point_timer,cohomology_profile);

  // Base-point Frobenius ambient data.  frob_struc_ambient is independent of
  // the correspondence Z and is reused in the correspondence loop below.
  point_timer:=coho_profile_start("v9_base_teichmueller",cohomology_profile);
  b0 := teichmueller_pt(bQ,data); 
  b0pt := [QQ!c : c in xy_coordinates(b0, data:profile:=cohomology_profile)];
  coho_profile_end("v9_base_teichmueller",point_timer,cohomology_profile);
  frob_ambient_cache := precomputed_frob_ambient;
  v7_G_evaluation_cache:=0;
  v8_equiv_cache:=0;v8_height_cache:=AssociativeArray();
  frob_base_transport_cache := 0;
  frob_point_transport_cache := [* 0 : i in [1..numberofpoints] *];
  frob_to_z_transport_cache := [* 0 : i in [1..numberofpoints] *];
  height_point_transport_cache := [* 0 : i in [1..#ks] *];
  transport_ambient_restored:=false;
  restored_transport:=false;
  if QC_checkpoint_enabled(checkpoint_prefix) then
    restored_transport,restored_base_transport,
      restored_point_transport,restored_to_z_transport:=
        transport_ambient_read_checkpoint(
          checkpoint_prefix cat "_transport_ambient_lean",data,pl);
  end if;
  if not restored_transport and
      QC_checkpoint_enabled(resume_checkpoint_prefix) and
      resume_checkpoint_prefix ne checkpoint_prefix then
    restored_transport,restored_base_transport,
      restored_point_transport,restored_to_z_transport:=
        transport_ambient_read_checkpoint(
          resume_checkpoint_prefix cat "_transport_ambient_lean",data,pl);
  end if;
  if restored_transport and #restored_point_transport eq numberofpoints and
      #restored_to_z_transport eq numberofpoints and
      QC_local_points_equal(restored_base_transport`P1,bQ) and
      QC_local_points_equal(restored_base_transport`P2,b0) then
    frob_base_transport_cache:=restored_base_transport;
    frob_point_transport_cache:=restored_point_transport;
    frob_to_z_transport_cache:=restored_to_z_transport;
    transport_ambient_restored:=true;
    QCRecordTiming(timing_file,timing_label_eff,"transport_ambient_restore",0,
      0,p,N,g,Sprintf("points=%o,base_point=%o",numberofpoints,bQ_xy));
  elif restored_transport and pl gt 0 then
    print " WARNING: rejected transport checkpoint with incompatible point counts or base point.";
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "point_bookkeeping", 0, Cputime()-tstage, p, N, g, Sprintf("Qpoints=%o,Qppoints=%o", #Qpoints, #Qppoints));

  // ==========================================================
  // ===                  CORRESPONDENCES                 ===
  // ==========================================================

  V7PhaseSwitch(~v7phase,"frobenius_structures","hecke_correspondences");
  if pl gt 1 then printf "\n Computing correspondences";  end if;

  t1 := Cputime();
  // Want rho-1 independent `nice` correspondences.
  // Construct them using powers of Hecke operator
  q := IsZero(hecke_prime) select p else hecke_prime;
  if not (hecke_holomorphic_provider cmpeq 0) then
    if #hecke_holomorphic_operators gt 0 then error "Supply a Hecke provider or matrices, not both";end if;
    hecke_holomorphic_operators:=hecke_holomorphic_provider(data);
  end if;
  if #hecke_holomorphic_operators gt 0 then
    // These exact column-action matrices MUST be in the current holomorphic
    // basis. Their provenance is modular forms/symbols, not guessed spectra.
    if #polys gt 0 then error "Explicit Tp polynomials cannot be silently applied to a different Hecke-algebra generator";end if;
    correspondences,Tq,corr_loss:=AlternativeHeckeCorrespondences(
      Transpose(Submatrix(data`F,1,1,2*g,2*g)),hecke_holomorphic_operators,p,N);
    corr_loss:=-corr_loss;
    if pl gt 0 then printf " Alternative Hecke algebra: %o supplied operators, %o trace-zero correspondences.\n",#hecke_holomorphic_operators,#correspondences;end if;
  else
    correspondences, Tq, corr_loss := hecke_corr(data,q : N := N, basis0:=basis0,basis1:=basis1,printlevel:=pl,polys:=polys);
  end if;
  t2 := Cputime();

  // Preserve the requested rational correspondences, but integral kernels
  // cannot coerce 1/p into Z/p^N. Use a documented homogeneous representative.
  // Heights, corrections and root targets are scaled together; the existing
  // conservative correspondence precision loss is retained, never reset.
  requested_correspondences:=correspondences;
  correspondence_scales:=[p^Maximum(0,-Minimum([0] cat
    [Valuation(c,p):c in Eltseq(Z)|c ne 0])):Z in correspondences];
  correspondences:=[correspondence_scales[i]*correspondences[i]:i in [1..#correspondences]];
  print "EFR7_CORRESPONDENCE_SCALES",correspondence_scales;
  QC_write_checkpoint(checkpoint_prefix,"requested_correspondences",
    <requested_correspondences,correspondence_scales>,pl);
  if not (away_height_function cmpeq 0) then
    original_away:=away_height_function;
    away_height_function:=func<l,P|correspondence_scales[l]*original_away(l,P)>;
  end if;
  if #joint_target_vectors gt 0 then
    assert &and[#row eq #correspondences:row in joint_target_vectors];
    joint_target_vectors:=[*[correspondence_scales[i]*row[i]:i in [1..#row]]:
      row in joint_target_vectors*];
  end if;
  if #target_values_list gt 0 then
    target_values_list:=[*[correspondence_scales[i]*v:v in target_values_list[i]]:
      i in [1..#target_values_list]*];
  end if;

  height_correspondence_limit:=IsZero(number_of_height_correspondences)
    select #correspondences else number_of_height_correspondences;
  // Supplied height coefficients need no auxiliary correspondence loop.
  if #height_coeffs gt 0 then
    height_correspondence_limit:=number_of_correspondences;
  end if;
  if height_correspondence_limit lt number_of_correspondences then
    error "number_of_height_correspondences must be at least number_of_correspondences";
  end if;
  if height_correspondence_limit gt #correspondences then
    error Sprintf(
      "Requested up to %o height correspondences, but only %o were constructed.",
      height_correspondence_limit,#correspondences);
  end if;
  if pl gt 0 and height_correspondence_limit gt number_of_correspondences then
    printf " Using %o final QC correspondences and up to %o correspondences for adaptive height fitting.\n",
      number_of_correspondences,height_correspondence_limit;
  end if;

  // Exact tensor certification precedes any shared series arithmetic.
  if not height_algebra_method in {"auto","algebra","scalar"} then
    error "height_algebra_method must be auto, algebra or scalar";
  end if;
  valgebra:=V7PhaseBegin("height_calculations","height_algebra_setup");
  theightalgebra:=Cputime();
  algebra_ok,height_algebra,algebra_reason:=AlternativeHeightAlgebra(
    Tq,correspondences[1..height_correspondence_limit]:mode:=height_algebra_method,
    amortized_count:=number_of_correspondences);
  if not algebra_ok then height_algebra:=0;end if;
  printf "ALT2_HEIGHT_ALGEBRA enabled=%o reason=%o\n",algebra_ok,algebra_reason;
  QCRecordTiming(timing_file,timing_label_eff,"height_algebra_setup",0,
    Cputime()-theightalgebra,p,N,g,Sprintf("enabled=%o,reason=%o",algebra_ok,algebra_reason));

  V7PhaseEnd(valgebra);
  Ncorr := N + Min(corr_loss, 0);
  // Certifying an action or constructing a p-adic field requires positive
  // absolute precision. Reject an inadequate budget at its source.
  if Ncorr le 0 then
    error Sprintf("HECKE_CORRESPONDENCE_PRECISION: working=%o, certified=%o, loss=%o, p=%o; no positive correspondence precision remains",
      N,Ncorr,corr_loss,p);
  end if;
  // Certify the correspondence classes: conditions (b)-(d) of [BDM+19, 4.4]
  // exactly, Z*C in Q[Tq] exactly when Tq is rational, and (a) modulo p^Ncorr,
  // the certified precision of the rational representative Z' (for both
  // conventions phi^*omega = F omega and F^T omega).
  for i in [1..#correspondences] do
    if Type(BaseRing(Tq)) eq FldRat then
      okZ, repZ := CheckNiceZ(correspondences[i], g : p := p, A := Tq, verbose := false);
    else
      okZ, repZ := CheckNiceZ(correspondences[i], g : p := p, verbose := false);
    end if;
    Fm := Submatrix(data`F,1,1,2*g,2*g);
    // Assumption (4.4) of the corrected Section 4: F has p-integral entries.
    if minvalp(Fm, p) lt 0 then
      error Sprintf("NOT_CERTIFIED: the Frobenius matrix F is not p-integral (minimum valuation %o)", minvalp(Fm, p));
    end if;
    _, repF := CheckNiceZ(correspondences[i], g : p := p, F := Fm, NF := Ncorr, verbose := false);
    _, repFt := CheckNiceZ(correspondences[i], g : p := p, F := Transpose(Fm), NF := Ncorr, verbose := false);
    printf "CHECK_Z corr=%o b_Fil1=%o c_cup=%o d_antisym=%o ZC_in_QA=%o min_v_Z=%o a(F):res=%o,checked=%o,ok=%o a(F^T):res=%o,checked=%o,ok=%o\n",
      i, repZ["b_Fil1"], repZ["c_cup_zero"], repZ["d_antisymmetric"],
      IsDefined(repZ,"ZC_in_QA") select repZ["ZC_in_QA"] else "n/a", repZ["min_valuation_Z"],
      repF["a_residual_valuation"], repF["a_checked_to_precision"], repF["a_consistent"],
      repFt["a_residual_valuation"], repFt["a_checked_to_precision"], repFt["a_consistent"];
    if not okZ then
      error Sprintf("CHECK_Z: correspondence %o fails the exact conditions (b)-(d) or Z*C in Q[Tq]", i);
    end if;
    // Convention: phi^*omega = F*omega, so (a) reads F^T Z F = p Z (section 4.1; the F^T form is printed for the record only).
    if not repF["a_consistent"] then
      error Sprintf("CHECK_Z: correspondence %o is not Frobenius-invariant (condition (a), F^T Z F = p Z) modulo p^Ncorr", i);
    end if;
  end for;
  if not (certified_hecke_minpoly cmpeq 0) then
    annihilator:=Evaluate(certified_hecke_minpoly,Tq);
    assert &and[Valuation(c,p) ge Ncorr:c in Eltseq(annihilator)];
    print "QCI_HECKE_ACTION_CERTIFICATE",Degree(certified_hecke_minpoly),Ncorr;
  end if;
  // correspondences and Tq are provably correct to O(p^Ncorr), at least if q = p. We
  // represent them via rational approximations.
  //
  Qpcorr := pAdicField(p, Ncorr);
  mat_space := KMatrixSpace(Qpcorr, 2*g, 2*g);
  if #hecke_holomorphic_operators gt 0 then
    if pl gt 1 then printf "\nSeparating element of the supplied Hecke algebra acting on H^1:\n%o\n",Tq;end if;
    hecke_note:=Sprintf("supplied_operators=%o,separating_element=true",#hecke_holomorphic_operators);
  else
    if pl gt 1 then printf "\nHecke operator at %o acting on H^1:\n%o\n",q,Tq;end if;
    hecke_note:=Sprintf("q=%o",q);
  end if;
  print "time for Hecke operator calculation: ", t2-t1;
  QCRecordTiming(timing_file,timing_label_eff,"hecke_operator",0,t2-t1,p,N,g,hecke_note);
  // Diagonality and characteristic-polynomial degree do not test generation.
  // The generic height kernel below needs no cyclic-generator hypothesis.
  if q ne p and #hecke_holomorphic_operators eq 0 then
    printf "\n WARNING: Using Hecke operator T_%o, but %o isn't our working prime %o. The result will not be provably correct.\n", q, q, p; 
  end if;  
  
  t1 := Cputime();
  if #polys eq 0 then
    // Check if Hecke operator generates. Need to do this using p-adic arithmetic.
    if Dimension(sub<mat_space | ChangeUniverse(correspondences, mat_space)>) lt rho-1 then
      error "The supplied Hecke algebra does not yet span the requested correspondence space";
    end if;
  end if;
  t2 := Cputime();
  //end if;
    
  if pl gt 1 then printf "\n Nice correspondences:\n%o\n\n", correspondences; end if;
  print "Time for nice correspondences: ", t2-t1;
  QCRecordTiming(timing_file, timing_label_eff, "nice_correspondences", 0,
    t2-t1, p, N, g, Sprintf("final_count=%o,height_limit=%o,available=%o",
      number_of_correspondences,height_correspondence_limit,#correspondences));

  if #target_values_list gt 0 then
    if #target_values_list lt number_of_correspondences then
      error Sprintf(
        "target_values_list has %o entries but %o correspondences were requested.",
        #target_values_list, number_of_correspondences);
    end if;
    if exists{k:k in [1..number_of_correspondences] |
        #target_values_list[k] eq 0} then
      error "Every target_values_list entry must contain at least one target.";
    end if;
  end if;

  Tq_small := ExtractBlock(Tq,1,1,g,g);                // Hecke operator at q on H^0(X,Omega^1)
  char_poly_Tq := CharacteristicPolynomial(Tq_small);  
  Qp_ext := quo<PolynomialRing(Qp) | char_poly_Tq>;
  Salpha := quo<PolynomialRing(S) | char_poly_Tq>;

  V7PhaseSwitch(~v7phase,"hodge_structures","equivariant_splitting");
  // Compute an End0(J)-equivariant splitting of the Hodge filtration.
  t1:=Cputime();
  
  Nsplit := Infinity(); // certified precision of eqsplit (a supplied eqsplit is exact)
  if IsZero(eqsplit) then
    if unit_root_splitting then 
      // Compute the unit root splitting 
      FQp := Matrix(Qp, 2*g, 2*g, [abs_coerce(Qp, x, data`N) : x in Eltseq(Submatrix(data`F,1,1,2*g,2*g))]); // Frobenius over Qp
      char_poly_frob := CharacteristicPolynomial(FQp);
      fact := Factorisation(char_poly_frob);
      assert #fact ge 2;
      non_unit_root_char_poly := &*[t[1]^t[2] : t in fact | &and[Valuation(Coefficient(t[1],i)) gt 0 : i in [0..Degree(t[1])-1]]];
      assert Degree(non_unit_root_char_poly) eq g;
      Mp := EchelonForm(ChangeRing(Evaluate(non_unit_root_char_poly, FQp), pAdicField(p, N-2))); 
      assert Rank(Mp) eq g;
      // basis of the unit root subspace wrt symplectic basis
      W_wrt_simpl := Transpose(Submatrix(ChangeRing(Mp, Rationals()), 1,1,g,2*g));
      // the splitting matrix is the unique matrix leaving the holomorphic
      // differentials invariant and vanishing along the unit root subspace.
      W_lower := ExtractBlock(W_wrt_simpl, g+1, 1, g, g);
      W_upper_minus := [-Vector(RowSequence(W_wrt_simpl)[i]) : i in [1..g]];
      split := Transpose(Matrix(Solution(W_lower, W_upper_minus)));
      eqsplit := BlockMatrix(2, 1, [IdentityMatrix(Rationals(),g), split]);
      // Certified precision of split: the unit-root basis is known to nW
      // digits (tracked through EchelonForm); then (I') for the g x g solve.
      nW := Integers()!Min([N-2] cat [AbsolutePrecision(Mp[i,j]) : i in [1..g], j in [1..2*g]]);
      vWl := minvalp(W_lower^-1, p);
      Nsplit := Min(nW + vWl, nW + 2*vWl + Min([nW] cat [Valuation(c,p) : c in Eltseq(W_wrt_simpl) | c ne 0]));
      // Certify the computed unit-root subspace W (Section 4.4, splitting
      // paragraph; Remark 3.15) by its Frobenius-invariance residual. Frobenius
      // acts on coordinate vectors by Phi = F^T (as in hecke_corr). In the basis
      // [W | W'] with W' = (e_1..e_g) (holomorphic directions), Phi has the block
      // form [[A, B], [E', C]]; if [W | W'] is unimodular, A is invertible mod p
      // and C = 0 mod p (slopes 0 on W, 1 on its complement), then the true
      // unit-root subspace is the graph of an X with ord_p(X) >= ord_p(E').
      Phi_ur := Transpose(Submatrix(data`F,1,1,2*g,2*g));
      // A saturated Z-basis of the Q-span of the columns of W (the subspace is
      // unchanged), so that W is p-integral and primitive mod p; then extend it
      // by standard basis vectors to a basis of F_p^{2g}, which gives a
      // unimodular [W | W'].
      Wcols := [Eltseq(Transpose(W_wrt_simpl)[i]) : i in [1..g]];
      den := LCM([Denominator(c) : c in &cat Wcols]);
      Wsat := Saturation(Matrix(Integers(), g, 2*g, [Integers()!(den*c) : c in &cat Wcols]));
      Wur := ChangeRing(Transpose(Wsat), Rationals());
      assert minvalp(Wur,p) ge 0;
      Wp := ChangeRing(Wsat, GF(p)); cols_c := [];
      for j in [1..2*g] do
        test := VerticalJoin(Wp, Matrix(GF(p), [[k eq j select 1 else 0 : k in [1..2*g]] : k in [1]]));
        if Rank(VerticalJoin(Wp, Matrix(GF(p), #cols_c+1, 2*g, &cat[[k eq jj select 1 else 0 : k in [1..2*g]] : jj in cols_c cat [j]]))) eq g+#cols_c+1 then
          Append(~cols_c, j);
        end if;
        if #cols_c eq g then break; end if;
      end for;
      if #cols_c ne g then error "NOT_CERTIFIED: the unit-root subspace is not of full rank mod p"; end if;
      Wcomp := Matrix(Rationals(), 2*g, g, [[k eq cols_c[j] select 1 else 0 : j in [1..g]] : k in [1..2*g]]);
      Bfull_ur := HorizontalJoin(Wur, Wcomp);
      assert Valuation(Determinant(Bfull_ur),p) eq 0;
      Fb_ur := Bfull_ur^-1*Phi_ur*Bfull_ur;
      A_ur := Submatrix(Fb_ur,1,1,g,g); C_ur := Submatrix(Fb_ur,g+1,g+1,g,g); E_ur := Submatrix(Fb_ur,g+1,1,g,g);
      Fb_alt := Bfull_ur^-1*Transpose(Phi_ur)*Bfull_ur;  // the other convention, for the record
      R_ur := Min([data`N] cat [Valuation(c,p) : c in Eltseq(E_ur) | c ne 0]);
      printf "UNIT_ROOT_CERTIFICATE residual(F^T)=%o residual(F)=%o det(A)_val=%o minval(C)=%o Nsplit_before=%o\n",
        R_ur, Min([data`N] cat [Valuation(c,p) : c in Eltseq(Submatrix(Fb_alt,g+1,1,g,g)) | c ne 0]),
        Valuation(Determinant(A_ur),p), minvalp(C_ur,p), Nsplit;
      if Valuation(Determinant(A_ur),p) ne 0 or minvalp(C_ur,p) lt 1 then
        error "NOT_CERTIFIED: unit-root block structure fails (A must be invertible mod p and C = 0 mod p)";
      end if;
      Nsplit := Min(Nsplit, R_ur);
    else 
      //eqsplit := eq_split(Tq); // Bug with X0*(303)
      if q eq p and #hecke_holomorphic_operators eq 0 then
        certified_T_precision:=QC_hecke_precision_from_frobenius(
          Transpose(Submatrix(data`F,1,1,2*g,2*g)),Tq,p,data`N);
        // The fixed requirement N-3 is a legacy heuristic; the certified precision
        // Nsplit is propagated into Nend (Section 4.4, splitting paragraph), so any
        // positive certified precision is acceptable here.
        eqsplit,Nsplit:=QC_equivariant_splitting_finite(Tq,p,
          certified_T_precision,1);
      else
        eqsplit:=equivariant_splitting(Tq);
      end if;
    end if; // unit_root_splitting
  else
    // A supplied splitting is verified exactly: equivariant under Tq,
    // isotropic (symmetric lower block) and complementary to H^0.
    big_split0 := BlockMatrix(1,2,[ChangeRing(eqsplit,Rationals()),ZeroMatrix(Rationals(),2*g,g)]);
    res0 := big_split0*Transpose(Tq) - Transpose(Tq)*big_split0;
    split0 := Submatrix(ChangeRing(eqsplit,Rationals()),g+1,1,g,g);
    if IsZero(res0) and split0 eq Transpose(split0) and Submatrix(ChangeRing(eqsplit,Rationals()),1,1,g,g) eq IdentityMatrix(Rationals(),g) then
      Nsplit := Infinity();
    else
      Nsplit := Min([N] cat [Valuation(c,p) : c in Eltseq(res0) | c ne 0]);
      printf "SUPPLIED_SPLITTING: not exactly equivariant/isotropic/complementary; precision taken from the residual: %o\n", Nsplit;
    end if;
  end if; // IsZero(eqsplit)

  // Test equivariance of splitting 
  big_split := BlockMatrix(1,2,[eqsplit,ZeroMatrix(Rationals(),2*g,g)]);
  check_equiv := ChangeRing((big_split*Transpose(Tq) - Transpose(Tq)*big_split), pAdicField(p, N-2));     
  min_val_check_equiv := Min([Min([Valuation(check_equiv[i,j]) : j in [1..g]]): i in [1..2*g]]);
  // The splitting is used to its certified precision Nsplit (propagated into
  // Nend, Section 4.4 splitting paragraph), so equivariance is required only
  // to min(N-3, Nsplit) digits; N-3 alone was a fixed heuristic.
  if min_val_check_equiv lt Min(N-3, Nsplit) then
    error Sprintf("NOT_CERTIFIED: splitting equivariance residual %o below min(N-3, Nsplit) = %o", min_val_check_equiv, Min(N-3, Nsplit));
  end if;

  t2 := Cputime();
  //assert IsZero(big_split*Transpose(Tq) - Transpose(Tq)*big_split);     // Test equivariance
  if pl gt 1 then printf "\n equivariant splitting:\n%o\n", eqsplit; end if;
  minvaleqsplit := minvalp(eqsplit, p);
  print "SPLITTING_CERTIFIED_PRECISION", Nsplit;
  print "Time for equivariant splitting: ", t2-t1;
  QCRecordTiming(timing_file, timing_label_eff, "equivariant_splitting", 0, t2-t1, p, N, g, "");

  F_lists := [* *]; // functions vanishing in rational points, one for each corresp
  zeroes_lists := [* *]; // zeroes of functions in F_lists; these are centered at 0, i.e. shifted 
  zero_points_lists := [* *]; // the corresponding affine p-adic points, retaining target and disk indices
  sols_lists := [* *]; // p-adic points corresponding to zeroes. 
  root_unresolved_masks := [* *]; // true if a QC series is zero modulo the available precision on a disk
  local_height_lists := [* *]; // local height as power series 
  E1_E2_lists := [* *]; // E1 tensor E2 as power series
  E1_lists := [* *]; 
  E2_lists := [* *]; 
  final_good_disk_masks := [* *];
  NE1E2Ps := Ncorr;  // Precision of E1 tensor E2 of auxiliary points
  Nhts := Ncorr; // Precision of local heights of auxiliary points
  Nexpansions := []; // Precision of power series expansion of local heights 
  c1s := [];
  valetas := [];
  valbetafils := [];
  maxdeggammafils := [];
  minvalgammafils := []; 
  if #height_coeffs eq 0 or not use_log_basis then 
    heights := [* *];    // heights of auxiliary points. Different correspondences allowed (might cut down the # of necessary rational pts).
    E1P := 0;
    height_pairing_basis_mode := "";
    equivariant_bilinear_basis := [* *];
    changebasis := IdentityMatrix(QQ,g);
    super_space := VectorSpace(Qp, g);
    E1_E2_subspace := sub<super_space | [Zero(super_space)]>;
    E1_E2_Ps := [* *]; // E1 tensor E2 of auxiliary points
  end if;

  // Cached Z-independent Hodge data.  The selected ambient and, for the
  // hybrid method, geometry-side gamma-system matrices are reused for every
  // correspondence.
  hodge_placewise_ambient_cache := precomputed_hodge_ambient;
  hodge_placewise_ambient_prec := hodge_placewise_ambient_cache cmpeq 0
    select 0 else hodge_placewise_ambient_cache`prec;
  hodge_hybrid_ambient_cache := precomputed_hodge_hybrid_ambient;
  if not (hodge_hybrid_ambient_cache cmpeq 0) and
      not QC_hodge_hybrid_ambient_matches(
        hodge_hybrid_ambient_cache,data,bQ_xy,N) then
    error "The supplied hybrid-Hodge ambient checkpoint does not match the curve, basis, precision, or base point";
  end if;
  if hodge_hybrid_ambient_cache cmpeq 0 then
    restored_hodge,restored_hodge_ambient:=QC_read_checkpoint(
      checkpoint_prefix,Sprintf("hodge_hybrid_ambient_lean_prec%o",N),pl);
    if not restored_hodge and
        QC_checkpoint_enabled(resume_checkpoint_prefix) and
        resume_checkpoint_prefix ne checkpoint_prefix then
      restored_hodge,restored_hodge_ambient:=QC_read_checkpoint(
        resume_checkpoint_prefix,
        Sprintf("hodge_hybrid_ambient_lean_prec%o",N),pl);
    end if;
    if restored_hodge and QC_hodge_hybrid_ambient_matches(
        restored_hodge_ambient,data,bQ_xy,N) then
      hodge_hybrid_ambient_cache:=restored_hodge_ambient;
      QCRecordTiming(timing_file,timing_label_eff,"hodge_ambient_restore",0,
        0,p,N,g,Sprintf("prec=%o,base_point=%o",
          restored_hodge_ambient`prec,bQ_xy));
    elif restored_hodge and pl gt 0 then
      print " WARNING: rejected hybrid-Hodge ambient checkpoint with incompatible base point or metadata.";
    end if;
  end if;
  hodge_hybrid_ambient_prec := hodge_hybrid_ambient_cache cmpeq 0
    select 0 else hodge_hybrid_ambient_cache`prec;
  hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
  

  V7PhaseSwitch(~v7phase,"height_calculations","pairing_basis");
  generic_pairing:=not use_log_basis and #height_coeffs eq 0 and
    height_pairing_basis_method in {"auto","equivariant"};
  height_dimension:=g;
  if generic_pairing then
    if #ks eq 0 then error "HEIGHT_PAIRING_UNDERDETERMINED: no non-base known points available"; end if;
    tbasis:=Cputime();
    pairing_input_precision:=Integers()!Minimum(Ncorr,N-3);
    pairing_space:=QC_height_pairing_basis([*Tq_small*] cat height_pairing_operators,
      p,pairing_input_precision:min_precision:=height_pairing_min_precision,printlevel:=pl);
    pairing_basis_precision:=pairing_space`precision;
    equivariant_bilinear_basis:=pairing_space`basis;
    equivariant_flat_rows:=pairing_space`flat;
    height_dimension:=pairing_space`dimension;
    height_pairing_basis_mode:="equivariant";
    E1P:=1;
    pairing_rows:=[* *];
    if QC_checkpoint_enabled(checkpoint_prefix) then
      Flinear:=Open(checkpoint_prefix cat "_pairing_linear_data.m","w");
      fprintf Flinear,"DiagnosticP:=%o; DiagnosticN:=%o; DiagnosticBasisPrecision:=%o;\n",p,N,pairing_basis_precision;
      fprintf Flinear,"DiagnosticT:=Matrix(Rationals(),%o,%o,%o);\n",g,g,Eltseq(Tq_small);
      fprintf Flinear,"DiagnosticSplitting:=Matrix(Rationals(),%o,%o,%o);\n",2*g,g,Eltseq(eqsplit);
      fprintf Flinear,"DiagnosticFlatBasis:=Matrix(Integers(),%o,%o,%o);\n",height_dimension,g*(g+1) div 2,Eltseq(equivariant_flat_rows);
      delete Flinear;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"height_pairing_basis",0,
      Cputime()-tbasis,p,N,g,Sprintf("dimension=%o,precision=%o",height_dimension,pairing_basis_precision));
  end if;
  // Final all-disk functions and auxiliary height observations have different
  // costs. The dimension and point limit give a LOWER bound on the number of
  // global structures needed; no unknown future rank gain is assumed.
  if generic_pairing then
    fit_points:=#height_pairing_training_points gt 0 select #height_pairing_training_points else height_pairing_max_points;
    if fit_points eq 0 or height_correspondence_limit lt Ceiling(height_dimension/fit_points) then
      error "HEIGHT_FAMILY_TOO_SMALL: insufficient candidate count for the training budget";
    end if;
  end if;
  vfglobal:=V7PhaseBegin("frobenius_structures","global_hecke_family_setup");
  tg:=Cputime();global_count:=number_of_correspondences;
  if generic_pairing then
    fit_points:=#height_pairing_training_points gt 0 select #height_pairing_training_points else height_pairing_max_points;
    if fit_points gt 0 then global_count:=Max(global_count,Ceiling(height_dimension/fit_points));end if;
  end if;
  global_count:=Min(global_count,height_correspondence_limit);
  ok_global,global_frobenius_algebra,global_reason:=AlternativeHeightAlgebra(Tq,
    correspondences[1..height_correspondence_limit]:mode:=frobenius_algebra_method,
    amortized_count:=global_count);
  if not ok_global then global_frobenius_algebra:=0;end if;
  QCRecordTiming(timing_file,timing_label_eff,"v8_global_hecke_family_setup",0,Cputime()-tg,p,N,g,
    Sprintf("enabled=%o,minimum_structures=%o,reason=%o",ok_global,global_count,global_reason));
  printf "EFR8_GLOBAL_ALGEBRA enabled=%o minimum_structures=%o reason=%o\n",ok_global,global_count,global_reason;
  V7PhaseEnd(vfglobal);
  prepared_hodge:=[* *];prepared_frobenius:=[* *];
  processed_height_correspondences:=0;
  for l := 1 to height_correspondence_limit do
    Z := correspondences[l];
    is_final_correspondence:=not height_preparation_only and l le number_of_correspondences;

    if not hodge_reuse_ambient then
      if hodge_method_eff eq "hybrid" then
        hodge_hybrid_ambient_cache := 0;
        hodge_hybrid_ambient_prec := 0;
        hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
      elif hodge_method_eff eq "placewise" then
        hodge_placewise_ambient_cache := 0;
        hodge_placewise_ambient_prec := 0;
      end if;
    end if;

    // ==========================================================
    // ===                     HODGE                       ===
    // ==========================================================
    
    V7PhaseSwitch(~v7phase,"hodge_structures",Sprintf("hodge_%o",l));
    QC_check_away_height_contract(away_height_function,target_values_list,bQ_xy,l,p);
    t1 := Cputime();
    if pl gt 0 then printf  " Computing Hodge filtration for correspondence %o.\n", l; end if;
    if pl gt 0 then
      printf " Hodge method: %o.\n",hodge_method_eff;
    end if;

    if assigned betafil then delete betafil; end if;
    if assigned hodge_diag then delete hodge_diag; end if;
    hodge_validate_this := false;
    hodge_prec := N; 
    hodge_attempts := 0;
    hodge_using_split_fallback := false;
    hodge_ambient_seconds := 0;
    hodge_restored:=l le #precomputed_hodge_correspondences and
      not (precomputed_hodge_correspondences[l] cmpeq 0);
    if hodge_restored then
      saved_hodge:=precomputed_hodge_correspondences[l];
      if #saved_hodge lt 5 then
        error Sprintf("Precomputed Hodge correspondence %o is malformed",l);
      end if;
      eta:=saved_hodge[1]; betafil:=saved_hodge[2];
      gammafil:=saved_hodge[3]; hodge_loss:=saved_hodge[4];
      hodge_prec:=saved_hodge[5];
      hodge_validate_this:=#saved_hodge ge 6 select saved_hodge[6] else false;
      if #Eltseq(betafil) ne g or #Eltseq(gammafil) ne Degree(Q) or
          #Eltseq(eta) ne #data`basis-2*g then
        error Sprintf(
          "Precomputed Hodge correspondence %o has incompatible dimensions",l);
      end if;
      if pl gt 0 then
        printf " Restored validated Hodge correspondence %o from the supplied checkpoint.\n",l;
      end if;
      QCRecordTiming(timing_file,timing_label_eff,"hodge_correspondence_restore",
        l,0,p,N,g,Sprintf("prec=%o,validated=%o",hodge_prec,
          hodge_validate_this));
    else
    repeat
      try
        if hodge_method_eff eq "split" or hodge_using_split_fallback then
          if bpt cmpeq 0 then
            bpt:=QC_generic_base_place(data,bQ_xy:profile:=cohomology_profile);
          end if;
          eta,betafil,gammafil,hodge_loss := hodge_data_split(data,Z,bpt: prec := hodge_prec);
        elif hodge_method_eff eq "hybrid" then
          if hodge_hybrid_ambient_cache cmpeq 0 or hodge_hybrid_ambient_prec lt hodge_prec then
            if pl gt 0 then printf " Computing cached hybrid Hodge ambient data to precision %o.\n", hodge_prec; end if;
            thodgeamb := Cputime();
            hodge_hybrid_ambient_cache := hodge_hybrid_ambient_data(data,bpt:
              prec := hodge_prec, guard_digits := hodge_guard_digits,
              optimize_fields := true,
              preferred_fields := cpm_hybrid_diag cmpeq 0 select [* *]
                else cpm_hybrid_diag`optimized_fields,
              shared_local_cache := cpm_shared_local_cache,
              infinity_context := infinity_context, base_point_xy := bQ_xy,
              printlevel := pl);
            hodge_hybrid_ambient_prec := hodge_prec;
            hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
            QC_write_checkpoint(checkpoint_prefix,
              Sprintf("hodge_hybrid_ambient_lean_prec%o", hodge_prec),
              hodge_hybrid_checkpoint(hodge_hybrid_ambient_cache), pl);
            hodge_ambient_elapsed := Cputime()-thodgeamb;
            hodge_ambient_seconds +:= hodge_ambient_elapsed;
            if pl gt 0 then print "Time for cached hybrid Hodge ambient data: ", hodge_ambient_elapsed; end if;
            QCRecordTiming(timing_file, timing_label_eff, "hodge_ambient", l,
              hodge_ambient_elapsed, p, N, g,
              Sprintf("method=hybrid,prec=%o,shared_cup_local=%o,field_optimization_failed=%o,field_presentation_reused=%o,conorm_fallback=%o",
                hodge_prec,hodge_hybrid_ambient_cache`shared_local_expansions,
                true in hodge_hybrid_ambient_cache`field_optimization_failed,
                true in hodge_hybrid_ambient_cache`field_presentation_reused,
                true in hodge_hybrid_ambient_cache`conorm_fallback_used));
          end if;
          hodge_validate_this := hodge_validate or debug or hodge_attempts gt 0;
          eta,betafil,gammafil,hodge_loss,hodge_diag,hodge_hybrid_solver_cache :=
            hodge_hybrid_data_from_ambient_cached_diagnostic(
              hodge_hybrid_ambient_cache,Z,hodge_hybrid_solver_cache:
              validate := hodge_validate_this, printlevel := pl);
        else
          if hodge_placewise_ambient_cache cmpeq 0 or
              hodge_placewise_ambient_prec lt hodge_prec then
            if pl gt 0 then printf " Computing cached placewise Hodge ambient data to precision %o.\n", hodge_prec; end if;
            thodgeamb := Cputime();
            hodge_placewise_ambient_cache := hodge_ambient_data(data,bpt:
              prec := hodge_prec, printlevel := pl);
            hodge_placewise_ambient_prec := hodge_prec;
            QC_write_checkpoint(checkpoint_prefix,
              Sprintf("hodge_placewise_ambient_prec%o", hodge_prec),
              hodge_placewise_ambient_cache, pl);
            hodge_ambient_elapsed := Cputime()-thodgeamb;
            hodge_ambient_seconds +:= hodge_ambient_elapsed;
            if pl gt 0 then print "Time for cached placewise Hodge ambient data: ", hodge_ambient_elapsed; end if;
            QCRecordTiming(timing_file, timing_label_eff, "hodge_ambient", l,
              hodge_ambient_elapsed, p, N, g,
              Sprintf("method=placewise,prec=%o", hodge_prec));
          end if;
          eta,betafil,gammafil,hodge_loss :=
            hodge_data_from_ambient(hodge_placewise_ambient_cache,Z);
        end if;
      catch e;
        hodge_attempts +:= 1;
        if pl gt 0 then
          printf " Hodge attempt %o failed at precision %o: %o\n", hodge_attempts, hodge_prec, e`Object;
        end if;
        if hodge_method_eff eq "split" or hodge_using_split_fallback then
          if hodge_prec ge hodge_max_prec then
            error Sprintf("Splitting-field Hodge failed up to relative precision %o.", hodge_prec);
          end if;
          hodge_prec +:= 5;
          if pl gt 0 then printf " Retrying splitting-field Hodge at precision %o.\n", hodge_prec; end if;
        elif hodge_method_eff ne "split" and hodge_fallback_split and
            (hodge_attempts ge 3 or hodge_prec ge hodge_max_prec) then
          if pl gt 0 then
            printf " %o Hodge failed after %o attempts up to precision %o; falling back to splitting-field Hodge.\n",
                   hodge_method_eff,hodge_attempts,hodge_prec;
          end if;
          hodge_using_split_fallback := true;
        elif hodge_prec ge hodge_max_prec then
          error Sprintf("Hodge computation failed up to relative precision %o. Rerun with hodge_split := true or hodge_fallback_split := true.", hodge_prec);
        else
          if pl gt 0 then printf " Hodge computation failed at relative precision %o; increasing precision.\n", hodge_prec; end if;
          hodge_prec +:= 5;
          if hodge_method_eff eq "hybrid" then
            hodge_hybrid_ambient_cache := precomputed_hodge_hybrid_ambient;
            hodge_hybrid_ambient_prec := hodge_hybrid_ambient_cache cmpeq 0
              select 0 else hodge_hybrid_ambient_cache`prec;
            hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
          elif hodge_method_eff eq "placewise" then
            hodge_placewise_ambient_cache := precomputed_hodge_ambient;
            hodge_placewise_ambient_prec := hodge_placewise_ambient_cache cmpeq 0
              select 0 else hodge_placewise_ambient_cache`prec;
          end if;
        end if;
      end try;
    until assigned betafil;
    end if;

    Nhodge := Ncorr + Min(0, hodge_loss);
    // Section 4.1 of the corrected Section 4, lambda-bound.
    // Hodge data are linear in Z, and Z - Z' lies in p^Ncorr*Lambda_Z (Z' passes
    // CHECK_Z; Lambda_Z is saturated). So they are correct to Ncorr+min(0,lambda)
    // digits, lambda = minimum valuation of the Hodge data of a basis of Lambda_Z.
    // This replaces the t-adic pole order hodge_loss as the loss estimate.
    if not hodge_restored then
      if not assigned hodge_lambda then
        hodge_lambda := Infinity();
        // Section 4.1, lambda-bound. QC_admissible_Z_basis hard-codes the
        // standard symplectic cup product and holomorphic forms first.
        if not cup_is_standard then error "NOT_CERTIFIED: lambda basis requires the standard symplectic cup product"; end if;
        if not &and[sympl_basis_change[i,j] eq (i eq j select 1 else 0) : i in [1..g], j in [1..2*g]] then
          error "NOT_CERTIFIED: lambda basis requires the holomorphic forms first";
        end if;
        try
          for E in QC_admissible_Z_basis(g) do
            okE := CheckNiceZ(E, g : verbose := false);
            assert okE;
            if hodge_method_eff eq "split" or hodge_using_split_fallback then
              etaE,betaE,gammaE := hodge_data_split(data,E,bpt: prec := hodge_prec);
            elif hodge_method_eff eq "hybrid" then
              etaE,betaE,gammaE,_,_,hodge_hybrid_solver_cache :=
                hodge_hybrid_data_from_ambient_cached_diagnostic(
                  hodge_hybrid_ambient_cache,E,hodge_hybrid_solver_cache:
                  validate := false, printlevel := 0);
            else
              etaE,betaE,gammaE := hodge_data_from_ambient(hodge_placewise_ambient_cache,E);
            end if;
            hodge_lambda := Min([hodge_lambda, minvalp(etaE,p), minvalp(betaE,p)] cat
              [Valuation(c,p) : c in &cat[Coefficients(a) : a in Eltseq(gammaE)] | c ne 0]);
          end for;
        catch e
          error Sprintf("NOT_CERTIFIED: lambda computation failed (%o); the pole-order Hodge loss is not a proof", e`Object);
        end try;
        printf "HODGE_LAMBDA lambda=%o pole_order_loss=%o basis_size=%o\n", hodge_lambda, hodge_loss, #QC_admissible_Z_basis(g);
      end if;
      Nhodge := Ncorr + Min(0, hodge_lambda);
    end if;
    if pl gt 0 then
      printf "QCI_CORRESPONDENCE_PRECISION working=%o correspondence=%o hodge_loss=%o hodge_certified=%o hodge_local_working=%o\n",
        N,Ncorr,hodge_loss,Nhodge,hodge_prec;
    end if;

    hodge_was_validated := hodge_restored and hodge_validate_this;
    if not hodge_restored and hodge_method_eff eq "hybrid" and
        assigned hodge_diag and not hodge_using_split_fallback then
      hodge_was_validated := hodge_validate_this;
    end if;
    Append(~prepared_hodge,<eta,betafil,gammafil,hodge_loss,hodge_prec,hodge_was_validated>);
    QC_write_checkpoint(checkpoint_prefix, Sprintf("hodge_corr%o", l),
      <eta,betafil,gammafil,hodge_loss,hodge_prec,hodge_was_validated>,pl);

    // Exact objects are checkpointed. Keep routine progress bounded and
    // reserve full coefficient dumps for the explicit debug print level.
    if pl gt 0 then
      printf "QCI_HODGE_SUMMARY corr=%o loss=%o precision=%o eta_min_v=%o beta_min_v=%o gamma_degree=%o\n",
        l,hodge_loss,hodge_prec,minvalp(eta,p),minvalp(betafil,p),
        Max([Degree(a):a in Eltseq(gammafil)]);
    end if;
    if pl gt 2 then
      printf " eta = %o.\n",eta;
      printf " beta_fil = %o.\n",betafil;
      printf " gamma_fil = %o.\n",gammafil;
    end if;

    Append(~valetas, minvalp(eta, p));
    Append(~valbetafils, minvalp(betafil, p));
    Append(~maxdeggammafils, Max([Degree(a) : a in Eltseq(gammafil)]));
    Append(~minvalgammafils, 
        Min([Min([0] cat [Valuation(c, p) : c in Coefficients(a)]) : a in Eltseq(gammafil)]));

    t2:= Cputime();
    print "Time for Hodge filtration for this correspondence: ", t2-t1;
    hodge_timing_notes := Sprintf(
      "method=%o,prec=%o,loss=%o,attempts=%o,validated=%o,restored=%o,split_fallback=%o,reuse_ambient=%o",
      hodge_method_eff,hodge_prec,hodge_loss,hodge_attempts,
      hodge_was_validated,hodge_restored,hodge_using_split_fallback,
      hodge_reuse_ambient);
    if hodge_method_eff eq "hybrid" and assigned hodge_diag and not hodge_using_split_fallback then
      hodge_timing_notes cat:= Sprintf(
        ",degx=%o,poleorder=%o,matrix_build=%o,cache_hits=%o,cache_misses=%o",
        hodge_diag`degx,hodge_diag`poleorder,hodge_diag`matrix_build_seconds,
        hodge_diag`solver_cache_hits,hodge_diag`solver_cache_misses);
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "hodge_filtration", l,
      t2-t1-hodge_ambient_seconds, p, N, g, hodge_timing_notes);

    V7PhaseSwitch(~v7phase,"frobenius_structures",Sprintf("mixed_extension_%o",l));
    // ==========================================================
    // ===                  FROBENIUS                      ===
    // ==========================================================
    
    t1 := Cputime();
    if pl gt 0 then printf  " Computing Frobenius structure for correspondence %o.\n", l; end if;
    frob_ambient_seconds := 0;
    frob_restored:=l le #precomputed_frobenius_structures and
      not (precomputed_frobenius_structures[l] cmpeq 0);
    if not frob_reuse_ambient then
      frob_ambient_cache := 0;
    end if;
    if not frob_restored and frob_ambient_cache cmpeq 0 then
      if pl gt 0 then print " Computing cached Frobenius ambient data."; end if;
      tfrobamb := Cputime();
      frob_ambient_cache := frob_struc_ambient(data,b0pt :
        frob_basis_images:=frob_basis_images_cache);
      if QC_checkpoint_enabled(checkpoint_prefix) then
        QC_write_checkpoint(checkpoint_prefix,"frob_basis_images",
          QC_frob_basis_images_checkpoint(data,
            frob_ambient_cache`frob_basis_images),pl);
      end if;
      frob_ambient_elapsed := Cputime()-tfrobamb;
      frob_ambient_seconds +:= frob_ambient_elapsed;
      if pl gt 0 then print "Time for cached Frobenius ambient data: ", frob_ambient_elapsed; end if;
      QCRecordTiming(timing_file, timing_label_eff, "frobenius_ambient", l,
        frob_ambient_elapsed, p, N, g,
        Sprintf("coleman_images_reused=%o",#frob_basis_images_cache ge 2*g));
    end if;
    if frob_restored then
      saved_frob:=precomputed_frobenius_structures[l];
      if #saved_frob lt 2 then
        error Sprintf("Precomputed Frobenius structure %o is malformed",l);
      end if;
      G:=saved_frob[1]; NG:=saved_frob[2];
      if not V8FrobeniusCompatible(G,data,Z,b0pt) then
        error Sprintf(
          "Precomputed Frobenius structure %o has incompatible dimensions",l);
      end if;
      frob_structure_seconds:=0;
      if pl gt 0 then
        printf " Restored Frobenius structure for correspondence %o from the supplied checkpoint.\n",l;
      end if;
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_structure_restore",l,0,p,N,g,Sprintf("NG=%o",NG));
    else
      tfrob_structure := Cputime();
      V8AttachFrobeniusFamily(~frob_ambient_cache,global_frobenius_algebra,height_algebra_validate:
        checkpoint_prefix:=QC_checkpoint_enabled(checkpoint_prefix) select checkpoint_prefix cat "_family_input" else "");
      V8ProjectFrobeniusFamily(~frob_ambient_cache,Z,~family_found,~family_value);
      if not family_found and frobenius_zf_method eq "packed" and frobenius_fused_method eq "auto" then
        V11PrepareScalarContraction(~frob_ambient_cache);
      end if;
      G, NG := frob_struc_from_ambient(frob_ambient_cache,Z,eta : N:=Nhodge,
        timing_file:=timing_file,timing_label:=timing_label_eff,
        timing_index:=l,printlevel:=pl,zf_method:=frobenius_zf_method,
        reduction_method:=frobenius_reduction_method,
        fused_method:=frobenius_fused_method,factored:=frobenius_factored,
        reuse_boundary:=frobenius_reuse_boundary);
      frob_structure_seconds := Cputime()-tfrob_structure;
      QCRecordTiming(timing_file,timing_label_eff,"frobenius_structure",l,
        frob_structure_seconds,p,N,g,Sprintf("Nhodge=%o",Nhodge));
    end if;
    Append(~prepared_frobenius,<G,NG>);
    QC_write_checkpoint(checkpoint_prefix, Sprintf("frob_structure_corr%o", l), <G, NG>, pl);
    active_point_indices:=is_final_correspondence select
      [1..numberofpoints] else Setseq(Seqset(ks));
    if pl gt 0 and not is_final_correspondence then
      printf " Auxiliary height correspondence %o: restricting Frobenius transport to %o rational-point disks.\n",
        l,#active_point_indices;
    end if;
    G_list := [*0:i in [1..numberofpoints]*];
      // evaluations of G at required Teichmueller points (0 elsewhere)
    tfrob_eval := Cputime();
    v7_G_evaluation_cache:=V8PrepareGEvaluation(G,r,v7_G_evaluation_cache);
    for i in active_point_indices do
      if is_bad(Qppoints[i],data) then
        G_list[i]:=0;
      else
        P  := teichpoints[i]; // P is the Teichmueller point in this disk
        pt := [IntegerRing()!c : c in xy_coordinates(P, data)]; // xy-coordinates of P
        V8EvaluateG(~v7_G_evaluation_cache,G,pt,~valueG);
        G_list[i]:=valueG; // P is finite good, so no precision loss. 
      end if;
    end for;
    frob_eval_seconds := Cputime()-tfrob_eval;
    printf "EFR7_G_EVALUATION hits=%o misses=%o cumulative=true\n",v7_G_evaluation_cache`hits,v7_G_evaluation_cache`misses;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_G_evaluation",l,
      frob_eval_seconds,p,N,g,Sprintf("points=%o,auxiliary=%o",
        #active_point_indices,not is_final_correspondence));
    Ncurrent := Min(Nhodge, NG);

    frob_transport_ambient_seconds := 0;
    frob_validation_seconds := 0;
    frob_base_ambient_seconds := 0;
    frob_base_validation_seconds := 0;
    tfrob_base_transport := Cputime();
    if frob_transport_method eq "cached" then
      if frob_base_transport_cache cmpeq 0 then
        tambient_local:=Cputime();
        frob_base_transport_cache:=parallel_transport_pair_ambient(
          bQ,b0,data:prec:=prec,N:=Nhodge);
        frob_base_ambient_seconds:=Cputime()-tambient_local;
        frob_transport_ambient_seconds +:= frob_base_ambient_seconds;
      end if;
      AlternativeAttachHeightPair(~frob_base_transport_cache,height_algebra,height_algebra_validate);
      PhiAZb_to_b0,Nptb0:=parallel_transport_from_ambient(
        frob_base_transport_cache,Z,eta:N:=Nhodge,
        contraction_method:=transport_contraction_method);
      if frob_validate then
        tvalidate_local:=Cputime();
        PhiAZb_to_b0_legacy,Nptb0_legacy:=parallel_transport(
          bQ,b0,Z,eta,data:prec:=prec,N:=Nhodge,
          contraction_method:="legacy");
        assert PhiAZb_to_b0 eq PhiAZb_to_b0_legacy;
        assert Nptb0 eq Nptb0_legacy;
        frob_base_validation_seconds:=Cputime()-tvalidate_local;
        frob_validation_seconds +:= frob_base_validation_seconds;
      end if;
    else
      PhiAZb_to_b0,Nptb0:=parallel_transport(
        bQ,b0,Z,eta,data:prec:=prec,N:=Nhodge,
        contraction_method:=transport_contraction_method);
    end if;
    frob_base_transport_seconds := Cputime()-tfrob_base_transport;
    if frob_transport_method eq "cached" then
      frob_base_transport_seconds -:= frob_base_ambient_seconds;
      frob_base_transport_seconds -:= frob_base_validation_seconds;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_base_transport",l,
      frob_base_transport_seconds,p,N,g,
      Sprintf("method=%o",frob_transport_method));
    for i := 1 to 2*g do
      PhiAZb_to_b0[2*g+2,i+1] := -PhiAZb_to_b0[2*g+2,i+1];
    end for;

    PhiAZb := [* 0 : i in [1..numberofpoints] *];
      // Frobenius on A_Z(b,P), with zero placeholders for disks not needed
      // by an auxiliary height-only correspondence.

    Ncurrent := Min(Ncurrent, Nptb0);
    Nfrob_equiv_iso := Ncurrent;
    minvalPhiAZbs := [0 : i in [1..numberofpoints]];
    frob_point_transport_seconds := 0;
    frob_equiv_iso_seconds := 0;
    frob_point_compose_seconds := 0;
    for i in active_point_indices do

      if G_list[i] eq 0 then
        PhiAZb[i] := 0;
      else 
        tlocal := Cputime();
        local_ambient_seconds:=0;
        if frob_transport_method eq "cached" then
          if frob_point_transport_cache[i] cmpeq 0 then
            tambient_local:=Cputime();
            frob_point_transport_cache[i]:=parallel_transport_pair_ambient(
              teichpoints[i],Qppoints[i],data:prec:=prec,N:=Nhodge);
            local_ambient_seconds:=Cputime()-tambient_local;
            frob_transport_ambient_seconds +:= local_ambient_seconds;
          end if;
          AlternativeAttachHeightPair(~frob_point_transport_cache[i],height_algebra,height_algebra_validate);
          pti,Npti:=parallel_transport_from_ambient(
            frob_point_transport_cache[i],Z,eta:N:=Nhodge,
            contraction_method:=transport_contraction_method);
        else
          pti,Npti:=parallel_transport(teichpoints[i],Qppoints[i],Z,eta,data:
            prec:=prec,N:=Nhodge,
            contraction_method:=transport_contraction_method);
        end if;
        frob_point_transport_seconds +:= Cputime()-tlocal;
        frob_point_transport_seconds -:= local_ambient_seconds;
        if frob_validate and frob_transport_method eq "cached" then
          tvalidate_local:=Cputime();
          pti_legacy,Npti_legacy:=parallel_transport(
            teichpoints[i],Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
            contraction_method:="legacy");
          assert pti eq pti_legacy;
          assert Npti eq Npti_legacy;
          frob_validation_seconds +:= Cputime()-tvalidate_local;
        end if;
        tlocal := Cputime();
        V8FrobeniusEquivariantIso(~v8_equiv_cache,G_list[i],data,Ncurrent,~isoi,~Nisoi);
        frob_equiv_iso_seconds +:= Cputime()-tlocal;
        if frob_validate then
          tvalidate_local:=Cputime();
          isoi_legacy,Nisoi_legacy:=frob_equiv_iso_legacy(
            G_list[i],data,Ncurrent);
          assert isoi eq isoi_legacy;
          assert Nisoi eq Nisoi_legacy;
          frob_validation_seconds +:= Cputime()-tvalidate_local;
        end if;
        tlocal := Cputime();
        MNi := Npti lt Nisoi select Parent(pti) else Parent(isoi);
        PhiAZb[i] := MNi!(pti*PhiAZb_to_b0*isoi);
        Nfrob_equiv_iso := Min(Nfrob_equiv_iso, minprec(PhiAZb[i]));
        minvalPhiAZbs[i] := minval(PhiAZb[i]);
        frob_point_compose_seconds +:= Cputime()-tlocal;
      end if;
    end for;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_point_transport",l,
      frob_point_transport_seconds,p,N,g,
      Sprintf("method=%o,points=%o",frob_transport_method,
        #active_point_indices));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_equiv_iso",l,
      frob_equiv_iso_seconds,p,N,g,Sprintf("points=%o",
        #active_point_indices));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_point_compose",l,
      frob_point_compose_seconds,p,N,g,Sprintf("points=%o",
        #active_point_indices));
    Ncurrent := Nfrob_equiv_iso;
    if is_final_correspondence then
      Append(~c1s,Min([minvalPhiAZbs[i]:i in active_point_indices]));
    end if;

    PhiAZb_to_z := [* 0 : i in [1..numberofpoints] *];
      // Only final QC correspondences need local power-series transports.
    tfrob_to_z := Cputime();
    frob_to_z_ambient_seconds:=0;
    frob_to_z_validation_seconds:=0;
    for i in (is_final_correspondence select active_point_indices else []) do
      if G_list[i] eq 0 then
        PhiAZb_to_z[i]:=0;
      elif frob_transport_method eq "cached" then
        if frob_to_z_transport_cache[i] cmpeq 0 then
          tambient_local:=Cputime();
          frob_to_z_transport_cache[i]:=transport_series_ambient(
            Qppoints[i],data:prec:=prec,N:=Nhodge);
          local_to_z_ambient_seconds:=Cputime()-tambient_local;
          frob_to_z_ambient_seconds +:= local_to_z_ambient_seconds;
          frob_transport_ambient_seconds +:= local_to_z_ambient_seconds;
        end if;
        AlternativeAttachHeightSeries(~frob_to_z_transport_cache[i],height_algebra,height_algebra_validate);
        PhiAZb_to_z_local,xt_cached,bt_cached:=
          parallel_transport_to_z_from_ambient(
            frob_to_z_transport_cache[i],Z,eta:
            contraction_method:=transport_contraction_method);
        PhiAZb_to_z[i]:=PhiAZb_to_z_local*PhiAZb[i];
        if frob_validate then
          tvalidate_local:=Cputime();
          PhiAZb_to_z_legacy,xt_legacy,bt_legacy:=parallel_transport_to_z(
            Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
            contraction_method:="legacy");
          assert PhiAZb_to_z_local eq PhiAZb_to_z_legacy;
          assert xt_cached eq xt_legacy;
          assert bt_cached eq bt_legacy;
          local_to_z_validation_seconds:=Cputime()-tvalidate_local;
          frob_to_z_validation_seconds +:= local_to_z_validation_seconds;
          frob_validation_seconds +:= local_to_z_validation_seconds;
        end if;
      else
        PhiAZb_to_z[i]:=parallel_transport_to_z(
          Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
          contraction_method:=transport_contraction_method)*PhiAZb[i];
      end if;
    end for;
    frob_to_z_seconds := Cputime()-tfrob_to_z;
    if frob_transport_method eq "cached" then
      frob_to_z_seconds -:= frob_to_z_ambient_seconds;
      frob_to_z_seconds -:= frob_to_z_validation_seconds;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_to_z",l,
      frob_to_z_seconds,p,N,g,
      Sprintf("method=%o,points=%o",frob_transport_method,
        is_final_correspondence select #active_point_indices else 0));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_ambient",l,
      frob_transport_ambient_seconds,p,N,g,
      Sprintf("method=%o",frob_transport_method));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_validation",l,
      frob_validation_seconds,p,N,g,
      Sprintf("enabled=%o",frob_validate));
    if l eq 1 and not transport_ambient_restored then
      if QC_checkpoint_enabled(checkpoint_prefix) then
        transport_ambient_write_checkpoint(
          checkpoint_prefix cat "_transport_ambient_lean",
          frob_base_transport_cache,frob_point_transport_cache,
          frob_to_z_transport_cache,pl);
      end if;
    end if;
    if frob_validate and frob_transport_method eq "cached" then
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_exact_comparison",l,0,p,N,g,
        "cached_vs_legacy=passed,transport=true,equiv_iso=true");
    end if;
    t2 := Cputime();
    print "Time for Frobenius: ", t2-t1;
    QCRecordTiming(timing_file, timing_label_eff, "frobenius", l,
      t2-t1-frob_ambient_seconds-frob_validation_seconds, p, N, g,
      Sprintf("Nhodge=%o,Ncurrent=%o,transport_method=%o,reuse_ambient=%o",
        Nhodge,Ncurrent,frob_transport_method,frob_reuse_ambient));

    t1 := Cputime();
    gammafil_listb_to_z := [* 0 : k in [1..numberofpoints] *]; // evaluations of gammafil at local coordinates for all points 
    if is_final_correspondence then
      if pl gt 2 then printf  "Computing expansions of the filtration-respecting function gamma_fil.\n"; end if;
      for i in active_point_indices do
        if G_list[i] ne 0 then
          gammafil_listb_to_z[i] := expand_algebraic_function(
            Qppoints[i],gammafil,data,Nhodge,prec);
        end if;
      end for;
    end if;
    // ord_p(gamma_Fil) must bound the coefficients of the expansions on the
    // disks; take the minimum with the expansions actually computed.
    if is_final_correspondence then
      gamma_expansion_val := Min([Infinity()] cat [QC_min_coeff_valuation(gammafil_listb_to_z[i],p) :
        i in active_point_indices | G_list[i] ne 0]);
      if gamma_expansion_val lt minvalgammafils[l] then
        printf " ord_p(gamma_Fil) from expansions (%o) is below the rational-function bound (%o); using the expansions.\n", gamma_expansion_val, minvalgammafils[l];
        minvalgammafils[l] := gamma_expansion_val;
      end if;
    end if;
    t2:= Cputime();

    print "time for expansions: ", t2-t1;
    QCRecordTiming(timing_file,timing_label_eff,"gamma_expansions",l,
      t2-t1,p,N,g,Sprintf("auxiliary=%o",not is_final_correspondence));

    // ==========================================================
    // ===                  HEIGHTS                        ===
    // ==========================================================

    V7PhaseSwitch(~v7phase,"height_calculations",Sprintf("heights_%o",l));
    theights := Cputime();
    height_transport_seconds:=0;
    height_transport_ambient_seconds:=0;
    height_transport_validation_seconds:=0;
    height_transport_shared_series:=0;

    minvalchangebasis := 0;
    print "Ncurrent = ", Ncurrent;
    if #height_coeffs eq 0 or not use_log_basis then // Compute heights of auxiliary points.

      if IsZero(E1P) then
        E1_candidates:=[];
        cyclic_found:=false;
        if height_pairing_basis_method ne "equivariant" then
          // Collect every available point logarithm, then search individual
          // vectors and deterministic small combinations for a cyclic Tq
          // generator.  A valid combination defines the same Lie-algebra
          // basis without requiring one rational point to be cyclic itself.
          for i := 1 to #good_affine_rat_pts_xy_no_bpt do
            Qpti := i lt global_base_point_index select good_Qpoints[i]
                                else good_Qpoints[i+1];
            theight_transport_local:=Cputime();
            local_height_ambient_seconds:=0;
            if frob_transport_method eq "cached" then
              if height_point_transport_cache[i] cmpeq 0 then
                tambient_local:=Cputime();
                if not (frob_to_z_transport_cache[ks[i]] cmpeq 0) then
                  height_point_transport_cache[i]:=
                    parallel_transport_pair_from_series(
                      frob_to_z_transport_cache[ks[i]],Qpti,data);
                  height_transport_shared_series +:= 1;
                else
                  height_point_transport_cache[i]:=parallel_transport_pair_ambient(
                    Qppoints[ks[i]],Qpti,data:prec:=prec,N:=Nhodge);
                end if;
                local_height_ambient_seconds:=Cputime()-tambient_local;
                height_transport_ambient_seconds +:= local_height_ambient_seconds;
              end if;
              AlternativeAttachHeightPair(~height_point_transport_cache[i],height_algebra,height_algebra_validate);
              pti,Npti:=parallel_transport_from_ambient(
                height_point_transport_cache[i],Z,eta:N:=Nhodge,
                contraction_method:=transport_contraction_method);
            else
              pti,Npti:=parallel_transport(
                Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
                contraction_method:=transport_contraction_method);
            end if;
            height_transport_seconds +:= Cputime()-theight_transport_local-
              local_height_ambient_seconds;
            if frob_validate and frob_transport_method eq "cached" then
              tvalidate_local:=Cputime();
              pti_legacy,Npti_legacy:=parallel_transport(
                Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
                contraction_method:="legacy");
              assert pti eq pti_legacy;
              assert Npti eq Npti_legacy;
              height_transport_validation_seconds +:=Cputime()-tvalidate_local;
            end if;
            MNi:=Npti lt Precision(BaseRing(PhiAZb[ks[i]]))
              select Parent(pti) else Parent(PhiAZb[ks[i]]);
            PhiP:=MNi!(pti*PhiAZb[ks[i]]);
            E1Pi:=Vector(BaseRing(PhiP),g,
              [PhiP[j+1,1]:j in [1..g]]);
            Append(~E1_candidates,E1Pi);
          end for;
          cyclic_source:="point_logarithms";
          cyclic_found,E1P,basisH0star,min_val_det_i,cyclic_coeffs,
            cyclic_precision:=QC_cyclic_basis_from_vectors(
              E1_candidates,Tq_small,Minimum(Ncurrent,Ncorr):printlevel:=pl);
          if not cyclic_found then
            // A point logarithm is convenient, not essential.  Try the
            // coordinate vectors of the ambient Hecke module next.
            if pl gt 0 then
              printf " Point-logarithm cyclic search failed at precision %o; trying an ambient Hecke-module generator.\n",
                cyclic_precision;
            end if;
            ambient_space:=VectorSpace(pAdicField(p,Ncurrent),g);
            ambient_candidates:=Basis(ambient_space);
            cyclic_source:="ambient_coordinates";
            cyclic_found,E1P,basisH0star,min_val_det_i,cyclic_coeffs,
              cyclic_precision:=QC_cyclic_basis_from_vectors(
                ambient_candidates,Tq_small,Minimum(Ncurrent,Ncorr):
                coefficient_bound:=2,printlevel:=pl);
          end if;
          print "Best cyclic-basis determinant valuation = ",min_val_det_i;
        end if;

        if cyclic_found then
          height_pairing_basis_mode:="cyclic";
        elif height_pairing_basis_method eq "cyclic" then
          error Sprintf(
            "No cyclic basis for H^0(Omega^1)^* was known below precision %o from either %o rational-point logarithms or the tested ambient Hecke-module generators",
            cyclic_precision,#E1_candidates);
        else
          // The cyclic power basis can have a large p-adic index even when
          // the underlying equivariant pairing space is perfectly integral.
          // Construct that space directly and p-saturate its exact lattice.
          tsaturated_basis:=Cputime();
          equivariant_bilinear_basis,equivariant_flat_rows:=
            QC_saturated_equivariant_bilinear_basis(
              Tq_small,p:printlevel:=pl);
          height_pairing_basis_mode:="equivariant";
          E1P:=1; // marks the correspondence-independent basis as initialized
          QC_write_checkpoint(checkpoint_prefix,
            "equivariant_bilinear_basis",
            <equivariant_bilinear_basis,equivariant_flat_rows>,pl);
          QCRecordTiming(timing_file,timing_label_eff,
            "height_pairing_equivariant_basis",l,
            Cputime()-tsaturated_basis,p,N,g,
            Sprintf("mod_%o_rank=%o",p,
              Rank(ChangeRing(equivariant_flat_rows,FiniteField(p)))));
        end if;
      end if; // IsZero(E1P)

      if height_pairing_basis_mode eq "cyclic" then
        changebasis:=Matrix(basisH0star)^(-1);
        // Inversion bound (I): cap the entries at nB+2*vB.
        if Type(BaseRing(changebasis)) eq FldPad then
          nB:=minprec(Matrix(basisH0star)); vB:=minval(changebasis);
          if nB+vB le 0 then error "CHANGEBASIS_PRECISION: inverse not certified"; end if;
          changebasis:=Matrix(BaseRing(changebasis),g,g,[c+O((BaseRing(changebasis)!p)^(Integers()!(nB+2*vB))):c in Eltseq(changebasis)]);
        end if;
        minvalchangebasis:=minval(changebasis);
        if pl gt 0 then
          if cyclic_source eq "point_logarithms" then
            printf " Using cyclic logarithm coefficients %o on non-base points %o; change-basis minimum valuation=%o.\n",
              cyclic_coeffs,good_affine_rat_pts_xy_no_bpt,minvalchangebasis;
          else
            printf " Using cyclic ambient-coordinate coefficients %o; change-basis minimum valuation=%o.\n",
              cyclic_coeffs,minvalchangebasis;
          end if;
        end if;
      else
        // Full rank modulo p certifies that this integral basis introduces
        // no p-adic precision loss in the global bilinear pairings.
        minvalchangebasis:=0;
        if pl gt 0 then
          printf " Using integral equivariant pairings; dimension=%o minimum_valuation=%o finite_precision_kernel=%o.\n",
            height_dimension,minvalchangebasis,generic_pairing;
        end if;
      end if;

    end if; //#height_coeffs eq 0 or not use_log_basis then 

    // heights contains the list of heights of auxiliary points
    if #height_coeffs eq 0 then // Compute heights of auxiliary points.
      if generic_pairing or #heights lt g then
        correspondence_pairing_rows:=[* *];
        for i in [1..#ks] do
          // Blind controls and incidental points in the seed x-fibres never
          // supply a tensor, local height, RHS, or pointwise height check.
          if height_pairing_training_only and
              good_affine_rat_pts_xy_no_bpt[i] notin height_pairing_training_points then
            continue;
          end if;
          Qpti := i lt global_base_point_index select good_Qpoints[i]
                      else good_Qpoints[i+1];

          theight_transport_local:=Cputime();
          local_height_ambient_seconds:=0;
          if frob_transport_method eq "cached" then
            if height_point_transport_cache[i] cmpeq 0 then
              tambient_local:=Cputime();
              if not (frob_to_z_transport_cache[ks[i]] cmpeq 0) then
                height_point_transport_cache[i]:=
                  parallel_transport_pair_from_series(
                    frob_to_z_transport_cache[ks[i]],Qpti,data);
                height_transport_shared_series +:= 1;
              else
                height_point_transport_cache[i]:=parallel_transport_pair_ambient(
                  Qppoints[ks[i]],Qpti,data:prec:=prec,N:=Nhodge);
              end if;
              local_height_ambient_seconds:=Cputime()-tambient_local;
              height_transport_ambient_seconds +:= local_height_ambient_seconds;
            end if;
            AlternativeAttachHeightPair(~height_point_transport_cache[i],height_algebra,height_algebra_validate);
            pti,Npti:=parallel_transport_from_ambient(
              height_point_transport_cache[i],Z,eta:N:=Nhodge,
              contraction_method:=transport_contraction_method);
          else
            pti,Npti:=parallel_transport(
              Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
              contraction_method:=transport_contraction_method);
          end if;
          height_transport_seconds +:= Cputime()-theight_transport_local-
            local_height_ambient_seconds;
          if frob_validate and frob_transport_method eq "cached" then
            tvalidate_local:=Cputime();
            pti_legacy,Npti_legacy:=parallel_transport(
              Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
              contraction_method:="legacy");
            assert pti eq pti_legacy;
            assert Npti eq Npti_legacy;
            height_transport_validation_seconds +:= Cputime()-tvalidate_local;
          end if;
          MNi := Npti lt Precision(BaseRing(PhiAZb[ks[i]])) select Parent(pti) else Parent(PhiAZb[ks[i]]);
          PhiP := MNi!(pti*PhiAZb[ks[i]]);
          E1Pi := Vector(BaseRing(PhiP),g,[PhiP[j+1,1] : j in [1..g]]);
          Phii := MNi!(pti*PhiAZb[ks[i]]);
          Ni := Min([Ncurrent, Precision(BaseRing(Phii)), minprec(Phii)]);
          if generic_pairing then
            e1,e2:=QC_height_pairing_raw(Phii,betafil,g);
            E1_E2_P,Ni:=QC_height_pairing_tensor(e1,e2,pairing_space,Ni);
          elif height_pairing_basis_mode eq "equivariant" then
            E1_E2_P:=QC_E1_tensor_E2_equivariant(
              Phii,betafil,equivariant_bilinear_basis,data);
          else
            Qpi := pAdicField(p, Ni);
            Qpix := PolynomialRing(Qpi);
            Qp_ext := quo< Qpix | Qpix!char_poly_Tq>;
            E1_E2_P:=E1_tensor_E2(
              Phii,betafil,changebasis,data,Qp_ext);
          end if;
          NE1E2P := Min(Ni,minprec(E1_E2_P));
          if generic_pairing then
            gammafilP:=evalf0(ChangeRing(gammafil,LaurentSeriesRing(BaseRing(gammafil))),Qpti,data);
            V8Height(~v8_height_cache,<"point",i>,Phii,betafil,gammafilP,eqsplit,data,~height_P);
            // Preserve the uncorrected observation for independent normalization
            // audits; never infer this correction by forcing holdouts to vanish.
            raw_local_height:=height_P;
            away_height:=Parent(height_P)!0;
            if not (away_height_function cmpeq 0) then
              away_height:=away_height_function(l,good_affine_rat_pts_xy_no_bpt[i]);
              assert Type(away_height) eq FldPadElt and Prime(Parent(away_height)) eq p;
              height_P+:=away_height;
            end if;
            if QC_checkpoint_enabled(checkpoint_prefix) then
              af:=Open(checkpoint_prefix cat "_away_height_observations.tsv","a");
              fprintf af,"%o\t%o\t%o\t%o\t%o\t%o\t%o\n",l,
                good_affine_rat_pts_xy_no_bpt[i,1],good_affine_rat_pts_xy_no_bpt[i,2],
                Rationals()!raw_local_height,AbsolutePrecision(raw_local_height),
                Rationals()!away_height,AbsolutePrecision(away_height);
              delete af;
            end if;
            Append(~correspondence_pairing_rows,<l,good_affine_rat_pts_xy_no_bpt[i],
              e1,e2,height_P,Integers()!Minimum(Ni,AbsolutePrecision(height_P)),E1_E2_P>);
          else
          NLA := Integers()!Min(Precision(BaseRing(E1_E2_subspace)), NE1E2P);
          // p^NLA is the precision for the linear algebra computation.
          new_super_space := VectorSpace(pAdicField(p, NLA), g);
          old_basis := ChangeUniverse(Basis(E1_E2_subspace), new_super_space); 
          new_E1_E2_subspace := sub<new_super_space | old_basis cat [new_super_space!Eltseq(E1_E2_P)]>;
          if Dimension(new_E1_E2_subspace) gt Dimension(E1_E2_subspace) then
            E1_E2_subspace := new_E1_E2_subspace; 
            if pl gt 1 then printf " Using point %o at correspondence %o to fit the height pairing.\n", good_affine_rat_pts_xy_no_bpt[i],l; end if;

            gammafilP := evalf0(ChangeRing(gammafil,LaurentSeriesRing(BaseRing(gammafil))),Qpti,data);
            V8Height(~v8_height_cache,<"point",i>,Phii,betafil,gammafilP,eqsplit,data,~height_P);
            NhtP := AbsolutePrecision(height_P); 
            Append(~heights, height_P); // height of A_Z(b, P)
            Append(~E1_E2_Ps, E1_E2_P);
            Nhts := Min(Nhts, NhtP);
            NE1E2Ps := Min(NE1E2Ps, NE1E2P);
          end if;
          end if; // legacy rank selection
          if not generic_pairing and #heights eq g then break;end if;
        end for;
        if generic_pairing then
          pairing_rows cat:=correspondence_pairing_rows;
          if QC_checkpoint_enabled(checkpoint_prefix) then
            QC_height_pairing_export_points(checkpoint_prefix,l,correspondence_pairing_rows);
          end if;
        end if;
      end if; // #heights lt g 
    end if; // #height_coeffs eq 0
    if is_final_correspondence then
      final_series_cap:=Ncurrent;
      local_height_list := [*0 : k in [1..numberofpoints]*];
      E1_E2_list := [*0 : k in [1..numberofpoints]*];
      E1_list := [*0 : k in [1..numberofpoints]*];
      E2_list := [*0 : k in [1..numberofpoints]*];
      for k in active_point_indices do
        if G_list[k] ne 0 then

          v4_height_disk:=coho_profile_start(Sprintf("v4_height_correspondence_%o_disk_%o",l,k),pl gt 0);
          V8Height(~v8_height_cache,<"disk",k>,PhiAZb_to_z[k],betafil,
            gammafil_listb_to_z[k],eqsplit,data,~height_value);
          local_height_list[k]:=height_value;
          if use_log_basis then 
            E1_list[k] := [PhiAZb_to_z[k,j,1] : j in [2..g+1]];
            E2_list[k] := [PhiAZb_to_z[k,2*g+2,g+1+j] - betafil[j] : j in [1..g]]; 
          elif generic_pairing then
            ea,eb:=QC_height_pairing_raw(PhiAZb_to_z[k],betafil,g);
            capped_tensor,jetcap:=QC_height_pairing_tensor(ea,eb,pairing_space,Ncurrent);
            E1_E2_list[k]:=capped_tensor;
            final_series_cap:=Minimum(final_series_cap,jetcap);
          elif height_pairing_basis_mode eq "equivariant" then
            E1_E2_list[k]:=QC_E1_tensor_E2_equivariant(
              PhiAZb_to_z[k],betafil,equivariant_bilinear_basis,data);
          else 
            E1_E2_list[k] := E1_tensor_E2(PhiAZb_to_z[k],betafil,
              changebasis,data,Salpha);
          end if;
          coho_profile_end(Sprintf("v4_height_correspondence_%o_disk_%o",l,k),v4_height_disk,pl gt 0);
        end if;
      end for;

      Append(~local_height_lists, local_height_list);
      Append(~E1_E2_lists, E1_E2_list);
      Append(~E1_lists, E1_list);
      Append(~E2_lists, E2_list);
      Append(~final_good_disk_masks,
        [G_list[k] ne 0 : k in [1..numberofpoints]]);
      Append(~Nexpansions, final_series_cap);
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"height_point_transport",l,
      height_transport_seconds,p,N,g,Sprintf("method=%o",frob_transport_method));
    QCRecordTiming(timing_file,timing_label_eff,"height_transport_ambient",l,
      height_transport_ambient_seconds,p,N,g,
      Sprintf("method=%o,shared_frobenius_series=%o",
        frob_transport_method,height_transport_shared_series));
    QCRecordTiming(timing_file,timing_label_eff,"height_transport_validation",l,
      height_transport_validation_seconds,p,N,g,Sprintf("enabled=%o",frob_validate));
    if frob_validate and frob_transport_method eq "cached" then
      QCRecordTiming(timing_file,timing_label_eff,
        "height_transport_exact_comparison",l,0,p,N,g,
        "cached_vs_legacy=passed");
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "heights_and_local_series", l,
      Cputime()-theights-height_transport_validation_seconds, p, N, g,
      Sprintf("Ncurrent=%o,transport_method=%o,auxiliary=%o,%o=%o",
        Ncurrent,frob_transport_method,not is_final_correspondence,
        generic_pairing select "height_equations" else "height_rank",
        generic_pairing select #pairing_rows else (#height_coeffs eq 0 select #heights else g)));

    processed_height_correspondences:=l;
    if generic_pairing then
      // Reserve complete rational points across every correspondence. The
      // existing exact rank and p-adic precision certificates are unchanged.
      reserved_point_rows:=[i:i in [1..#pairing_rows]|
        pairing_rows[i][2] in height_pairing_holdout_points or
        (#height_pairing_training_points gt 0 and
         pairing_rows[i][2] notin height_pairing_training_points)];
      reserved_fit_rows:=Sort(Setseq(Seqset(height_pairing_holdout_rows cat reserved_point_rows)));
      QC_write_checkpoint(checkpoint_prefix,"height_rows",pairing_rows,pl);
      if #height_pairing_training_points eq 0 then
        current_height_fit,chosen_training_points:=QC_height_minimal_point_fit(
          pairing_rows,height_dimension,p,height_pairing_max_points,reserved_fit_rows);
      else
        current_height_fit:=QC_height_pairing_fit(pairing_rows,height_dimension,p:
          reserved_rows:=reserved_fit_rows);
        chosen_training_points:=height_pairing_training_points;
      end if;
      print "EFR7_TRAINING_POINTS",chosen_training_points;
      if pl gt 0 then
        printf " Height fitting: certified rank %o of %o, observations=%o, after correspondence %o.\n",
          current_height_fit`rank,height_dimension,#pairing_rows,l;
      end if;
      if pl gt 0 then
        printf "HEIGHT_PAIRING_PRECISION_BUDGET corr=%o rank=%o dimension=%o row_cap=%o tensor_scale=%o coefficient_absolute=%o required=%o condition_score=%o\n",
          l,current_height_fit`rank,height_dimension,current_height_fit`cap,
          current_height_fit`scale,QCHP_minprec(Eltseq(current_height_fit`coefficients)),
          requested_fit_precision,QC_height_fit_condition_score(current_height_fit);
      end if;
      if l ge number_of_correspondences and QC_height_pairing_ready(
          current_height_fit,#pairing_rows,height_pairing_min_heldout) and
          QCHP_minprec(Eltseq(current_height_fit`coefficients)) ge requested_fit_precision then
        break;
      end if;
    end if;
    if not generic_pairing and #height_coeffs eq 0 and #heights eq g and
        l ge number_of_correspondences then
      if pl gt 0 then
        printf " Height fitting reached rank %o after %o correspondences; skipping the remaining auxiliary correspondences.\n",
          g,l;
      end if;
      break;
    end if;

  end for; // l := 1 to height_correspondence_limit

  if not generic_pairing and #height_coeffs eq 0 and #heights lt g then
    error Sprintf(
      "Height fitting reached rank %o of %o after %o correspondences (limit %o); supply more auxiliary correspondences or independent height data",
      #heights,g,processed_height_correspondences,
      height_correspondence_limit);
  end if;

  theightcoeffs := Cputime();
  if generic_pairing then
    // A requested whole-point check must actually have observations; missing
    // points must never silently count as successful independent checks.
    for P in height_pairing_training_points cat height_pairing_holdout_points do
      assert exists{row:row in pairing_rows|row[2] eq P};
    end for;
    used_points:=Seqset([pairing_rows[i][2]:i in current_height_fit`selected]);
    unused_points:=Seqset([row[2]:row in pairing_rows]) diff used_points;
    assert #used_points le height_pairing_max_points;
    printf "EFR7_FITTING_SUMMARY points=%o reserved_points=%o rank=%o correspondences=%o\n",
      #used_points,#unused_points,current_height_fit`rank,processed_height_correspondences;
    QC_write_checkpoint(checkpoint_prefix,"height_point_partition",
      <Setseq(used_points),Setseq(unused_points),current_height_fit`selected>,pl);
    print "HEIGHT_WHOLE_POINT_HOLDOUTS",height_pairing_holdout_points;
    height_coeffs:=QC_height_pairing_finish(pairing_rows,current_height_fit:
      min_precision:=height_pairing_min_precision,min_heldout:=height_pairing_min_heldout,
      prefix:=checkpoint_prefix,printlevel:=pl);
  elif #height_coeffs eq 0 then
    // Write the height pairing as a linear combination of the basis of symmetric bilinear
    // pairings dual to the E1_E2-basis of the auxiliary points. 
    E1_E2_Ps_matrix := Matrix(pAdicField(p, NE1E2Ps), [[abs_coerce(pAdicField(p, NE1E2Ps), x, NE1E2Ps) : x in Eltseq(E1_E2)] : E1_E2 in E1_E2_Ps]);
    mat := E1_E2_Ps_matrix^(-1) ;
    matprec := minprec(mat);
    Qpht := pAdicField(p, Min([matprec, NE1E2Ps, Nhts]));
    heights_vector := Matrix(Qpht, g,1, [ht : ht in heights]);
    height_coeffs := ChangeRing(mat, Qpht)*heights_vector;
    // Inversion bound (I'): the matrix is known to NE1E2Ps digits, the heights to Nhts.
    vmat := minval(mat);
    if NE1E2Ps+vmat le 0 then error "HEIGHT_COEFFICIENT_PRECISION: inverse not certified"; end if;
    capht := Integers()!Min(Nhts+vmat, NE1E2Ps+2*vmat+minval(heights_vector));
    for i in [1..g] do height_coeffs[i,1] := height_coeffs[i,1]+O((Qpht!p)^capht); end for;
    // so the global height is of the form sum_i height_coeff[i]*Psi[i], where 
    // Psi[1],...,Psi[g] is the dual basis to E1_E2(P1),...,E1_E2(Pg)
  end if;
  Nhtcoeffs := minprec(height_coeffs); // Precision of height_coeffs
  c3 := minval(height_coeffs);
  min_root_prec := N;  // smallest precision of roots of QC function
  QCRecordTiming(timing_file, timing_label_eff, "height_coefficients", 0, Cputime()-theightcoeffs, p, N, g, Sprintf("Nhtcoeffs=%o", Nhtcoeffs));


  if height_preparation_only then
    assert generic_pairing;
    if QCHP_minprec(Eltseq(height_coeffs)) lt requested_fit_precision then
      error "HEIGHT_FIT_TARGET_UNMET";
    end if;
    receipt:=<data,prepared_hodge,prepared_frobenius,eqsplit,
      chosen_training_points,processed_height_correspondences,height_coeffs,
      height_dimension,pairing_space`precision,pairing_rows,prepared_cpm>;
    V7PhaseEnd(v7phase);V7PhaseEnd(v7total);
    return receipt,false,[],data,[* *],[* *];
  end if;

  // V4: final correspondences share the same local coordinates and basis.
  // Cache only in this scope, after all earlier precision/data adjustments.
  root_coordinate_cache:=AssociativeArray();
  root_W0inv,root_transition_unused:=efr_cached_order_matrices(data);
  // Find expansion of the quadratic Chabauty function

  for k := 1 to number_of_correspondences do

    V7PhaseSwitch(~v7phase,"disk_computations",Sprintf("qc_roots_%o",k));
    tqcfunc := Cputime();
    F_list := [**];
    for l := 1 to numberofpoints do
      if not final_good_disk_masks[k,l] then
        F_list[l] := 0;
      else
        if use_log_basis then
          global_height := 0;
          E1 := E1_lists[k,l]; E2 := E2_lists[k,l];
          for i := 1 to g do
            for j := i to g do
              global_height +:= -1/2*height_coeffs[i,j]*(E1[i]*E2[j] + E1[j]*E2[i]);
            end for;        
          end for;        

        else
          global_height := &+[height_coeffs[j,1]*Eltseq(E1_E2_lists[k,l])[j] : j in [1..height_dimension]];
        end if;
        F_list[l] := global_height - local_height_lists[k,l];
      end if;

    end for; // l := 1 to numberofpoints 
    if pl gt 2 then
      printf " Power series expansions of the quadratic Chabauty functions at correspondence %o in all good affine disks, capped at precision %o\n", k, 3;  
      for i := 1 to #F_list do
        if F_list[i] ne 0 then 
        printf " disk %o\n expansion: %o \n\n", [Fp!(Qppoints[i]`x), Fp!(Qppoints[i]`b[2])], ChangePrecision(F_list[i], 3);
        end if;
      end for;
    end if; 
	 
    Append(~F_lists, F_list);

    if k eq qc_series_sample_correspondence then
      sample_disk_index := qc_series_sample_disk;
      if sample_disk_index eq 0 then
        sample_candidates := [i : i in [1..#F_list] | F_list[i] ne 0];
        if #sample_candidates gt 0 then
          sample_disk_index := sample_candidates[1];
        end if;
      end if;
      if sample_disk_index ge 1 and sample_disk_index le #F_list and
          F_list[sample_disk_index] ne 0 then
        sample_series := ChangePrecision(F_list[sample_disk_index],
          qc_series_sample_precision);
        sample_residue := [Fp!(Qppoints[sample_disk_index]`x),
          Fp!(Qppoints[sample_disk_index]`b[2])];
        sample_xt,sample_bt,sample_local_index := local_coord(
          Qppoints[sample_disk_index],prec,data);
        printf "\nQC SERIES SAMPLE: correspondence=%o disk=%o residue=%o local_coordinate_index=%o precision=%o\n%o\n",
          k,sample_disk_index,sample_residue,sample_local_index,
          qc_series_sample_precision,sample_series;
        if Type(qc_series_sample_file) eq MonStgElt and
            #qc_series_sample_file gt 0 then
          Fsample := Open(qc_series_sample_file,"w");
          fprintf Fsample,"correspondence\t%o\n",k;
          fprintf Fsample,"disk_index\t%o\n",sample_disk_index;
          fprintf Fsample,"residue\t%o\n",sample_residue;
          fprintf Fsample,"local_coordinate_index\t%o\n",sample_local_index;
          fprintf Fsample,"precision\t%o\n",qc_series_sample_precision;
          fprintf Fsample,"series\t%o\n",sample_series;
          delete Fsample;
        end if;
      elif pl gt 0 then
        printf " WARNING: requested QC-series sample has no nonzero disk to print.\n";
      end if;
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "qc_function_series", k, Cputime()-tqcfunc, p, N, g, "");

    c2 := Min([0, valbetafils[k], minvaleqsplit, valbetafils[k]+ minvaleqsplit]); 
     
    i0 := 0;
    i0_threshold := Min([valetas[k], valbetafils[k]/2, (minvalgammafils[k]-c2)/2]);
    repeat 
      i0 +:= 1;
    until -flog(p,i0) le i0_threshold;

    // The global height is h = E1*Q*E2^T with E1 = alpha_phi, E2 = beta_phi - beta_Fil.
    // On a disk E1 = A(t)+a0, E2 = B(t)+b0-beta_Fil with t^i-coefficients of
    // A, B of valuation >= -floor(log_p i) and a0, b0 of valuation >= c1, so
    // ord(h_i) >= -2 floor(log_p i) + min(c1+v_Q, v_Qbeta) for i >= 1, where
    // v_Qbeta = minval(Q*beta_Fil^T): the beta_Fil term is not covered by c1.
    betafil_k := prepared_hodge[k][2];
    Qh := 0;
    // Splitting paragraph of Section 4.4: the pairings Psi_i must have p-integral coordinates.
    if generic_pairing then
      if Min([Infinity()] cat [minvalp(B,p) : B in pairing_space`basis]) lt 0 then error "NOT_CERTIFIED: height pairing basis is not p-integral"; end if;
    elif (not use_log_basis) and height_pairing_basis_mode eq "equivariant" then
      if Min([Infinity()] cat [minvalp(B,p) : B in equivariant_bilinear_basis]) lt 0 then error "NOT_CERTIFIED: equivariant pairing basis is not p-integral"; end if;
    end if;
    if use_log_basis and #height_coeffs gt 0 then
      Kh := Parent(height_coeffs[1,1]);
      Qh := ZeroMatrix(Kh,g,g);
      for ii := 1 to g do
        for jj := ii to g do
          if ii eq jj then Qh[ii,ii] := -height_coeffs[ii,ii];
          else Qh[ii,jj] := -height_coeffs[ii,jj]/2; Qh[jj,ii] := Qh[ii,jj]; end if;
        end for;
      end for;
    elif generic_pairing then
      Qh := &+[height_coeffs[jj,1]*ChangeRing(pairing_space`basis[jj],Parent(height_coeffs[jj,1])) : jj in [1..#pairing_space`basis]];
    elif height_pairing_basis_mode eq "equivariant" then
      Qh := &+[height_coeffs[jj,1]*ChangeRing(equivariant_bilinear_basis[jj],Parent(height_coeffs[jj,1])) : jj in [1..#equivariant_bilinear_basis]];
    end if;
    if Qh cmpne 0 then
      vQ := minval(Qh);
      vQbeta := minval(Qh*Matrix(BaseRing(Qh),g,1,[BaseRing(Qh)!b : b in Eltseq(betafil_k)]));
      valF_const := Min([c1s[k]+c2, c1s[k]+vQ, vQbeta]);
      printf "VALF_CONSTANT corr=%o old=%o new=%o (c1=%o c2=%o c3=%o vQ=%o vQbeta=%o)\n", k,
        c1s[k]+Min(c2, c1s[k]+c3+2*minvalchangebasis), valF_const, c1s[k], c2, c3, vQ, vQbeta;
    else
      // cyclic mode: the corrected c3 (with beta_Fil, Section 4.4) is not implemented for
      // Q = C*(sum theta_i S_i)*C^T; refuse rather than use the old constant.
      error "NOT_CERTIFIED: cyclic height basis mode is not covered by the corrected c3 bound";
    end if;

    function valF(i) 
      // Lower bound on the valuations of the coefficients of the QC function:
      // Prop. 4.6 / Lemma 4.5 of the corrected Section 4 (with c_1, and with
      // beta_Fil in c_3), i.e. -2*floor(log_p i) + c_1 + min{c_2, c_3}.
      assert i ge i0;
      return -2*flog(p,i) + valF_const;
    end function;

    zero_list := [* *];
    zero_point_list := [* *];
    sol_list  := [* *];
    root_unresolved_mask := [false : i in [1..numberofpoints]];
   
    Nend := Integers()!Min(Nexpansions[k], Nhtcoeffs); // Precision used for root finding 
    if Nsplit lt Infinity() then
      // Section 4.4, splitting paragraph of the corrected Section 4.
      // eqsplit is a rational approximation of the splitting, correct to
      // Nsplit digits. Its error changes h_p by -(beta_phi-beta_Fil)^T ds_1(alpha_phi),
      // with t^i-coefficients of valuation >= Nsplit+2m-2*floor(log_p i),
      // m = min(0,c1,ord beta_Fil); the fitted height coefficients absorb this
      // through the inverse of the fit (valuation >= vfit) and the quadratic
      // pairings (another 2m). Root finding uses f(t) = F(p*t), whose t^i-
      // coefficient gains i >= 2*floor(log_p i) (p odd), so the cap on f is
      // Nsplit+4m+vfit.
      m_split := Min([0, c1s[k], valbetafils[k]]);
      vfit := 0;
      if generic_pairing then vfit := Min(0, minval(current_height_fit`Cinv));
      elif assigned mat then vfit := Min(0, minval(mat)); end if;
      Nend_split := Integers()!(Nsplit + 4*m_split + vfit);
      if Nend_split lt Nend then
        printf " Splitting precision caps the QC function precision: %o -> %o\n", Nend, Nend_split;
        Nend := Nend_split;
      end if;
    end if;

    if pl gt 0 then
      printf " The quadratic Chabauty function for correspondence %o is correct to precision %o^%o.\n",  k, p, Nend;
    end if;
    for P in height_pairing_holdout_points do
      point_index:=Index(good_affine_rat_pts_xy,P);
      assert point_index gt 0;
      disk_index:=good_Q_Qp_indices[point_index];
      assert disk_index gt 0 and final_good_disk_masks[k,disk_index];
      parameter:=good_Qpoints[point_index]`x-Qppoints[disk_index]`x;
      value:=Evaluate(F_list[disk_index],parameter);
      away:=Parent(value)!0;
      if not (away_height_function cmpeq 0) then away:=away_height_function(k,P);end if;
      residual:=value-away;
      assert Valuation(parameter) ge 1;
      truncation:=Integers()!AbsolutePrecision(F_list[disk_index]);
      tail_bound:=valF(truncation)+truncation;
      if tail_bound lt Nend then error "QC_HOLDOUT_SERIES_TAIL_UNCERTIFIED";end if;
      digits:=Integers()!Minimum([Nend,AbsolutePrecision(residual),tail_bound]);
      printf "QC_WHOLE_POINT_DISK_CHECK corr=%o point=%o precision=%o residual_valuation=%o\n",
        k,P,digits,Valuation(residual);
      if digits lt requested_fit_precision or Valuation(residual) lt digits then
        error "QC_WHOLE_POINT_DISK_CHECK_FAILED";
      end if;
    end for;

    Qp_small   := pAdicField(p,Nend); 
    Qptt := PowerSeriesRing(Qp_small,prec);
    Zp_small   := pAdicRing(p,Nend);
    Zpt  := PolynomialRing(Zp_small);
    Qpt  := PolynomialRing(Qp_small);
    //
    // ==========================================================
    // ===                 FIND ZEROES                     ===
    // ==========================================================

    targets_k := #target_values_list eq 0 select [Qp_small | 0]
      else target_values_list[k];
    if pl gt 0 and #target_values_list gt 0 then
      printf " Allowed target values for correspondence %o: %o.\n", k, targets_k;
    end if;

    troot := Cputime();
    for i := 1 to numberofpoints do
      sol_list[i] := []; 
      zero_list[i] := [* *];
      zero_point_list[i] := [* *];
      if final_good_disk_masks[k,i] then
        Pp := Qppoints[i];
        disk_stage:=Sprintf("v4_roots_correspondence_%o_disk_%o",k,i);
        disk_timer:=coho_profile_start(disk_stage,pl gt 0);
        coord_timer:=coho_profile_start("v4_roots_coordinates",pl gt 0);
        if IsDefined(root_coordinate_cache,i) then
          xt:=root_coordinate_cache[i][1];yt:=root_coordinate_cache[i][2];
        else
          xt,bt:=local_coord(Pp,prec,data);
          W0invxt:=Evaluate(root_W0inv,xt);
          b_vector:=Matrix(Parent(xt),Degree(Q),1,bt);
          yt:=&+[W0invxt[2,j]*b_vector[j,1]:j in [1..Degree(Q)]];
          root_coordinate_cache[i]:=<xt,yt>;
        end if;
        coho_profile_end("v4_roots_coordinates",coord_timer,pl gt 0);

        if not &and[Valuation(Coefficient(F_list[i],j)) - valF(j) 
                      ge 0 : j in [i0..Degree(F_list[i])]] then
          error "Valuations of coefficients violate lower bound,
              so the quadratic Chabauty function cannot be correct. 
                This is a bug -- please report!"; 
        end if;
        for target in targets_k do
          target_zero_points := [* *];
          target_F := BaseRing(Parent(F_list[i])) ! target;
          f := Evaluate(Qptt!(F_list[i]-target_F),p*Qptt.1);
          precf := Precision(f)[1];
          // The target changes only the constant coefficient, so the same
          // coefficient lower bound applies to every F_k-target.
          // Hypothesis of Lemma 4.7 (corrected Section 4): max{i : ord_p(F_i)+i < n} < m,
          // i.e. valF(i)+i >= n for all i >= precf, with valF the lower bound of
          // Prop. 4.6 for ord_p(F_i). i - 2*floor(log_p(i)) drops at powers of p,
          // so the minimum over i >= precf is attained at precf or at the next power(s) of p.
          qf := 1; while qf lt precf do qf *:= p; end while;
          bound_val_coeffs_f := Min([valF(i) + i : i in [precf, qf, p*qf]]);
          if bound_val_coeffs_f lt N then  // Lemma 4.7
            error "TODO: Lower p-adic precision if t-adic prec is too small";
          end if;
          roots, root_prec, f := roots_with_prec(f, Nend);
          Append(~zero_list[i], <target, roots>);

          if root_prec eq 0 then
            // The series is identically zero modulo the available precision,
            // so this correspondence imposes no certified condition on this
            // disk.  Preserve the whole disk as a wildcard and let another
            // final correspondence constrain it during common-root recovery.
            root_unresolved_mask[i]:=true;
            if pl gt 0 then
              printf " WARNING: correspondence %o target %o is identically zero modulo %o^%o on disk %o; deferring this disk to the other final correspondences.\n",
                k,target,p,Nend,i;
            end if;
          elif not IsEmpty(roots) then
            roots_precs := [root_prec];
            recentered_cluster_unresolved:=false;
            if #roots gt 1 then
              // Recenter and rescale so that there is precisely one root
              // in the unit ball.
              sep_ints := separate([rt[1] : rt in roots]);
              for j := 1 to #roots do
                r := roots[j,1];
                f_shifted := Evaluate(f, Qptt.1+r);
                new_f := Evaluate(f_shifted, p^(1+sep_ints[j])*Qptt.1);
                precnewf := Precision(new_f)[1];
                qnewf := 1; while qnewf lt precnewf do qnewf *:= p; end while;
                bound_val_coeffs_new_f :=
                  Min([i*(sep_ints[j]+1) + valF(i) : i in [precnewf, qnewf, p*qnewf]]);
                if bound_val_coeffs_new_f lt N then  // Lemma 4.7
                  error "TODO: Lower p-adic precision if t-adic prec is too small";
                end if;
                new_roots, new_root_prec := roots_with_prec(new_f, Nend);
                if new_root_prec eq 0 then
                  // We cannot certify the individual roots in this smaller
                  // cluster.  Conservatively forget this correspondence's
                  // condition on the containing residue disk and let another
                  // final correspondence constrain it.  This loses only
                  // pruning power; it never discards a possible point.
                  root_unresolved_mask[i]:=true;
                  recentered_cluster_unresolved:=true;
                  if pl gt 0 then
                    printf " WARNING: a recentered root cluster for correspondence %o target %o is identically zero modulo %o^%o on disk %o; deferring the containing disk to the other final correspondences.\n",
                      k,target,p,Nend,i;
                  end if;
                  break;
                end if;
                assert #new_roots eq 1;
                new_root_prec := Min(new_root_prec, Valuation(new_roots[1,1]));
                roots_precs[j] := Max(new_root_prec+sep_ints[j]+1, root_prec);
                min_root_prec := Min(min_root_prec, roots_precs[j]);
              end for;
            else
              min_root_prec := Min(min_root_prec, root_prec);
            end if;

            for j := 1 to (recentered_cluster_unresolved select 0 else #roots) do
              known := false;
              r := roots[j,1];
              ChangePrecision(~roots[j,1], roots_precs[j]);
              Qproot := pAdicField(p, roots_precs[j] + 1);
              pt := [Qproot!Evaluate(c, p*r) : c in [xt, yt]];
              Append(~target_zero_points,
                <roots[j,1], roots[j,2], pt>);
              for disk_index := 1 to #sol_list do
                if #sol_list[disk_index] gt 0 then
                  for sol_index := 1 to #sol_list[disk_index] do
                    sol := sol_list[disk_index,sol_index,1];
                    if are_congruent(pt, sol) then
                      sol_list[disk_index,sol_index,2] := true;
                      known := true;
                    end if;
                  end for;
                end if;
              end for;
              if not known then
                if roots[j][2] le 0 then
                  Append(~sol_list[i], <pt, true>);
                else
                  Append(~sol_list[i], <pt, false>);
                end if;
              end if;
            end for;
          end if;
          Append(~zero_point_list[i], <target, target_zero_points>);
        end for;
        coho_profile_end(disk_stage,disk_timer,pl gt 0);
      end if; // final_good_disk_masks[k,i]
    end for;  // i:=1 to numberofpoints 

    Append(~zeroes_lists, zero_list);
    Append(~zero_points_lists, zero_point_list);
    Append(~sols_lists, sol_list);
    Append(~root_unresolved_masks, root_unresolved_mask);
    QCRecordTiming(timing_file, timing_label_eff, "root_finding", k,
      Cputime()-troot, p, N, g,
      Sprintf("Nend=%o,targets=%o", Nend, #targets_k));
  end for;  // k := 1 to number_of_correspondences do
  unresolved_root_series_count:=&+[#[i:i in [1..numberofpoints] |
    root_unresolved_masks[k,i]]:k in [1..number_of_correspondences]];
  if pl gt 0 then
    printf " All isolated roots of the quadratic Chabauty function(s) are correct to precision at least %o^%o.\n",
      p,min_root_prec;
    if unresolved_root_series_count gt 0 then
      printf " %o correspondence/disk series were identically zero at the available precision and will be treated as unconstrained in the common-root intersection.\n",
        unresolved_root_series_count;
    end if;
  end if;

  qc_zeroes_enabled :=
    Type(qc_zeroes_output_file) eq MonStgElt and
    #qc_zeroes_output_file gt 0;
  qc_zeroes_text_enabled :=
    Type(qc_zeroes_text_file) eq MonStgElt and
    #qc_zeroes_text_file gt 0;
  if qc_zeroes_enabled or qc_zeroes_text_enabled then
    zero_disk_metadata := [*
      <i,
       [Integers()!(Fp!(Qppoints[i]`x)),
        Integers()!(Fp!(Qppoints[i]`b[2]))]>
      : i in [1..#Qppoints]
    *];
    zeroes_certificate :=
      <"QCMod_zeroes_v2",Q,p,N,prec,min_root_prec,
       number_of_correspondences,target_values_list,
       zero_disk_metadata,zeroes_lists,zero_points_lists,
       root_unresolved_masks>;

    if qc_zeroes_enabled then
      Fzeroes := Open(qc_zeroes_output_file,"w");
      WriteObject(Fzeroes,zeroes_certificate);
      delete Fzeroes;
      if pl gt 0 then
        printf " Serialized indexed QC zeroes to %o.\n",
          qc_zeroes_output_file;
      end if;
    end if;

    if qc_zeroes_text_enabled then
      Fzeroes_text := Open(qc_zeroes_text_file,"w");
      fprintf Fzeroes_text,"format\tQCMod_zeroes_v2\n";
      fprintf Fzeroes_text,"prime\t%o\n",p;
      fprintf Fzeroes_text,"working_precision\t%o\n",N;
      fprintf Fzeroes_text,"minimum_root_precision\t%o^%o\n",
        p,min_root_prec;
      fprintf Fzeroes_text,"correspondence_count\t%o\n",
        number_of_correspondences;
      fprintf Fzeroes_text,"processed_residue_disk_count\t%o\n",
        #Qppoints;
      for k := 1 to number_of_correspondences do
        fprintf Fzeroes_text,"\nCORRESPONDENCE\t%o\n",k;
        for i := 1 to #Qppoints do
          residue := zero_disk_metadata[i,2];
          fprintf Fzeroes_text,"DISK\t%o\tRESIDUE\t%o\n",i,residue;
          if root_unresolved_masks[k,i] then
            fprintf Fzeroes_text,
              "TARGET\tNA\tZERO_COUNT\tNA\tSTATUS\tIDENTICALLY_ZERO_AT_AVAILABLE_PRECISION\n";
          elif #zero_points_lists[k,i] eq 0 then
            fprintf Fzeroes_text,
              "TARGET\tNA\tZERO_COUNT\t0\tSTATUS\tQC_FUNCTION_UNAVAILABLE\n";
          else
            for target_index := 1 to #zero_points_lists[k,i] do
              target := zero_points_lists[k,i,target_index,1];
              indexed_zeroes := zero_points_lists[k,i,target_index,2];
              fprintf Fzeroes_text,
                "TARGET\t%o\tTARGET_INDEX\t%o\tZERO_COUNT\t%o\n",
                target,target_index,#indexed_zeroes;
              for root_index := 1 to #indexed_zeroes do
                fprintf Fzeroes_text,
                  "ZERO\t%o\tLOCAL_PARAMETER\t%o\tROOT_METADATA\t%o\tPOINT\t%o\n",
                  root_index,indexed_zeroes[root_index,1],
                  indexed_zeroes[root_index,2],
                  indexed_zeroes[root_index,3];
              end for;
            end for;
          end if;
        end for;
      end for;
      delete Fzeroes_text;
      if pl gt 0 then
        printf " Wrote readable indexed QC zeroes to %o.\n",
          qc_zeroes_text_file;
      end if;
    end if;
  end if;


  
  // ==========================================================
  // ===                 SANITY CHECK                       ===
  // ==========================================================

  /*
   * Commented out, since we now check that all known rational points are recovered below.
   * This check was not entirely stable due to a missing precision analysis for the
   * evaluation of the QC function.
   *
  for i := 1 to number_of_correspondences do
    if pl gt 0 then printf "\n Sanity check at rational points for correspondence %o.  ", i; end if;
    // TODO: bound precision loss in evaluation
    F_list := F_lists[i]; 
    for j in [1..#good_Qpoints] do
      P := good_Qpoints[j]; 
      ind := FindQpointQp(P,Qppoints); 
      Pp := Qppoints[ind];
      //vals := [];
      if ind gt 0 and (is_bad(Qppoints[ind],data) eq false) and (P`inf eq false) then		
//      for contrib in away_contributions do
//        Append(~vals,  Valuation(Qp_small!Evaluate(F_list[ind]-contrib,P`x - Pp`x))); 
//      end for;
        val := Valuation(Qp_small!Evaluate(F_list[ind], P`x - Pp`x)); 
        // F_list[ind] = contrib for some away contribution contrib
        if pl gt 1 then  printf "\nValuation of the quadratic Chabauty function evaluated at (x,y) = %o is \n%o\n", good_affine_rat_pts_xy[j], p,  val; end if;

        assert val ge Nend-1;  // possible precision loss in evaluating F
        //assert exists(v){ val : val in vals | val ge Nend-1}; // possible precision loss in evaluating F

      end if;
    end for;
  end for; //  i := 1 to number_of_correspondences 
  if pl gt 0 then  printf "\nSanity checks passed.\n"; end if;
  */
  

  // ==========================================================
  // ===               COMMON SOLUTIONS                     ===
  // ==========================================================

  V7PhaseSwitch(~v7phase,"proof_assembly","solution_recovery");
  tsolutions := Cputime();
  if pl gt 2 then for l := 1 to number_of_correspondences do 
      printf "\n The list of solutions constructed from correspondence %o is \n %o \n\n", l, sols_lists[l]; 
    end for; end if;
  solutions := sols_lists[1];
  fully_unresolved_disk_indices:=[];
  for i in [1..#Qppoints] do // residue disks
    informative_correspondences:=[l:l in [1..number_of_correspondences] |
      not root_unresolved_masks[l,i]];
    if #informative_correspondences eq 0 then
      // No final QC function is known nonzero on this disk, so a finite root
      // list cannot represent the surviving set.  Record it and fail with a
      // rigorous precision diagnostic after examining every disk.
      solutions[i]:=[];
      Append(~fully_unresolved_disk_indices,i);
      continue;
    end if;
    anchor:=informative_correspondences[1];
    solutions[i]:=sols_lists[anchor,i];
    if not IsEmpty(solutions[i]) then
      len := #solutions[i];
      include := [1..len];
      for j := 1 to len do // solutions for first correspondence
        //"i,j", i,j; solutions[i];
        pt1 := solutions[i,j,1];  
        for l in informative_correspondences do // correspondences
          if l eq anchor then continue; end if;
          matched := false;
          for k := 1 to #sols_lists[l][i] do // solutions for lth correspondence
            pt2 := sols_lists[l,i,k,1];
            if are_congruent(pt1, pt2) then
              matched := true;
              solutions[i,j,2] and:= sols_lists[l,i,k,2]; 
              // A point is a multiple solution if it's a multiple solution for all correspondences.
            end if;
          end for;
          if not matched then
            Exclude(~include, j);
          end if;
        end for;
      end for;
      //"include", include;
      solutions[i] := [solutions[i,j] : j in include];
    end if; // not IsEmpty(solutions[i]) then
  end for; // i in [1..#Qppoints] 

  if #joint_target_vectors gt 0 then
    joint_labels:=[* *];
    for disk in [1..#Qppoints] do
      if exists{k:k in [1..number_of_correspondences]|root_unresolved_masks[k,disk]} then
        error "JOINT_TARGET_UNRESOLVED: certify each selected function before intersecting labelled targets";
      end if;
      compatible:=[* *]; labels:=[* *];
      for solution in solutions[disk] do
        matching:=QC_joint_root_target_labels(solution[1],disk,
          number_of_correspondences,joint_target_vectors,zero_points_lists);
        if #matching gt 0 then Append(~compatible,solution);Append(~labels,matching);end if;
      end for;
      solutions[disk]:=compatible;Append(~joint_labels,labels);
    end for;
    QC_write_checkpoint(checkpoint_prefix,"joint_root_target_labels",joint_labels,pl);
    print "QC_JOINT_ROOT_TARGET_LABELS",joint_labels;
  end if;

  if #fully_unresolved_disk_indices gt 0 then
    error Sprintf(
      "Every final QC correspondence is identically zero modulo the available precision on disk indices %o; increase N or add an independent final correspondence",
      fully_unresolved_disk_indices);
  end if;


  if min_root_prec lt requested_fit_precision then
    error Sprintf("QC_ROOT_TARGET_UNMET: achieved %o digits, requested %o",min_root_prec,requested_fit_precision);
  end if;
  if QC_checkpoint_enabled(checkpoint_prefix) then
    common_file:=Open(checkpoint_prefix cat "_common_roots.tsv","w");
    fprintf common_file,"disk_id\tstatus\tpoint\tcertified_precision\tmultiple\ttarget_indices\tknown_point\trecovered_target_indices\n";
    for disk in [1..#Qppoints] do
      if Qppoints[disk]`inf then continue;end if;
      id:=Sprintf("p%o:aff:x%o:b%o",p,Fp!Qppoints[disk]`x,[Fp!v:v in Qppoints[disk]`b]);
      available:=&and[final_good_disk_masks[c,disk]:c in [1..number_of_correspondences]];
      if not available then
        fprintf common_file,"%o\tunresolved\tNA\t0\tNA\tNA\tNA\n",id;
      elif #solutions[disk] eq 0 then
        fprintf common_file,"%o\tcertified_empty\tNA\t%o\tNA\t[]\tNA\n",id,min_root_prec;
      else
        for j in [1..#solutions[disk]] do
          solution:=solutions[disk,j];known:=0;
          for k in [1..#good_affine_rat_pts_xy] do
            if are_congruent(solution[1],good_affine_rat_pts_xy[k]) then known:=k;break;end if;
          end for;
          labels:=#joint_target_vectors gt 0 select joint_labels[disk,j] else [];
          recovered_targets:=QC_marginal_root_target_indices(solution[1],disk,
            number_of_correspondences,zero_points_lists);
          fprintf common_file,"%o\tisolated\t%o\t%o\t%o\t%o\t%o\t%o\n",id,solution[1],min_root_prec,solution[2],labels,known,QC_target_indices_text(recovered_targets);
        end for;
      end if;
    end for;
    delete common_file;
  end if;

  // Control coordinates are read only after the all-target intersection.
  QC_check_recovered_controls(root_recovery_points,solutions,number_of_correspondences,
    zero_points_lists,min_root_prec,checkpoint_prefix);

  // solutions[i] contains the common solutions in the ith residue disk
  sols := &cat[L : L in solutions | #L gt 0];
  if pl gt 0 then printf "\n The common roots of the quadratic Chabauty function(s) in this affine patch are \n %o \n\n", [t[1] : t in sols]; end if; 
  if pl gt 1 then printf " The lists of zeroes are \n %o \n", zeroes_lists; end if; 
  K := pAdicField(p, min_root_prec);
  fake_rat_pts := [* *]; 
  recovered_rat_pts_count := 0;
  number_of_known_rat_pts := #good_affine_rat_pts_xy;
  for i := 1 to #sols do
//    P := [lindepQp(sols[i,1]), lindepQp(sols[i,2])];
    known_rational := false;
    sol := sols[i,1];
    multiple := sols[i,2];
    for pt in good_affine_rat_pts_xy do
      // Check if sols is congruent to a known rational point
      if are_congruent(sols[i,1], pt) then
      //if IsZero(K!sols[i,1] - K!pt[1]) and IsZero (K!sols[i,2] - K!pt[2]) then
        if pl gt 1 then " Recovered known rational point", pt; end if;
        if multiple then 
          error "Multiple root at rational point. Try increasing p-adic precision (parameter N).";
        end if;
        known_rational := true;
        recovered_rat_pts_count +:= 1;
        break;
      end if;
    end for;
    if not known_rational then
      P := [lindepQp(K!sols[i,1,1]), lindepQp(K!sols[i,1,2])];
      //if pl gt 0 then printf "Rational reconstruction of point %o is \%o ", i,P; end if;
      if IsZero(eval_Q(Q, P[1], P[2])) then
        if pl gt 1 then " Found unknown rational point P", P; end if;
        if multiple then 
          error "Multiple root at rational point. Try increasing p-adic precision (parameter N).";
        end if;
        Append(~good_affine_rat_pts_xy, P); 
      else 
        Append(~fake_rat_pts, sols[i,1]); 
        if pl gt 1 then 
          printf " Solution %o does not seem to be rational.\n", sols[i,1]; 
        end if;
        // Here multiple roots are fine.
      end if;
    end if;
  end for;
  if number_of_known_rat_pts gt recovered_rat_pts_count then
    error "Not all known rational points in good disks were recovered.";
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "solution_recovery", 0, Cputime()-tsolutions, p, N, g, Sprintf("known=%o,recovered=%o,fake=%o", number_of_known_rat_pts, recovered_rat_pts_count, #fake_rat_pts));
  QCRecordTiming(timing_file, timing_label_eff, "total", 0, Cputime()-qc_total_time, p, N, g, "");

  V7PhaseEnd(v7phase);V7PhaseEnd(v7total);
  if #fake_rat_pts gt 0 then
    return good_affine_rat_pts_xy, false, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints;
  else
    return good_affine_rat_pts_xy, true, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints;
  end if;

end function;



function hecke_operator_generates(S, p)
  // S is a space of cusp forms
  // Check that the Hecke operator Tp generates the Hecke algebra
  Tp := HeckeOperator(S, p);
  return not IsDiagonal(Tp) and Degree(MinimalPolynomial(Tp)) eq Dimension(S) div 2;
end function;



function QCModQuartic(Q, S : p := 3, bound := 100, number_of_correspondences := 2, 
                printlevel := 0, known_pts := [], height_bd := 10^4, debug := false, base_point := 0,
                N := 15, prec := 2*N, max_inf_deg := 6 )


  // S is a space of cusp forms
  // Q is a polynomial in (QQ[x])[y] of total degree 4
  if LeadingCoefficient(Q) ne 1 then 
    error "Need a monic model in y"; 
    // TODO: 
    // - Automatically compute a Tuitman model that contains enough rational points 
  end if;
  C, Qxy := curve(Q);
  assert Degree(Qxy) eq 4;
  P2 := Ambient(C);
  X := P2.1; Y := P2.2; Z := P2.3;
  pl := printlevel;
  
  p -:= 1;
  while p lt bound do
    p := NextPrime(p);
    bool := false;
    if (not IsDivisibleBy(Level(S), p)) and hecke_operator_generates(S, p) then
      // Find a good second affine patch so that
      // - every residue disk is good (i.e. is affine and the Frobenius lift is defined
      //   there) on at least one affine patch
      // - every affine patch contains enough rational points to fit the height pairing.

      if pl gt 1 then 
        printf "\n Find a good second affine patch\n"; // so that the lift of Frobenius is defined for every point on at least one affine patch.";
      end if;
      try
        Q_inf, A := second_affine_patch(Q, p : printlevel := printlevel, bd := 4, max_inf_deg := max_inf_deg);
      catch e
        if pl gt 0 then 
        printf "\n Error at p = %o: %o\n", p, e; end if;
        continue;
      end try;

      if pl gt 0 then 
        printf "\n Starting quadratic Chabauty computation for the affine patch \n %o = 0\n at the prime p = %o\n\n", Q, p;
      end if;
      try 
        good_pts1, bool1, bad_pts1, data1, fake_pts1, bad_disks1 := QCModAffine(Q, p : number_of_correspondences := number_of_correspondences, printlevel := printlevel, debug := debug, base_point := base_point, N:=N, prec:=prec);
        if not bool1 then  "non-rational common roots (remove this message)"; continue; end if;
      catch e
        if pl gt 1 then printf "\n Error in qc computation at p = %o:\n %o \n",p, e; end if;
        continue;
      end try;
      try
        if pl gt 0 then 
          printf "\n Starting quadratic Chabauty computation for the affine patch \n %o = 0\n at the prime p = %o\n\n", Q_inf, p;
        end if;
        good_pts2, bool2, bad_pts2, data2, fake_pts2, bad_disks2 := QCModAffine(Q_inf, p : number_of_correspondences := number_of_correspondences, printlevel := printlevel, debug := debug, N:=N, prec:=prec);
        if not bool2 then "non-rational common roots"; continue; end if;
      catch e
        if pl gt 0 then printf "\n Error in qc computation at p = %o\n", p; end if;
        if pl gt 1 then e; end if;
        continue;
      end try;

      C_inf := curve(Q_inf);
      a,b,c,d := Explode(A);
      C1 := Curve(P2, Evaluate(Equation(C), [a*X+Z+b*Y, Y, c*Z+X+d*Y]));
      pi1 := map<C1 -> C | [a*X+Z+b*Y, Y, c*Z+X+d*Y]>;
      lc := Rationals()!Coefficient(Equation(C1), Y, 4); 
      pi2 := map<C_inf -> C1 | [X, Y/lc, Z]>;
      pi := pi2*pi1;

      Cpts := [C!P : P in good_pts1];
      good_pts3 := [pi(C_inf!P) : P in good_pts2];
      for P in good_pts3 do
        Include(~Cpts, P);
      end for; 
      small_pts := Points(C : Bound := height_bd); // check we're not missing any small points
      for P in small_pts do Include(~known_pts, P); end for;
      if #known_pts gt #Cpts then
        error "Not all known rational points were recovered.";
      end if;

      return true, Cpts, p, Q_inf;  
    end if; // (not IsDivisibleBy(Level(S), p)) and hecke_operator_generates(S, p) 
  end while;
  return false, _, _, _; 
end function;
