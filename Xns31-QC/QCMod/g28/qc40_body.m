// Stage 1 of the quadratic Chabauty run on a unipatch: everything before the
// precision switch, at N = 40. Loaded after initialize.m, the model,
// check_model.m and the height inputs. It computes the Coleman data and the
// Frobenius basis images (N_max = N + delta), the Hecke correspondences with
// their precision certificate, the 300-digit height algebra, the equivariant
// splitting and the pairing basis, commits them under <CheckpointPrefix>_qc and
// stops where the run switches to working precision 15 (qc_body.m, stage 2).
// An interrupted Coleman stage restarts from its committed Frobenius lift and
// per-form checkpoints; every later stage restores this stage's own results.
NN:=StringToInteger(N);
assert NN eq 40 and #CheckpointPrefix gt 0;
assert HeightHeckePrime eq pp and HeightGenus eq ExpectedGenus;
gg:=ExpectedGenus; pairdim:=HeightPairingDimension; ncor:=#HeightPolynomials;
assert pairdim ge gg and ncor ge 2;
for f in HeightPolynomials do
  assert LeadingCoefficient(f) eq 1 and &and[Valuation(c,pp) ge 0:c in Coefficients(f)];
end for;
adaptive_points:=[point:point in PatchRationalPoints | point ne PatchBasePoint];
npts:=#adaptive_points;
assert npts eq #PatchRationalPoints-1 and npts ge 1;
assert #Seqset([<point[1],point[2]>:point in adaptive_points]) eq npts;
// By count, enough training correspondences plus one whole held-out one.
assert ncor ge Ceiling(pairdim/npts)+1;
// Keep the setup inputs separate from data written during the QC phases.
SourcePrefix:=CheckpointPrefix cat "_qc";
J:=ZeroMatrix(Rationals(),2*gg,2*gg);
for i in [1..gg] do J[i,gg+i]:=1; J[gg+i,i]:=-1; end for;
cpu0:=Cputime(); wall0:=Realtime();
try
  // The setup gate is tied to the equation, prime, precision and exact basis.
  found,ready:=QC_read_checkpoint(CheckpointPrefix,"setup_ready",1);
  assert found and #ready eq 9 and ready[1] eq "Xns31-setup-ready-v1";
  assert ready[2] eq Q and ready[3] eq pp and ready[4] eq NN;
  // This bundle requires the unramified rational-trace route.
  assert ready[5] and ready[6] and ready[8] and ready[9] eq "rational-trace";
  pre_setup,pre_h1_ambient:=QCReuseH1Pair(CheckpointPrefix,1);
  assert pre_setup`basis eq ready[7];
  V14CheckSuppliedStatic(pre_setup,Q,pp,NN,"setup H1",false);
  assert pre_setup`g eq gg and not pre_setup`useU and not pre_setup`useY;
  has_static,pre_static,static_origin:=QCReuseRead(CheckpointPrefix,"","cohomology_static",1);
  if not has_static then pre_static:=pre_setup; end if;
  has_cpm,setup_cpm:=QC_read_checkpoint(CheckpointPrefix,"setup_cpm",1);
  assert has_cpm and setup_cpm[1] eq pre_setup`basis;
  pre_cpm:=setup_cpm[2];
  assert Nrows(pre_cpm) eq 2*gg and Ncols(pre_cpm) eq 2*gg;
  assert Rank(pre_cpm) eq 2*gg and pre_cpm eq -Transpose(pre_cpm);
  assert IsZero(Submatrix(pre_cpm,1,1,gg,gg));
  standard_cpm:=pre_cpm eq J;
  // On the first run QCModAffine computes the Coleman data and the Frobenius
  // images. A resumed run restores this stage's own completed data.
  // QCReuseRead distinguishes a missing file from an unreadable one.
  has_data,pre_data,data_origin:=QCReuseRead(SourcePrefix,"","data",1);
  coleman_restart:=false;
  if not has_data and EFRRecoveryFileExists(SourcePrefix cat "_coleman_frobenius_lift.bin") then
    has_restart,restart_setup,restart_origin:=QCReuseRead(SourcePrefix,"","data_setup",1);
    if not has_restart then
      print "G28_COLEMAN_RESTART available=false reason=no_data_setup_checkpoint";
    else
      // An earlier run stopped after the Frobenius lift. Reassemble from the
      // committed lift and form files; only missing forms are computed. A
      // .bin.partial file is never read.
      assert restart_setup`Q eq Q and restart_setup`p eq pp and restart_setup`N eq NN;
      assert restart_setup`g eq gg and restart_setup`useY and not restart_setup`useU;
      assert restart_setup`r eq pre_static`r and restart_setup`Delta eq pre_static`Delta;
      assert restart_setup`W0 eq pre_static`W0 and restart_setup`Winf eq pre_static`Winf;
      assert restart_setup`G0 eq pre_static`G0 and restart_setup`Ginf eq pre_static`Ginf;
      if standard_cpm then
        assert restart_setup`basis[1..2*gg] eq pre_setup`basis;
      else
        has_b0,restart_b0,origin:=QCReuseRead(SourcePrefix,"","basis0",1);
        has_b1,restart_b1,origin:=QCReuseRead(SourcePrefix,"","basis1",1);
        assert has_b0 and has_b1 and #restart_b0 eq gg and #restart_b1 eq gg;
        assert restart_setup`basis0 eq restart_b0 and restart_setup`basis1 eq restart_b1;
        assert QC_exact_basis_block_matches(restart_setup`basis,restart_b0,1);
        assert QC_exact_basis_block_matches(restart_setup`basis,restart_b1,gg+1);
        delete restart_b0; delete restart_b1;
      end if;
      saved_forms:=[i:i in [1..#restart_setup`basis]|EFRRecoveryFileExists(
        Sprintf("%o_coleman_form_%o.bin",SourcePrefix,i))];
      printf "G28_COLEMAN_RESTART available=true saved_forms=%o total_forms=%o\n",
        #saved_forms,#restart_setup`basis;
      // The Y setup supplies the later static geometry; release the X records.
      pre_static:=restart_setup; pre_setup:=0; pre_h1_ambient:=0;
      delete ready; delete setup_cpm;
      pre_data,restart_images:=coleman_data_with_frob_images_from_setup(restart_setup:
        N:=NN,printlevel:=1,timing_file:=TimingFile,timing_label:=Label,
        reduction_method:="prepared",frobenius_backend:="auto",
        checkpoint_prefix:=SourcePrefix,restore_checkpoint_prefix:=SourcePrefix);
      QC_write_checkpoint(SourcePrefix,"frob_basis_images",
        QC_frob_basis_images_checkpoint(pre_data,restart_images),1);
      QC_write_checkpoint(SourcePrefix,"data",pre_data,1);
      QC_write_checkpoint(SourcePrefix,"basis2",restart_setup`basis2,1);
      delete restart_images; delete restart_setup;
      has_data:=true; coleman_restart:=true;
      print "G28_COLEMAN_RESTART complete=true";
    end if;
  end if;
  pre_images:=0; hecke_basis0:=[]; hecke_basis1:=[];
  if has_data then
    assert pre_data`Q eq Q and pre_data`p eq pp and pre_data`N eq NN and pre_data`g eq gg;
    if not standard_cpm then
      // The run from empty checkpoints changed to a symplectic basis. Preserve its exact Hecke
      // checkpoint context.
      has_b0,hecke_basis0,origin:=QCReuseRead(SourcePrefix,"","basis0",1);
      has_b1,hecke_basis1,origin:=QCReuseRead(SourcePrefix,"","basis1",1);
      assert has_b0 and has_b1 and #hecke_basis0 eq gg and #hecke_basis1 eq gg;
      assert QC_exact_basis_block_matches(pre_data`basis,hecke_basis0,1);
      assert QC_exact_basis_block_matches(pre_data`basis,hecke_basis1,gg+1);
    elif not coleman_restart then
      assert pre_data`basis[1..2*gg] eq pre_setup`basis;
    end if;
    pre_cpm:=J;
    // Independent static checks, then switch to the setup embedded in the data.
    assert pre_static`Q eq Q and pre_static`p eq pp and pre_static`N eq NN;
    assert pre_static`g eq pre_data`g and pre_static`r eq pre_data`r;
    assert pre_static`Delta eq pre_data`Delta and pre_static`s eq pre_data`s;
    assert pre_static`W0 eq pre_data`W0 and pre_static`Winf eq pre_data`Winf;
    assert pre_static`G0 eq pre_data`G0 and pre_static`Ginf eq pre_data`Ginf;
    assert pre_static`e0 eq pre_data`e0 and pre_static`einf eq pre_data`einf;
    assert pre_static`delta eq pre_data`delta;
    pre_static:=pre_data`cohomology_setup;
    pre_setup:=0; pre_h1_ambient:=0; ready:=0; setup_cpm:=0;
    has_images,pre_images,image_origin:=QCReuseRead(SourcePrefix,"","frob_basis_images",1);
    if has_images then
      accepted,images:=QC_frob_basis_images_from_checkpoint(pre_images,pre_data,gg);
      assert accepted and #images ge 2*gg; delete images;
    end if;
  end if;
  printf "G28_QC_INPUTS patch=%o stage=1 restored_coleman=%o restarted_coleman=%o standard_cup=%o algebra_inverse_digits=300\n",
    PatchName,has_data,coleman_restart,standard_cpm;
  printf "G28_QC_POLICY patch=%o adaptive=true algebra_correspondences=%o maximum_correspondences=%o pairing_dimension=%o all_nonbase_points=%o whole_correspondence_holdout=true good_disks=%o N=%o\n",
    PatchName,ncor,ncor,pairdim,npts,ExpectedGoodDisks,NN;
  // The same QCModAffine options as stage 2, without the working-precision
  // switch; the engine stops at G28_PRECISION_SWITCH_STOP.
  _,_,_,data,_,_:=QCModAffine(Q,pp:
    N:=NN,prec:=2*NN,printlevel:=1,hecke_prime:=pp,
    rational_points:=PatchRationalPoints,base_point:=PatchBasePoint,
    polys:=HeightPolynomials,hecke_minimal_polynomial:=HeightMinimalPolynomial,
    number_of_correspondences:=ncor,number_of_height_correspondences:=ncor,
    height_pairing_basis_method:="equivariant",splitting_kernel_dimension:=pairdim,splitting_exact_first:=false,
    height_pairing_training_points:=[],
    height_pairing_holdout_points:=[],height_pairing_holdout_rows:=[],
    height_pairing_max_points:=0,height_pairing_min_heldout:=1,
    height_pairing_adaptive_holdout:=true,
    height_pairing_min_precision:=3,
    qp_only_good_disks:=true,qp_allow_expensive_minpoly_lift:=false,
    qp_max_lift_attempts:=2,
    basis0:=hecke_basis0,basis1:=hecke_basis1,
    precomputed_cohomology_static:=pre_static,
    precomputed_cohomology_setup:=pre_setup,
    precomputed_h1_ambient_basis:=pre_h1_ambient,
    precomputed_data:=pre_data,precomputed_frob_basis_images:=pre_images,
    precomputed_cpm:=pre_cpm,recovery_reuse:=true,
    height_algebra_inverse_method:="padic",height_algebra_inverse_digits:=300,
    cohomology_profile:=true,hodge_method:="hybrid",
    hodge_fallback_split:=false,hodge_validate:=true,
    hodge_max_prec:=Max(70,NN+30),allow_unverified_restores:=false,
    skip_dependent_correspondences:=false,
    checkpoint_prefix:=SourcePrefix,stop_at_precision_switch:=true,
    timing_file:=TimingFile,timing_label:=Label);
  assert data`Q eq Q and data`p eq pp and data`N eq NN;
  // Stage 2 restores these with exact identity checks and never recomputes
  // the Coleman data or the images.
  needed:=["data","frob_basis_images","hecke_result_v1","precision_correspondences_v1",
    "height_algebra_v1_setup_minpoly_v2","height_algebra_v1_setup_cyclic_v2"] cat
    [Sprintf("height_algebra_v1_setup_tensor_v2_%o",i):i in [1..ncor]];
  missing:=[name:name in needed|not EFRRecoveryFileExists(SourcePrefix cat "_" cat name cat ".bin")];
  error if #missing gt 0,"G28_QC40_ERROR missing stage-1 checkpoints: " cat Sprint(missing);
  printf "G28_QC40_DONE patch=%o p=%o N=%o Nmax=%o checkpoints=%o total_cpu=%o total_wall=%o\n",
    PatchName,pp,NN,data`Nmax,#needed,Cputime()-cpu0,Realtime()-wall0;
catch e
  printf "G28_QC_ERROR patch=%o stage=1 cpu=%o wall=%o\n%o\n",
    PatchName,Cputime()-cpu0,Realtime()-wall0,e`Object;
end try;
