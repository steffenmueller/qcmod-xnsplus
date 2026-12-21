// Stage 2 of the quadratic Chabauty run on a unipatch: from the precision
// switch to the final certificate. Loaded after initialize.m, the model,
// check_model.m and the height inputs. It restores the stage-1 results at
// N = 40 from <CheckpointPrefix>_qc (qc40_body.m) with exact identity checks,
// switches to working precision 15 (N_max 17) for the Hodge filtrations,
// Frobenius structures, transport, local heights and roots, and writes under
// <CheckpointPrefix>_qc15. Genus, pairing dimension and point count are taken
// from the inputs, as in Xns29-QC/{C17,G19}/driver/qc_fresh.m.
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
MixedPrefix:=CheckpointPrefix cat "_qc15";
WorkN:=15;
// Early stop (no certificate change): too few digits after correspondence 1.
MinNcurrent:=10;
printf "MIXED15_START source_N=%o working_N=%o floor=%o read=%o write=%o\n",NN,WorkN,MinNcurrent,SourcePrefix,MixedPrefix;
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
  // Stage 2 restores the stage-1 data and never recomputes them.
  has_data,pre_data,data_origin:=QCReuseRead(SourcePrefix,"","data",1);
  error if not has_data,"G28_STAGE2: missing the stage-1 Coleman data; run qc40 first";
  coleman_restart:=false;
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
    // QCModAffine reads and validates the complete image checkpoint once.
    // The store must be its sole owner for release one row at a time.
  end if;
  printf "G28_QC_INPUTS patch=%o restored_coleman=%o restarted_coleman=%o standard_cup=%o algebra_inverse_digits=300\n",
    PatchName,has_data,coleman_restart,standard_cpm;
  printf "G28_QC_POLICY patch=%o adaptive=true algebra_correspondences=%o maximum_correspondences=%o pairing_dimension=%o all_nonbase_points=%o whole_correspondence_holdout=true good_disks=%o N=%o\n",
    PatchName,ncor,ncor,pairdim,npts,ExpectedGoodDisks,NN;
  zero_file:=MixedPrefix cat "_qc_zeroes.bin";
  good_pts,proven,bad_pts,data,fake_pts,bad_disks:=QCModAffine(Q,pp:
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
    // Run the production Hodge, Frobenius and height precision audits.
    height_algebra_inverse_method:="padic",height_algebra_inverse_digits:=300,
    cohomology_profile:=true,hodge_method:="hybrid",
    hodge_fallback_split:=false,hodge_validate:=true,
    hodge_max_prec:=Max(70,NN+30),allow_unverified_restores:=false,
    skip_dependent_correspondences:=false,
    checkpoint_prefix:=MixedPrefix,resume_checkpoint_prefix:=SourcePrefix,
    hecke_resume_checkpoint_prefix:=SourcePrefix,algebra_resume_checkpoint_prefix:=SourcePrefix,
    mixed_work_N:=WorkN,mixed_min_Ncurrent:=MinNcurrent,
    timing_file:=TimingFile,timing_label:=Label,
    qc_zeroes_output_file:=zero_file,
    qc_zeroes_text_file:=MixedPrefix cat "_qc_zeroes.txt");
  // The retained good-disk count must equal the independent cover.
  F:=Open(zero_file,"r"); zeroes:=ReadObject(F); delete F;
  assert zeroes[1] eq "QCMod_zeroes_v2" and zeroes[2] eq Q and zeroes[3] eq pp and zeroes[4] eq WorkN;
  // Accept an adaptive prefix only with the final fit/holdout certificate.
  // This checkpoint is written after the ordinary pairing finish succeeds.
  has_decision,decision:=QC_read_checkpoint(MixedPrefix,"adaptive_height_decision",1);
  assert has_decision and #decision eq 16;
  assert decision[1] eq "C17-adaptive-height-decision-v1";  // engine schema label
  assert decision[2] eq Q and decision[3] eq pp and decision[4] eq WorkN;
  // decision[5] = Ncorr, the certified precision of the correspondences.
  assert decision[5] ge 3 and decision[5] le WorkN and decision[6] eq ncor;
  assert decision[7] eq zeroes[7] and decision[7] ge 2 and decision[7] le ncor;
  assert decision[8]+1 eq decision[9] and decision[9] eq decision[7];
  assert #decision[10] eq npts;
  assert Seqset([<point[1],point[2]>:point in decision[10]]) eq
    Seqset([<point[1],point[2]>:point in adaptive_points]);
  assert decision[11] eq pairdim and decision[12] eq pairdim and decision[13] ge 3;
  assert #decision[14] eq pairdim and #Seqset(decision[14]) eq pairdim;
  assert &and[index ge 1 and index le npts*decision[8]:index in decision[14]];
  assert decision[15] eq [npts*decision[8]+i:i in [1..npts]] and decision[16];
  assert #zeroes[9] eq ExpectedGoodDisks;
  printf "G28_ADAPTIVE_CERTIFICATE verified=true patch=%o training_correspondences=%o holdout_correspondence=%o used_correspondences=%o rank=%o Ncorr=%o minimum_precision=%o\n",
    PatchName,decision[8],decision[9],decision[7],decision[12],decision[5],decision[13];
  assert #bad_pts eq 0 and #bad_disks eq 0;
  QC_write_checkpoint(MixedPrefix,"patch_result",
    <"Xns31-patch-result-v1",PatchName,Q,pp,WorkN,good_pts,proven,fake_pts,ExpectedGoodDisks>,1);
  result_ok,result_check:=QC_read_checkpoint(MixedPrefix,"patch_result",1);
  assert result_ok and #result_check eq 9;
  assert result_check[1] eq "Xns31-patch-result-v1";
  assert result_check[2] eq PatchName and result_check[3] eq Q;
  assert result_check[4] eq pp and result_check[5] eq WorkN;
  assert result_check[6] eq good_pts and result_check[7] eq proven;
  assert result_check[8] eq fake_pts and result_check[9] eq ExpectedGoodDisks;
  delete result_check;
  printf "G28_QC_RESULT patch=%o success=%o good_rational_points=%o remaining_candidates=%o covered_good_disks=%o\n",
    PatchName,proven,good_pts,#fake_pts,ExpectedGoodDisks;
  assert proven and #fake_pts eq 0;
  assert Seqset(good_pts) eq Seqset(PatchRationalPoints);
  printf "MIXED15_PASS source_N=%o working_N=%o Ncorr=%o disks=%o\n",NN,WorkN,decision[5],#zeroes[9];
  printf "G28_QC_DONE patch=%o p=%o N=%o total_cpu=%o total_wall=%o good_disks=%o rational_points=%o\n",
    PatchName,pp,WorkN,Cputime()-cpu0,Realtime()-wall0,ExpectedGoodDisks,#good_pts;
catch e
  printf "G28_QC_ERROR patch=%o cpu=%o wall=%o\n%o\n",
    PatchName,Cputime()-cpu0,Realtime()-wall0,e`Object;
end try;
