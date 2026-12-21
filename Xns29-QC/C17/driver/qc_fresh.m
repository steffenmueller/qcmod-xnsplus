// Public cold-start and continuation entry for C17m3m4 at p=13.
// The launcher first runs the frozen basis probe and symplectic setup.
load "../../QCMod/g24/initialize.m";
load "model.m";
load "check_model.m";
load "../../QCMod/g24/zero_away.m";
NN:=StringToInteger(N);
assert NN eq 40 and pp eq 13 and #CheckpointPrefix gt 0;
assert Xns29HeightLevel eq 29 and Xns29HeightHeckePrime eq pp;
assert Xns29HeightGenus eq 24 and Xns29HeightPairingDimension eq 27;
assert #Xns29ZeroAwayPolynomials eq 15;
RecoveryPrefix:=CheckpointPrefix cat "_qc";
cpu0:=Cputime(); wall0:=Realtime();
try
  // The setup gate is tied to the equation, prime, precision and exact basis.
  found,ready:=QC_read_checkpoint(CheckpointPrefix,"pilot_ready",1);
  assert found and #ready eq 9 and ready[1] eq "Xns29-p13-pilot-ready-v2";
  assert ready[2] eq Q and ready[3] eq pp and ready[4] eq NN;
  // This standalone bundle requires the unramified rational-trace route.
  assert ready[5] and ready[6] and ready[8] and ready[9] eq "rational-trace";
  pre_setup,pre_h1_ambient:=QCReuseH1Pair(CheckpointPrefix,1);
  assert pre_setup`basis eq ready[7];
  V14CheckSuppliedStatic(pre_setup,Q,pp,NN,"p13 pilot H1",false);
  assert pre_setup`g eq 24 and not pre_setup`useU and not pre_setup`useY;
  has_static,pre_static,static_origin:=QCReuseRead(CheckpointPrefix,"","cohomology_static",1);
  if not has_static then pre_static:=pre_setup; end if;
  has_cpm,pilot_cpm:=QC_read_checkpoint(CheckpointPrefix,"pilot_cpm",1);
  assert has_cpm and pilot_cpm[1] eq pre_setup`basis;
  pre_cpm:=pilot_cpm[2];
  assert Nrows(pre_cpm) eq 48 and Ncols(pre_cpm) eq 48;
  assert Rank(pre_cpm) eq 48 and pre_cpm eq -Transpose(pre_cpm);
  assert IsZero(Submatrix(pre_cpm,1,1,24,24));
  // Recompute Coleman data if they have not been committed for these inputs.
  has_data,pre_data,origin:=QCReuseRead(RecoveryPrefix,"","data",1);
  b0:=[]; b1:=[]; pre_images:=0;
  if has_data then
    assert pre_data`Q eq Q and pre_data`p eq pp and pre_data`N eq NN and pre_data`g eq 24;
    J:=ZeroMatrix(Rationals(),48,48);
    for i in [1..24] do J[i,24+i]:=1; J[24+i,i]:=-1; end for;
    // Match the exact input of the cold Hecke computation, which supplies
    // basis0,basis1 only when it changes the initial cup-product basis.
    if pre_cpm ne J then
      ok,b0,origin:=QCReuseRead(RecoveryPrefix,"","basis0",1);
      assert ok and #b0 eq 24;
      ok,b1,origin:=QCReuseRead(RecoveryPrefix,"","basis1",1);
      assert ok and #b1 eq 24;
      assert QC_exact_basis_block_matches(pre_data`basis,b0,1);
      assert QC_exact_basis_block_matches(pre_data`basis,b1,25);
    else
      assert pre_data`basis[1..48] eq pre_setup`basis;
    end if;
    pre_cpm:=J;
    // Bind the saved Coleman data to the independently computed geometry.
    assert pre_static`Q eq Q and pre_static`p eq pp and pre_static`N eq NN;
    assert pre_static`g eq pre_data`g and pre_static`r eq pre_data`r;
    assert pre_static`Delta eq pre_data`Delta and pre_static`s eq pre_data`s;
    assert pre_static`W0 eq pre_data`W0 and pre_static`Winf eq pre_data`Winf;
    assert pre_static`G0 eq pre_data`G0 and pre_static`Ginf eq pre_data`Ginf;
    assert pre_static`e0 eq pre_data`e0 and pre_static`einf eq pre_data`einf;
    assert pre_static`delta eq pre_data`delta;
    // QCModAffine validates the embedded setup, including its inverses,
    // once. These comparisons preserve the independent static binding.
    pre_static:=pre_data`cohomology_setup;
    pre_setup:=0; pre_h1_ambient:=0; ready:=0; pilot_cpm:=0;
    ok,pre_images,origin:=QCReuseRead(RecoveryPrefix,"","frob_basis_images",1);
    if ok then
      accepted,images:=QC_frob_basis_images_from_checkpoint(pre_images,pre_data,24);
      assert accepted and #images ge 48; delete images;
    end if;
  end if;
  adaptive_points:=[point:point in PatchRationalPoints | point ne PatchBasePoint];
  assert #PatchRationalPoints eq 7 and #adaptive_points eq 6;
  assert #Seqset([<point[1],point[2]>:point in adaptive_points]) eq 6;
  printf "G24_QC_POLICY patch=%o adaptive=true algebra_correspondences=15 maximum_correspondences=15 pairing_dimension=27 all_nonbase_points=%o whole_correspondence_holdout=true good_disks=%o N=%o\n",
    PatchName,adaptive_points,ExpectedGoodDisks,NN;
  zero_file:=RecoveryPrefix cat "_qc_zeroes.bin";
  good_pts,proven,bad_pts,data,fake_pts,bad_disks:=QCModAffine(Q,pp:
    N:=NN,prec:=2*NN,printlevel:=1,hecke_prime:=13,
    rational_points:=PatchRationalPoints,base_point:=PatchBasePoint,
    polys:=Xns29ZeroAwayPolynomials,
    hecke_minimal_polynomial:=Xns29T13MinimalPolynomial,
    number_of_correspondences:=15,number_of_height_correspondences:=15,
    height_pairing_basis_method:="equivariant",splitting_kernel_dimension:=27,splitting_exact_first:=false,
    height_pairing_training_points:=[],
    height_pairing_holdout_points:=[],height_pairing_holdout_rows:=[],
    height_pairing_max_points:=0,height_pairing_min_heldout:=1,
    height_pairing_adaptive_holdout:=true,
    height_pairing_min_precision:=3,
    qp_only_good_disks:=true,qp_allow_expensive_minpoly_lift:=false,
    qp_max_lift_attempts:=2,
    precomputed_cohomology_static:=pre_static,
    precomputed_cohomology_setup:=pre_setup,
    precomputed_h1_ambient_basis:=pre_h1_ambient,
    precomputed_data:=pre_data,precomputed_frob_basis_images:=pre_images,
    basis0:=b0,basis1:=b1,
    precomputed_cpm:=pre_cpm,recovery_reuse:=true,
    height_algebra_inverse_method:="padic",height_algebra_inverse_digits:=300,
    cohomology_profile:=true,hodge_method:="hybrid",
    hodge_fallback_split:=false,hodge_validate:=true,
    hodge_max_prec:=Max(70,NN+30),allow_unverified_restores:=false,
    skip_dependent_correspondences:=false,
    checkpoint_prefix:=RecoveryPrefix,
    timing_file:=TimingFile,timing_label:=Label,
    qc_zeroes_output_file:=zero_file,
    qc_zeroes_text_file:=RecoveryPrefix cat "_qc_zeroes.txt");
  // Check that the retained good-disk count equals the independent cover.
  F:=Open(zero_file,"r"); zeroes:=ReadObject(F); delete F;
  assert zeroes[1] eq "QCMod_zeroes_v2" and zeroes[2] eq Q and zeroes[3] eq pp and zeroes[4] eq NN;
  // Accept an adaptive prefix only with the final fit/holdout certificate.
  // This checkpoint is written after the ordinary pairing finish succeeds.
  has_decision,decision:=QC_read_checkpoint(RecoveryPrefix,"adaptive_height_decision",1);
  assert has_decision and #decision eq 16;
  assert decision[1] eq "C17-adaptive-height-decision-v1";
  assert decision[2] eq Q and decision[3] eq pp and decision[4] eq NN;
  assert decision[5] eq 37 and decision[6] eq 15;
  assert decision[7] eq zeroes[7] and decision[7] ge 2 and decision[7] le 15;
  assert decision[8]+1 eq decision[9] and decision[9] eq decision[7];
  assert #decision[10] eq 6;
  assert Seqset([<point[1],point[2]>:point in decision[10]]) eq
    Seqset([<point[1],point[2]>:point in adaptive_points]);
  assert decision[11] eq 27 and decision[12] eq 27 and decision[13] ge 3;
  assert #decision[14] eq 27 and #Seqset(decision[14]) eq 27;
  assert &and[index ge 1 and index le 6*decision[8]:index in decision[14]];
  assert decision[15] eq [6*decision[8]+i:i in [1..6]] and decision[16];
  assert #zeroes[9] eq ExpectedGoodDisks;
  printf "C17_ADAPTIVE_CERTIFICATE verified=true training_correspondences=%o holdout_correspondence=%o used_correspondences=%o rank=27 minimum_precision=%o\n",
    decision[8],decision[9],decision[7],decision[13];
  assert #bad_pts eq 0 and #bad_disks eq 0;
  QC_write_checkpoint(RecoveryPrefix,"patch_result",
    <"Xns29-p13-patch-result-v1",PatchName,Q,pp,NN,good_pts,proven,fake_pts,ExpectedGoodDisks>,1);
  result_ok,result_check:=QC_read_checkpoint(RecoveryPrefix,"patch_result",1);
  assert result_ok and #result_check eq 9;
  assert result_check[1] eq "Xns29-p13-patch-result-v1";
  assert result_check[2] eq PatchName and result_check[3] eq Q;
  assert result_check[4] eq pp and result_check[5] eq NN;
  assert result_check[6] eq good_pts and result_check[7] eq proven;
  assert result_check[8] eq fake_pts and result_check[9] eq ExpectedGoodDisks;
  delete result_check;
  printf "G24_QC_RESULT patch=%o success=%o good_rational_points=%o remaining_candidates=%o covered_good_disks=%o\n",
    PatchName,proven,good_pts,#fake_pts,ExpectedGoodDisks;
  assert proven and #fake_pts eq 0;
  assert Seqset(good_pts) eq Seqset(PatchRationalPoints);
  printf "G24_QC_DONE patch=%o p=%o N=%o total_cpu=%o total_wall=%o good_disks=%o\n",
    PatchName,pp,NN,Cputime()-cpu0,Realtime()-wall0,ExpectedGoodDisks;
catch e
  printf "G24_QC_ERROR patch=%o cpu=%o wall=%o\n%o\n",
    PatchName,Cputime()-cpu0,Realtime()-wall0,e`Object;
end try;
quit;
