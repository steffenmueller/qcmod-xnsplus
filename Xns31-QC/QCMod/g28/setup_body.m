// Setup body. Loaded after g28/initialize.m and a model wrapper that defines Q
// (in Qxy), pp and PatchName.
//
// QCModAffine (proof_assembly/qc_modular.m) has no stop option, so this
// repeats its setup sequence with its defaults:
//   auxpolys -> cohomology_static_data (restored balanced bases, connection)
//   -> efr_infinity_context (required fast route) -> H1(X) basis and ambient
//   -> cup product -> symplectic basis and its integrality check.
// Each stage prints EF_BENCH start/end events and a G28_STAGE line with CPU,
// wall and Magma's own memory figures.
//
// Restart: with CheckpointPrefix set, efr_model_bases restores the balanced
// bases written by the bases phase (required here: without them the engine
// would silently start NodalOrder and balancing), and a saved
// cohomology_static or H1 record is restored and identity-checked.

NN:=StringToInteger(N);
assert Stop in {"efr9","symplectic"};
cpu0:=Cputime(); wall0:=Realtime();
procedure BenchStart(name)
  printf "EF_BENCH stage=%o event=start\n",name;
end procedure;
procedure BenchEnd(name,tcpu,twall,notes)
  printf "EF_BENCH stage=%o event=end cpu=%o wall=%o\n",name,Cputime()-tcpu,Realtime()-twall;
  printf "G28_STAGE name=%o cpu=%o wall=%o total_cpu=%o mem_now_MB=%o mem_peak_MB=%o %o\n",
    name,Cputime()-tcpu,Realtime()-twall,Cputime()-cpu0,
    GetMemoryUsage() div 2^20,GetMaximumMemoryUsage() div 2^20,notes;
end procedure;

pl:=1;
g28_setup_done:=false; g28_cup_valid:=false;
printf "G28_SETUP p=%o N=%o deg_y=%o deg_x=%o stop=%o\n",
  pp,NN,Degree(Q),Max([Degree(c):c in Coefficients(Q)]),Stop;
try
  BenchStart("auxpolys"); t:=Cputime(); w:=Realtime();
  r_aux,Delta_aux,s_aux:=auxpolys(Q);
  QCRecordTiming(TimingFile,Label,"auxpolys",0,Cputime()-t,pp,NN,0,"");
  BenchEnd("auxpolys",t,w,Sprintf("deg_r=%o",Degree(r_aux)));

  BenchStart("cohomology_static"); t:=Cputime(); w:=Realtime();
  found:=false;
  if #CheckpointPrefix gt 0 then
    found,static:=QC_read_checkpoint(CheckpointPrefix,"cohomology_static",pl);
  end if;
  if found then
    V14CheckSuppliedStatic(static,Q,pp,NN,"cohomology static checkpoint",false);
    print "G28_RESTORED stage=cohomology_static";
  else
    if #CheckpointPrefix gt 0 then
      bases_ok,bases_saved:=efr_prepare_read(CheckpointPrefix cat "_model","balanced_bases",
        <"qcmod-v2-model-v2",Q,pp,true,true>);
      if not bases_ok then
        error "G28_BASES_REQUIRED: the balanced_bases checkpoint is missing or unreadable; rerun the bases phase.";
      end if;
      delete bases_saved;
    end if;
    static:=cohomology_static_data(Q,pp,NN : printlevel:=pl,
      automatic_bases:=true,balance_bases:=true,reduce_basis_heights:=true,
      balance_repair:=true,balance_multimodular_kernel:=true,
      preparation_checkpoint_prefix:=#CheckpointPrefix gt 0 select CheckpointPrefix cat "_model" else "");
  end if;
  QCRecordTiming(TimingFile,Label,"cohomology_static",0,Cputime()-t,pp,NN,static`g,
    found select "restored" else "");
  BenchEnd("cohomology_static",t,w,Sprintf("g=%o restored=%o",static`g,found));
  if not found and SaveStatic eq "true" then
    BenchStart("write_static_checkpoint"); t:=Cputime(); w:=Realtime();
    QC_write_checkpoint(CheckpointPrefix,"cohomology_static",static,pl);
    BenchEnd("write_static_checkpoint",t,w,"");
  end if;
  g:=static`g;

  BenchStart("efr_infinity_context"); t:=Cputime(); w:=Realtime();
  infinity_context:=0;
  try
    infinity_context:=efr_infinity_context(static : profile:=true);
  catch infinity_error
    // One line, starting with a space: the launcher only treats errors at
    // the start of a line as failures.
    printf " Rational infinity path unavailable: %o\n",
      Join(Split(Sprint(infinity_error`Object),"\n")," ");
  end try;
  g28_rational_infinity:=not (infinity_context cmpeq 0);
  printf "EFR9_HODGE_GEOMETRY rational_infinity=%o method=hybrid\n",g28_rational_infinity;
  BenchEnd("efr_infinity_context",t,w,"");
  if not g28_rational_infinity then
    error "G28_FAST_INFINITY_REQUIRED: this chart requires the unramified rational-trace route; setup stopped before H1 or generic cup computation.";
  end if;
  print "G28_FAST_INFINITY_PASS method=rational-trace required=true";

  BenchStart("h1_basis_setup"); t:=Cputime(); w:=Realtime();
  has_h1,h1_setup:=QC_read_checkpoint(CheckpointPrefix,"h1_setup",pl);
  has_ambient,h1_ambient:=QC_read_checkpoint(CheckpointPrefix,"h1_ambient_basis",pl);
  if has_h1 and has_ambient then
    V14CheckSuppliedStatic(h1_setup,Q,pp,NN,"setup H1 checkpoint",false);
    assert not h1_setup`useU and not h1_setup`useY;
  else
  h1_setup,h1_ambient:=cohomology_setup_and_ambient_from_static(static :
    useU:=false,useY:=false,basis0:=[],basis1:=[],basis2:=[],printlevel:=pl,
    linear_algebra_method:="deferred",validate_linear_algebra:=false,
    prepared_residues:=true,finite_validation_method:="local",
    lattice_saturation:="p_local",differential_shortening_digits:=192,
    profile:=true,checkpoint:=QC_cohomology_checkpoints(CheckpointPrefix,"h1_internal","deferred",pl));
  QC_write_h1_bundle(CheckpointPrefix,h1_setup,h1_ambient,pl);
  end if;
  h1basis:=h1_setup`basis;
  QCRecordTiming(TimingFile,Label,"h1_basis_setup",0,Cputime()-t,pp,NN,g,"linear_algebra=deferred");
  BenchEnd("h1_basis_setup",t,w,Sprintf("forms=%o ambient=%o",#h1basis,
    Nrows(h1_ambient`basis_matrix)));

  if Stop eq "symplectic" then
    BenchStart("cup_product_matrix"); t:=Cputime(); w:=Realtime();
    cpm:=0;
    assert g28_rational_infinity;
    cpm,infinity_context:=efr_rational_trace_cup(infinity_context,h1basis : profile:=true);
    cpm_method:="rational-trace";
    assert Nrows(cpm) eq 2*g and Ncols(cpm) eq 2*g;
    assert Rank(cpm) eq 2*g and cpm eq -Transpose(cpm);
    assert IsZero(Submatrix(cpm,1,1,g,g));
    g28_cup_valid:=true;
    QCRecordTiming(TimingFile,Label,"cup_product_matrix",0,Cputime()-t,pp,NN,g,"method=" cat cpm_method);
    BenchEnd("cup_product_matrix",t,w,"method=" cat cpm_method);

    if not (cpm cmpeq 0) then
      BenchStart("symplectic_basis"); t:=Cputime(); w:=Realtime();
      J:=ZeroMatrix(Rationals(),2*g,2*g);
      for i in [1..g] do J[i,g+i]:=1; J[g+i,i]:=-1; end for;
      sympl_basis:=h1basis;
      if cpm ne J then
        coefficients:=symplectic_basis(cpm);
        newc:=[&+[coefficients[i,j]*h1basis[j] : j in [1..2*g]] : i in [1..g]];
        sympl_basis:=[h1basis[i] : i in [1..g]] cat newc;
      end if;
      // Check every component, including when the original basis is standard.
      integral:=&and[&and[Valuation(c,pp) ge 0 : c in
        &cat[Coefficients(wv[j]):j in [1..Degree(Q)]]] : wv in sympl_basis];
      QCRecordTiming(TimingFile,Label,"symplectic_basis",0,Cputime()-t,pp,NN,g,"");
      BenchEnd("symplectic_basis",t,w,Sprintf("standard=%o integral=%o",cpm eq J,integral));
      printf "G28_SYMPLECTIC standard=%o integral=%o\n",cpm eq J,integral;
      assert integral;
      QC_write_checkpoint(CheckpointPrefix,"setup_cpm",<h1basis,cpm>,pl);
      QC_write_checkpoint(CheckpointPrefix,"setup_ready",
        <"Xns31-setup-ready-v1",Q,pp,NN,g28_rational_infinity,integral,h1basis,g28_cup_valid,cpm_method>,pl);
    end if;
  end if;
  if #CheckpointPrefix gt 0 and Stop eq "symplectic" then
    // These files are mandatory inputs to the separate QC process. The core
    // writer treats checkpoints as optional, so require successful readback
    // before allowing the launcher to mark setup complete. Read one at a time.
    readback_ok,readback:=QC_read_checkpoint(CheckpointPrefix,"h1_setup",pl);
    assert readback_ok;
    assert readback`Q eq Q and readback`p eq pp and readback`N eq NN;
    assert readback`g eq g and not readback`useU and not readback`useY;
    assert readback`basis eq h1basis and readback`quo_map eq h1_setup`quo_map;
    delete readback;
    readback_ok,readback:=QC_read_checkpoint(CheckpointPrefix,"h1_ambient_basis",pl);
    assert readback_ok;
    assert readback`Q eq Q and readback`source_p eq pp;
    assert readback`dimH1X eq 2*g and not readback`source_useU and not readback`source_useY;
    assert readback`basis_matrix eq h1_ambient`basis_matrix;
    assert readback`quo_map eq h1_setup`quo_map;
    delete readback;
    readback_ok,readback:=QC_read_checkpoint(CheckpointPrefix,"setup_cpm",pl);
    assert readback_ok and #readback eq 2;
    assert readback[1] eq h1basis and readback[2] eq cpm;
    delete readback;
    readback_ok,readback:=QC_read_checkpoint(CheckpointPrefix,"setup_ready",pl);
    assert readback_ok and #readback eq 9;
    assert readback[1] eq "Xns31-setup-ready-v1";
    assert readback[2] eq Q and readback[3] eq pp and readback[4] eq NN;
    assert readback[5] eq g28_rational_infinity and readback[6];
    assert readback[7] eq h1basis and readback[8] and readback[9] eq cpm_method;
    delete readback;
    print "G28_REQUIRED_CHECKPOINTS_PASS";
  end if;
  printf "G28_SETUP_DONE g=%o total_cpu=%o total_wall=%o mem_peak_MB=%o\n",
    g,Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20;
  g28_setup_done:=true;
catch e
  printf "G28_SETUP_ERROR total_cpu=%o total_wall=%o mem_peak_MB=%o\n%o\n",
    Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20,e`Object;
end try;
