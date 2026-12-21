// The test curve has no algebra table: NodalOrder and the engine's balancing.
load "../QCMod/g28/initialize.m";
load "model_n19test.m";
load "../QCMod/g28/probe_body.m";
assert g28_probe_done;
n19_bases:=efr_model_bases(Q,pp:balance:=true,reduce_heights:=true,profile:=true,
  checkpoint_prefix:=CheckpointPrefix cat "_model");
n19_ok,n19_saved:=efr_prepare_read(CheckpointPrefix cat "_model","balanced_bases",
  <"qcmod-v2-model-v2",Q,pp,true,true>);
assert n19_ok and #n19_saved eq 6;
print "G28_BALANCED_CHECKPOINT_PASS";
printf "G28_BASES_DONE total_cpu=%o total_wall=%o mem_peak_MB=%o\n",
  Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20;
quit;
