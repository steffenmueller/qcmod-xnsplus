// Instrumentation only. Magma's native profiler times every function,
// procedure, map and intrinsic call, including routines without hand timers.
// Node times are inclusive and cumulative. Do not add parent and child times.
// Keep profiling enabled during snapshots: this installed Magma resets counters
// on a fresh SetProfile(true). Reporting CPU is separately logged.
// Profiling/reporting overhead must be distinguished from production timings.
procedure QCNativeSnapshot(tag)
  if not GetProfile() then return; end if;
  t := Cputime();
  try
    G := ProfileGraph();
    F := Open("../native_profiles/" cat tag cat ".tsv", "w");
    fprintf F,"node\tname\tinclusive_seconds\tcalls\n";
    for v in Vertices(G) do
      L := Label(v);
      fprintf F,"%o\t%o\t%o\t%o\n",Index(v),L`Name,L`Time,L`Count;
    end for;
    delete F;
    if tag eq "final" or tag eq "failure" then
      ProfileHTMLOutput(G,"../native_profiles/" cat tag);
      ProfilePrintByTotalTime(G:Max:=40);
    end if;
    printf "NATIVE_PROFILE_SNAPSHOT tag=%o nodes=%o reporting_cpu=%o\n",
      tag,#Vertices(G),Cputime(t);
  catch e;
    printf "WARNING: native profile export failed: %o\n",e`Object;
  end try;
end procedure;
