SetColumns(0); SetSeed(1); SetNthreads(1);
if not assigned Phase then Phase:="manual"; end if;
if not assigned CheckpointPrefix then CheckpointPrefix:=""; end if;
if not assigned TimingFile then TimingFile:=""; end if;
if not assigned Label then Label:="g24_" cat Phase; end if;
if not assigned MemGB then MemGB:="0"; end if;
if not assigned Stop then Stop:="symplectic"; end if;
if not assigned N then N:="40"; end if;
if not assigned SaveStatic then SaveStatic:="true"; end if;
if not assigned ExpectedMagmaVersion then ExpectedMagmaVersion:="unbound"; end if;
v1,v2,v3:=GetVersion();
magma_version:=Sprintf("%o.%o.%o",v1,v2,v3);
printf "G24_MAGMA_VERSION=%o\n",magma_version;
if ExpectedMagmaVersion ne "unbound" and ExpectedMagmaVersion ne magma_version then
  error "G24_VERSION_MISMATCH: bound to Magma " cat ExpectedMagmaVersion cat ", running " cat magma_version;
end if;
mem:=StringToInteger(MemGB);
if mem gt 0 then SetMemoryLimit(mem*2^30); end if;
printf "G24_PARAMS phase=%o N=%o stop=%o memgb=%o save_static=%o checkpoint_prefix=%o\n",
  Phase,N,Stop,mem,SaveStatic,#CheckpointPrefix gt 0 select CheckpointPrefix else "(none)";

// Library loads are relative to QCMod. Restore the patch working directory
// before evaluating its inputs or reading/writing any checkpoints.
patch_driver_dir := GetCurrentDirectory();
ChangeDirectory("../../QCMod");
load "proof_assembly/qc_modular.m";
ChangeDirectory(patch_driver_dir);
