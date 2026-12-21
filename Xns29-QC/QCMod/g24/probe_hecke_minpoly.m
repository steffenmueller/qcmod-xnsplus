// Read-only certificate for a saved Hecke result. The recognised operator T_q
// stored by QCReuseHecke (file <prefix>_hecke_result_v1.bin) must satisfy the
// modular-symbols minimal polynomial Xns29T13MinimalPolynomial from
// zero_away.m modulo p^Ncorr, where Ncorr = N + min(loss,0) is the
// correspondence precision that run certified. The probe also checks that the
// saved equation, prime, Hecke prime and annihilating polynomials are this
// patch's inputs, and that the trace is twice the modular trace. Nothing is
// written. Run from a patch driver directory (C17/driver or G19/driver):
//   magma -b HeckeCheckpoint:=/path/to/<prefix>_hecke_result_v1.bin ../../QCMod/g24/probe_hecke_minpoly.m
// PASS marker: XNS29_HECKE_MINPOLY_PROBE_PASS. Any failed check is an error.
if not assigned HeckeCheckpoint then
  error "set HeckeCheckpoint:=<path to a *_hecke_result_v1.bin file>";
end if;
load "../../QCMod/g24/initialize.m";
load "model.m";
load "../../QCMod/g24/zero_away.m";
t0:=Cputime();
assert Xns29HeightLevel eq 29 and Xns29HeightGenus eq 24;
if not QC_algebra_file_action(HeckeCheckpoint,"verify","") then
  error "HECKE_MINPOLY_PROBE: checkpoint not found: " cat HeckeCheckpoint;
end if;
// Same layout as QCReuseHecke: header, the 12 context values, then [*Zs,T,loss*].
F:=Open(HeckeCheckpoint,"r");
header:=ReadObject(F);
assert header eq <"QCMod-height-algebra-row-fields-v1",12>;
context:=[* *];
for i in [1..12] do Append(~context,QC_algebra_read_value(F));end for;
value:=QC_algebra_read_value(F);
delete F;
assert context[1] eq "C17-Hecke-result-v1";
coeffs:=func<f|[Eltseq(c):c in Eltseq(f)]>;
assert coeffs(context[2]) eq coeffs(Q);
pp:=context[3];q:=context[4];NN:=context[5];
assert pp eq 13 and q eq Xns29HeightHeckePrime;
assert #context[12] eq #Xns29ZeroAwayPolynomials;
assert &and[Eltseq(context[12][i]) eq Eltseq(Xns29ZeroAwayPolynomials[i]):i in [1..#Xns29ZeroAwayPolynomials]];
assert Type(value) eq List and #value eq 3;
Zs:=value[1];T:=value[2];loss:=value[3];
assert #Zs eq #Xns29ZeroAwayPolynomials and Nrows(T) eq 48 and Ncols(T) eq 48;
Ncorr:=NN+Minimum(loss,0);
printf "HECKE_MINPOLY_PROBE patch=%o checkpoint=%o p=%o q=%o N=%o loss=%o Ncorr=%o correspondences=%o\n",
  PatchName,HeckeCheckpoint,pp,q,NN,loss,Ncorr,#Zs;
ok,residual:=QCHeckeMinimalPolynomialCertificate(T,Xns29T13MinimalPolynomial,pp,Ncorr:
  label:=Sprintf("T%o",q));
assert ok;
// The true operator on H^1 has trace 2(p+1-#X(F_p)), twice the modular trace.
trace_expected:=2*Trace(Xns29T13);
trace_ok:=Trace(T) eq trace_expected or Valuation(Trace(T)-trace_expected,pp) ge Ncorr;
printf "HECKE_TRACE saved=%o expected=%o pass=%o\n",Trace(T),trace_expected,trace_ok;
error if not trace_ok,"HECKE_MINPOLY_PROBE: the saved trace is not the modular trace at the certified precision";
printf "XNS29_HECKE_MINPOLY_PROBE_PASS patch=%o p=%o q=%o Ncorr=%o degree=%o residual_valuation=%o cpu=%o\n",
  PatchName,pp,q,Ncorr,Degree(Xns29T13MinimalPolynomial),residual,Cputime()-t0;
quit;
