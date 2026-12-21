// Verify the actual chart, then exercise both setup bodies on a small curve.
load "../../QCMod/g24/initialize.m";
load "model.m";
load "check_model.m";
load "../../QCMod/g24/zero_away.m";
assert Xns29HeightLevel eq 29 and Xns29HeightHeckePrime eq pp;
assert Xns29HeightGenus eq 24 and Xns29HeightPairingDimension eq 27;
assert #Xns29ZeroAwayPolynomials eq 15;
assert [Degree(f):f in Xns29ZeroAwayPolynomials] eq [6..20];
for f in Xns29ZeroAwayPolynomials do
  v:=Vector(Rationals(),[Coefficient(f,i):i in [0..20]]);
  assert IsZero(v*Transpose(Xns29HeightConstraintMatrix));
  assert Trace(Evaluate(f,Xns29T13)) eq 0;
  assert &and[Valuation(c,pp) ge 0:c in Coefficients(f)];
end for;
print "G24_HEIGHT_INPUT_PASS independent_zero_away=15 pairing_dimension=27";
load "../../QCMod/g24/preflight_quintic.m";
pp:=7;
CheckpointPrefix:=""; Stop:="symplectic"; N:="10";
load "../../QCMod/g24/probe_body.m";
assert g24_probe_done and integral;
load "setup_body.m";
assert g24_pilot_done and g24_rational_infinity and g24_cup_valid and integral and g eq 8;
print "G24_PREFLIGHT_PASS";
quit;
