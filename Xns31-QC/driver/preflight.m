// Verify the actual chart and height inputs, then exercise the engine's basis
// and setup bodies on a small curve (no checkpoints are written).
load "../QCMod/g28/initialize.m";
load "model_u35.m";
load "../QCMod/g28/check_model.m";
load "height_u35.m";
assert pp eq 13 and HeightLevel eq 31 and HeightHeckePrime eq pp;
assert HeightGenus eq ExpectedGenus and HeightPairingDimension eq 28;
assert #Xns31ZeroAwayPolynomials eq 25 and [Degree(f):f in Xns31ZeroAwayPolynomials] eq [3..27];
assert #HeightPolynomials eq 15 and [Degree(f):f in HeightPolynomials] eq [3..17];
for f in Xns31ZeroAwayPolynomials do
  v:=Vector(Rationals(),[Coefficient(f,i):i in [0..27]]);
  assert IsZero(v*Transpose(HeightConstraintMatrix));
  assert Trace(Evaluate(f,HeightT)) eq 0 and LeadingCoefficient(f) eq 1;
  assert &and[Valuation(c,pp) ge 0:c in Coefficients(f)];
end for;
assert Degree(MinimalPolynomial(HeightT)) eq 28 and -Trace(HeightT)+pp+1 eq ExpectedGoodDisks;
print "G28_HEIGHT_INPUT_PASS independent_zero_away=25 used=15 pairing_dimension=28";
load "model_n19test.m";
CheckpointPrefix:=""; Stop:="symplectic"; N:="10";
load "../QCMod/g28/probe_body.m";
assert g28_probe_done and integral;
load "../QCMod/g28/setup_body.m";
assert g28_setup_done and g28_rational_infinity and g28_cup_valid and integral and g eq 8;
print "G28_PREFLIGHT_PASS";
quit;
