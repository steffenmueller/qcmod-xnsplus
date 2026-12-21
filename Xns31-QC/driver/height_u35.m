// Generic names used by QCMod/g28/qc_body.m and the preflight.
load "../model/zero_away.m";
HeightLevel:=Xns31HeightLevel; HeightHeckePrime:=Xns31HeightHeckePrime;
HeightGenus:=Xns31HeightGenus; HeightPairingDimension:=Xns31HeightPairingDimension;
HeightT:=Xns31T13; HeightConstraintMatrix:=Xns31HeightConstraintMatrix;
HeightPolynomials:=Xns31ZeroAwayPolynomials[1..15];  // 15 of the 25, degrees 3..17
// Modular-symbols minimal polynomial of T_13, for HECKE_MINPOLY_CERTIFICATE.
HeightMinimalPolynomial:=Xns31T13MinimalPolynomial;
assert MinimalPolynomial(HeightT) eq HeightMinimalPolynomial;
