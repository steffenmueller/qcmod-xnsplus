// Zero-away operators at level 19, T_7 (LocalHeights AnnihilatingPolynomials(19,7,5)), monic.
HeightLevel:=19; HeightHeckePrime:=7; HeightGenus:=8; HeightPairingDimension:=10;
HeightPolynomialRing<t>:=PolynomialRing(Rationals());
HeightPolynomials:=[t^2+7*t-2,t^3+3*t^2-3*t-5,t^4+6*t^3+t^2+2*t-2,t^5+4*t^4+t^3-6*t^2-2*t-6];
// Minimal polynomial of T_7 on S_2(361)^{new,+} (LocalHeights_nsplus.m, ModularData(19,7)),
// for HECKE_MINPOLY_CERTIFICATE.
HeightMinimalPolynomial:=HeightPolynomialRing![3,-22,40,1,-16,1,1];
