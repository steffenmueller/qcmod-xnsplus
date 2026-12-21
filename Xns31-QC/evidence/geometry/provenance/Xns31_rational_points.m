// X_ns^+(31), REFERENCE canonical model canonical/Xns31_canonical.m (P^27, 325 quadrics): the 8 rational CM points.
// RationalCMPoints[k] = <D, [x1..xg]> (primitive integer vector, first non-zero coordinate > 0).
// Found numerically (cm_numeric.py, not distributed: Eisenstein representation of the basis h_i evaluated at the
// Shimura-reciprocity translate of tau_D, 700 bits) and VERIFIED EXACTLY on every quadric (m1_verify.m, not distributed).
// D = -4 (N = 31) is an elliptic point of order 2: the point is given by the tau-derivatives of the h_i.
RationalCMPoints := [
<-4, [ 2, -1, 0, 0, -3, 0, 0, -2, 1, 2, 1, 2, -1, 2, -3, 1, -1, 0, 4, -1, -1, 0, -2, 1, -2, 0, -2, 2 ]>,
<-7, [ 1, 7, -2, 5, -18, 1, -14, -11, -4, -14, -13, 0, 0, -17, -7, -14, -16, 1, -7, -12, 15, -7, -13, -1, -8, -12, -7, -5 ]>,
<-8, [ 8, -15, 21, 4, 15, -10, -12, 2, 15, 14, 29, 2, 5, 4, 1, -6, -3, -7, 0, 8, -28, -7, 21, -22, 26, 19, 7, -26 ]>,
<-16, [ 22, 13, -12, -20, -13, -12, -2, -10, -13, -8, -21, -10, -25, -20, -5, -1, 15, 4, 0, -9, -15, 4, -12, 17, -6, -2, -4, 6 ]>,
<-19, [ 9, 1, 13, 14, -7, 9, -2, -6, -5, -2, 7, 0, 0, 2, -1, -2, 11, 9, -1, 16, 11, -1, 7, -9, 21, 16, -1, -14 ]>,
<-28, [ 21, 11, 28, -5, -42, -3, -16, -49, 20, -2, -13, 44, -14, -5, -9, -8, -4, 1, 31, -10, 35, 1, -3, -19, 14, -16, -1, 17 ]>,
<-67, [ 0, 1, -1, 1, 0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 1, 0, 1, 0, 1, 1, 0, -1, -1, 0, 0, 1, 0, 0 ]>,
<-163, [ 11, -16, -53, -7, -74, 11, 63, 3, -13, 1, 43, -31, 62, 30, -15, 125, -21, -51, 47, -8, -21, 47, -50, 20, -26, 23, -15, 38 ]>
];
