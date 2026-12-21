// Coordinates: original homogeneous vector = H * new vector.
Rx<x>:=PolynomialRing(Rationals()); Rxy<y>:=PolynomialRing(Rx);
Q:=1*y^3 - 25/4*x^2*y^2 + 3*x^1*y^2 + 233/4*x^3*y^1 - 50*x^2*y^1 + 13*x^1*y^1 - 1*y^1 + 4*x^4 - 9/4*x^3 + 1/4*x^2;
H:=Matrix(Rationals(),3,3,[1,2,0,1,-2,0,-3,1,1]);

// BEGIN CERTIFIED CM POINT DATA
// Complete rational CM list; stable IDs match CM_points.txt.
// CMProjectivePoints are on the smooth quartic homogenization of Q.
// All seven points are included, even when affine coordinates are undefined.
CMPointIDs:=["nsplus13-P001","nsplus13-P002","nsplus13-P003","nsplus13-P004","nsplus13-P005","nsplus13-P006","nsplus13-P007"];
CMDiscriminants:=[Integers()|-7,-67,-11,-163,-8,-28,-19];
CMProjectivePoints:=[[Rationals()|0,0,1],[Rationals()|0,1,1],[Rationals()|2,1,5],[Rationals()|6,-1,11],[Rationals()|0,1,-1],[Rationals()|0,1,0],[Rationals()|2,-1,7]];
// CMRationalPoints lists the affine points, in the following parallel order.
CMRationalPointIDs:=["nsplus13-P001","nsplus13-P002","nsplus13-P003","nsplus13-P004","nsplus13-P005","nsplus13-P007"];
CMRationalPointDiscriminants:=[Integers()|-7,-67,-11,-163,-8,-19];
CMRationalPoints:=[[Rationals()|0,0],[Rationals()|0,1],[Rationals()|2/5,1/5],[Rationals()|6/11,-1/11],[Rationals()|0,-1],[Rationals()|2/7,-1/7]];
// All rational CM points at infinity (Z=0; these are x-poles):
//   D=-28, nsplus13-P006, [X:Y:Z]=[0:1:0]
// END CERTIFIED CM POINT DATA
