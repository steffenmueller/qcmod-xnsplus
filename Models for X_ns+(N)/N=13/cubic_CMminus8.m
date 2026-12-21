// Exact geometric coordinates: original cubic vector = H * [X:Y:Z].
Rx<x>:=PolynomialRing(Rationals());Rxy<y>:=PolynomialRing(Rx);
Q:=1*y^3-1*x^2*y^2+1*y^2+3*x^3*y+2*x^2*y-1*x^4+1*x^3+3*x^2+1*x;
H:=Matrix(Rationals(),3,3,[-1,1,0,0,-1,-1,-1,0,0]);

// BEGIN CERTIFIED CM POINT DATA
// Complete rational CM list, ordered as CM_points.txt.
CMPointIDs:=["nsplus13-P001", "nsplus13-P002", "nsplus13-P003", "nsplus13-P004", "nsplus13-P005", "nsplus13-P006", "nsplus13-P007"];
CMDiscriminants:=[Integers()|-7,-67,-11,-163,-8,-28,-19];
CMProjectivePoints:=[[Rationals()|1,1,-1],[Rationals()|1,0,-1],[Rationals()|0,1,-1],[Rationals()|2,3,-5],[Rationals()|0,1,0],[Rationals()|1,-1,-1],[Rationals()|0,0,1]];
CMRationalPointIDs:=["nsplus13-P001", "nsplus13-P002", "nsplus13-P003", "nsplus13-P004", "nsplus13-P006", "nsplus13-P007"];
CMRationalPointDiscriminants:=[Integers()|-7,-67,-11,-163,-28,-19];
CMRationalPoints:=[[Rationals()|-1,-1],[Rationals()|-1,0],[Rationals()|0,-1],[Rationals()|-2/5,-3/5],[Rationals()|-1,1],[Rationals()|0,0]];
// All rational CM points at infinity (Z=0, including the projection centre):
// D=-8, nsplus13-P005, [0:1:0]
// END CERTIFIED CM POINT DATA
