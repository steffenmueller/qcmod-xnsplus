// Exact geometric coordinates: original cubic vector = H * [X:Y:Z].
Rx<x>:=PolynomialRing(Rationals());Rxy<y>:=PolynomialRing(Rx);
Q:=1*y^3+4*x^2*y^2-1*y^2-1*x^3*y+5*x^2*y+5*x*y+1*y-2*x^4-1*x^3+4*x^2+4*x+1;
H:=Matrix(Rationals(),3,3,[0,1,0,-1,-1,-1,-2,1,-1]);

// BEGIN CERTIFIED CM POINT DATA
// Complete rational CM list, ordered as CM_points.txt.
CMPointIDs:=["nsplus13-P001", "nsplus13-P002", "nsplus13-P003", "nsplus13-P004", "nsplus13-P005", "nsplus13-P006", "nsplus13-P007"];
CMDiscriminants:=[Integers()|-7,-67,-11,-163,-8,-28,-19];
CMProjectivePoints:=[[Rationals()|1,0,-1],[Rationals()|0,1,0],[Rationals()|2,1,-3],[Rationals()|6,1,-9],[Rationals()|1,1,-1],[Rationals()|1,2,-1],[Rationals()|1,0,-2]];
CMRationalPointIDs:=["nsplus13-P001", "nsplus13-P003", "nsplus13-P004", "nsplus13-P005", "nsplus13-P006", "nsplus13-P007"];
CMRationalPointDiscriminants:=[Integers()|-7,-11,-163,-8,-28,-19];
CMRationalPoints:=[[Rationals()|-1,0],[Rationals()|-2/3,-1/3],[Rationals()|-2/3,-1/9],[Rationals()|-1,-1],[Rationals()|-1,-2],[Rationals()|-1/2,0]];
// All rational CM points at infinity (Z=0, including the projection centre):
// D=-67, nsplus13-P002, [0:1:0]
// END CERTIFIED CM POINT DATA
