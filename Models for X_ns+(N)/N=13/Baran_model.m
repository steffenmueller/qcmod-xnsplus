// Exact geometric coordinates: original cubic vector = H * [X:Y:Z].
Rx<x>:=PolynomialRing(Rationals());Rxy<y>:=PolynomialRing(Rx);
Q:=1*y^3-1*x^2*y^2-1*x*y^2+5*x^3*y-8*x^2*y+5*x*y-1*y-5*x^4+13*x^3-11*x^2+3*x;
H:=Matrix(Rationals(),3,3,[2,-1,-1,-1,1,1,1,0,-1]);
// Baran, JNT145(2014), Table1.1; Cremona--Banwait(2013), section11.2.
// Literal published projective coordinates [U:V:W]; affine patch V+W=1.
// [U:V:W]=[Y:X:Z-X], hence x=V/(V+W), y=U/(V+W).
// Q(x,y)=-BaranQuartic(y,x,1-x). This patch has minimal dy=3,D=4.
BaranRing<U,V,W>:=PolynomialRing(Rationals(),3);
BaranQuartic:=(-V-W)*U^3+(2*V^2+W*V)*U^2+(-V^3+W*V^2-2*W^2*V+W^3)*U+2*W^2*V^2-3*W^3*V;
BaranToModel:=Matrix(Rationals(),3,3,[0,1,0,1,0,0,0,1,1]);
ModelToBaran:=BaranToModel^-1;
// Columns of each map act on homogeneous coordinate vectors.

// BEGIN CERTIFIED CM POINT DATA
// Complete rational CM list, ordered as CM_points.txt.
CMPointIDs:=["nsplus13-P001", "nsplus13-P002", "nsplus13-P003", "nsplus13-P004", "nsplus13-P005", "nsplus13-P006", "nsplus13-P007"];
CMDiscriminants:=[Integers()|-7,-67,-11,-163,-8,-28,-19];
CMProjectivePoints:=[[Rationals()|0,1,-1],[Rationals()|0,0,1],[Rationals()|1,0,1],[Rationals()|3,0,5],[Rationals()|0,1,0],[Rationals()|0,1,1],[Rationals()|1,1,1]];
CMRationalPointIDs:=["nsplus13-P001", "nsplus13-P002", "nsplus13-P003", "nsplus13-P004", "nsplus13-P006", "nsplus13-P007"];
CMRationalPointDiscriminants:=[Integers()|-7,-67,-11,-163,-28,-19];
CMRationalPoints:=[[Rationals()|0,-1],[Rationals()|0,0],[Rationals()|1,0],[Rationals()|3/5,0],[Rationals()|0,1],[Rationals()|1,1]];
// All rational CM points at infinity (Z=0, including the projection centre):
// D=-8, nsplus13-P005, [0:1:0]
// END CERTIFIED CM POINT DATA
