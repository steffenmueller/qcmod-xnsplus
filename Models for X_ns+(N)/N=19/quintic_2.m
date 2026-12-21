// X_ns^+(19), genus8. Exact degree-five pencil and primitive generator.
// Geometric construction and field inverse certificates are separate.
Qx<x>:=PolynomialRing(Rationals());Qxy<y>:=PolynomialRing(Qx);
Q:=32*x^15 + 816*x^14 + 8144*x^13 + 96*x^12*y + 47572*x^12 + 1784*x^11*y + 183438*x^11 + 13260*x^10*y + 488622*x^10 + 104*x^9*y^2 + 56342*x^9*y + 920052*x^9 + 1356*x^8*y^2 + 151709*x^8*y + 1250717*x^8 + 6918*x^7*y^2 + 269004*x^7*y + 1262858*x^7 + 52*x^6*y^3 + 19140*x^6*y^2 + 323152*x^6*y + 968312*x^6 + 426*x^5*y^3 + 31168*x^5*y^2 + 271782*x^5*y + 559516*x^5 + 1250*x^4*y^3 + 30830*x^4*y^2 + 163876*x^4*y + 242800*x^4 + 12*x^3*y^4 + 1764*x^3*y^3 + 19598*x^3*y^2 + 68808*x^3*y + 76968*x^3 + 46*x^2*y^4 + 1224*x^2*y^3 + 7936*x^2*y^2 + 19496*x^2*y + 16584*x^2 + 44*x*y^4 + 466*x*y^3 + 1836*x*y^2 + 3272*x*y + 2320*x + y^5 + 13*y^4 + 68*y^3 + 184*y^2 + 264*y + 160;
CompactQ:=Q;
function GonalBaseY(a,b)
 return (16*a^12 - 44*a^11*b + 56*a^11 - 4*a^10*b^2 - 190*a^10*b + 60*a^10 + 36*a^9*b^3 + 10*a^9*b^2 - 222*a^9*b + 46*a^9 + 8*a^8*b^4 + 78*a^8*b^3 + 120*a^8*b^2 - 52*a^8*b + 34*a^8 - 62*a^7*b^3 + 183*a^7*b^2 + 79*a^7*b - 3*a^7 - 58*a^6*b^4 - 92*a^6*b^3 + 46*a^6*b^2 + 108*a^6*b - 24*a^6 - 3*a^5*b^4 + 22*a^5*b^3 - 44*a^5*b^2 + 13*a^5*b - 46*a^5 + 39*a^4*b^4 - 39*a^4*b^3 - 13*a^4*b^2 - 16*a^4*b - 30*a^4 - 34*a^3*b^4 + 40*a^3*b^3 - 34*a^3*b^2 + 3*a^3*b + 5*a^3 + 29*a^2*b^4 - 26*a^2*b^3 + 7*a^2*b^2 - 9*a^2*b + 4*a^2 - 13*a*b^4 + 17*a*b^3 - 5*a*b^2 - 2*a*b + 2*a + 2*b^4 - 4*b^3 + 4*b^2 + 2*b)/(4*a^9 + 8*a^8 - 9*a^7 - 16*a^6 + 6*a^5 + 7*a^4 + a^2 - a);
end function;
function CanonicalToPlane(v)
 d:=v[1]-v[4]-v[5]-v[6];
 a:=(-v[1]+v[2]+v[4]+v[6]+v[8])/d;
 b:=(v[1]+v[3]+v[7])/d;z:=GonalBaseY(a,b);
 return <a,z>;
end function;
function PlaneToGonal(u,w)
 a:=u;z:=w;
 b:=((192*a^18 + 4512*a^17 + 39600*a^16 + 199688*a^15 + 648420*a^14 + 1404822*a^13 + 2092530*a^12 + 2224628*a^11 + 1684877*a^10 + 739292*a^9 - 34960*a^8 - 235278*a^7 - 168645*a^6 - 9364*a^5 + 14092*a^4 + 9240*a^3 - 516*a^2 - 384*a - 16)/(128*a^15 + 32*a^14 - 1488*a^13 + 184*a^12 + 4984*a^11 - 4400*a^10 - 4568*a^9 + 11816*a^8 - 6304*a^7 - 8704*a^6 + 16720*a^5 - 12440*a^4 + 5096*a^3 - 1200*a^2 + 152*a - 8))*(z)^0 + ((480*a^15 + 7664*a^14 + 47504*a^13 + 161656*a^12 + 336864*a^11 + 448055*a^10 + 393758*a^9 + 213413*a^8 + 10928*a^7 - 76925*a^6 - 39622*a^5 - 4375*a^4 + 7976*a^3 + 1296*a^2 - 416*a - 36)/(128*a^15 + 32*a^14 - 1488*a^13 + 184*a^12 + 4984*a^11 - 4400*a^10 - 4568*a^9 + 11816*a^8 - 6304*a^7 - 8704*a^6 + 16720*a^5 - 12440*a^4 + 5096*a^3 - 1200*a^2 + 152*a - 8))*(z)^1 + ((384*a^12 + 3976*a^11 + 15424*a^10 + 30412*a^9 + 33869*a^8 + 21790*a^7 + 4873*a^6 - 8724*a^5 - 4895*a^4 + 158*a^3 + 1125*a^2 - 84*a - 28)/(128*a^15 + 32*a^14 - 1488*a^13 + 184*a^12 + 4984*a^11 - 4400*a^10 - 4568*a^9 + 11816*a^8 - 6304*a^7 - 8704*a^6 + 16720*a^5 - 12440*a^4 + 5096*a^3 - 1200*a^2 + 152*a - 8))*(z)^2 + ((120*a^9 + 680*a^8 + 1256*a^7 + 953*a^6 + 370*a^5 - 273*a^4 - 448*a^3 + 141*a^2 + 30*a - 9)/(128*a^15 + 32*a^14 - 1488*a^13 + 184*a^12 + 4984*a^11 - 4400*a^10 - 4568*a^9 + 11816*a^8 - 6304*a^7 - 8704*a^6 + 16720*a^5 - 12440*a^4 + 5096*a^3 - 1200*a^2 + 152*a - 8))*(z)^3 + ((12*a^6 + 22*a^5 + a^4 + 6*a^3 - 18*a^2 + 8*a - 1)/(128*a^15 + 32*a^14 - 1488*a^13 + 184*a^12 + 4984*a^11 - 4400*a^10 - 4568*a^9 + 11816*a^8 - 6304*a^7 - 8704*a^6 + 16720*a^5 - 12440*a^4 + 5096*a^3 - 1200*a^2 + 152*a - 8))*(z)^4;
 return <a,b>;
end function;

// BEGIN CERTIFIED CM POINT DATA
// All global CM points, parallel stable IDs and canonical normalized witnesses.
CMPointIDs:=["nsplus19-P001","nsplus19-P002","nsplus19-P003","nsplus19-P004","nsplus19-P005","nsplus19-P006","nsplus19-P007"];
CMDiscriminants:=[Integers()|-4,-7,-11,-16,-28,-43,-163];
CMCanonicalPoints:=[[Rationals()|0,0,1,-1,0,1,-1,0],[Rationals()|2,7,-12,-4,3,3,10,-4],[Rationals()|3,1,1,-6,-5,-5,-4,13],[Rationals()|2,-12,7,15,-16,3,-9,-4],[Rationals()|0,1,0,0,1,-1,0,0],[Rationals()|10,-3,-3,-1,-4,15,-7,-1],[Rationals()|2,0,0,-3,-1,0,0,3]];
CMProjectivePoints:=[[Rationals()|1,5,-1],[Rationals()|0,4,-1],[Rationals()|0,2,-1],[Rationals()|1,-21,1],[Rationals()|2,-12,-1],[Rationals()|1,-31,1],[Rationals()|9,-17,-27]];
CMRationalPointIDs:=["nsplus19-P001","nsplus19-P002","nsplus19-P003","nsplus19-P004","nsplus19-P005","nsplus19-P006","nsplus19-P007"];
CMRationalPointDiscriminants:=[Integers()|-4,-7,-11,-16,-28,-43,-163];
CMRationalPoints:=[[Rationals()|-1,-5],[Rationals()|0,-4],[Rationals()|0,-2],[Rationals()|1,-21],[Rationals()|-2,12],[Rationals()|1,-31],[Rationals()|-1/3,17/27]];
// Normalized infinity records: <ID,D,pole order of y,leading y/x^order>.
CMInfinityBranches:=[**];
// All global CM points at infinity:
//   None.
// END CERTIFIED CM POINT DATA
