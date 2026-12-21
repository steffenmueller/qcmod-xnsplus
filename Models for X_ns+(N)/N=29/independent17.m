// Independent degree17 pencil x_new=z_old+a*x_old, y_new=x_old, with a=1.
Qx<x>:=PolynomialRing(Rationals());Qxy<y>:=PolynomialRing(Qx);
Q:=y^17 + (34*x + 32)*y^16 + (349*x^2 + 898*x + 613)*y^15 + (726*x^3 + 5548*x^2 + 9526*x + 5215)*y^14 + (-3730*x^4 - 13232*x^3 - 3842*x^2 + 18942*x + 14441)*y^13 + (-3409*x^5 - 29047*x^4 - 112808*x^3 - 145362*x^2 - 52135*x + 11053)*y^12 + (22544*x^6 + 98986*x^5 + 248089*x^4 + 249220*x^3 + 109593*x^2 + 85893*x + 64722)*y^11 + (-30000*x^7 - 95090*x^6 - 183901*x^5 - 160924*x^4 - 199395*x^3 - 332599*x^2 - 153589*x + 20109)*y^10 + (18073*x^8 + 33195*x^7 + 8840*x^6 + 38977*x^5 + 205923*x^4 + 172021*x^3 - 152297*x^2 - 139588*x + 360)*y^9 + (-5108*x^9 + 1058*x^8 + 64421*x^7 - 37207*x^6 - 5747*x^5 + 514479*x^4 + 638921*x^3 + 274396*x^2 + 177190*x + 105552)*y^8 + (496*x^10 - 2691*x^9 - 42313*x^8 + 56899*x^7 - 195771*x^6 - 796974*x^5 - 460025*x^4 - 198454*x^3 - 616066*x^2 - 444128*x - 58912)*y^7 + (27*x^11 + 303*x^10 + 12935*x^9 - 34469*x^8 + 181114*x^7 + 409370*x^6 - 109235*x^5 + 50712*x^4 + 909179*x^3 + 622526*x^2 - 28982*x - 78084)*y^6 + (-3*x^12 + 17*x^11 - 1713*x^10 + 9162*x^9 - 66539*x^8 - 38533*x^7 + 280402*x^6 - 12856*x^5 - 645370*x^4 - 214925*x^3 + 405730*x^2 + 260948*x + 25952)*y^5 + (2*x^12 - x^11 - 696*x^10 + 7360*x^9 - 34068*x^8 - 131271*x^7 + 14493*x^6 + 185304*x^5 - 221147*x^4 - 564331*x^3 - 286534*x^2 - 6900*x + 17200)*y^4 + (15*x^12 - 18*x^11 + 1224*x^10 + 9160*x^9 + 22926*x^8 - 8729*x^7 + 366*x^6 + 204396*x^5 + 310498*x^4 + 109074*x^3 - 56348*x^2 - 40616*x - 4288)*y^3 + (-5*x^12 - 185*x^11 + 99*x^10 - 535*x^9 + 4171*x^8 - 3166*x^7 - 55148*x^6 - 75811*x^5 - 4566*x^4 + 47488*x^3 + 25880*x^2 + 1456*x - 1216)*y^2 + (-18*x^12 - 174*x^11 - 257*x^10 - 1471*x^9 - 2291*x^8 + 3215*x^7 + 3838*x^6 - 10982*x^5 - 18228*x^4 - 7544*x^3 + 1312*x^2 + 1600*x + 256)*y - 3*x^12 - 23*x^11 - 13*x^10 - 63*x^9 + 124*x^8 + 2534*x^7 + 6896*x^6 + 8244*x^5 + 5080*x^4 + 1584*x^3 + 192*x^2;
CompactQ:=Q;
CompactToMonicScale:=Qx!1;
function OriginalCanonicalHomogeneousCompactMap(a)
x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24:=Explode(a);
// Load canonical_model.m first. x=f1/f0, y=f2/f0.
f0:=-x1 + x2 - x5 + x9 - x10 - x11 + x12 - x13 - x14 - x19 + x21 + x23;
f1:=-4*x2 + x3 + 4*x4 - 12*x5 - 3*x6 - 2*x7 + 6*x8 + x9 - 3*x10 - 3*x12 - x13 - 6*x14 - x15 + 4*x16 + 2*x18 - x19 - 2*x20 + x21 + 3*x23;
f2:=4*x1 + 3*x2 + 3*x3 - x4 - x6 - 2*x8 + x10 + 4*x11 - 4*x13 + 3*x14 - 2*x15 - 5*x16 - 2*x17 + 4*x19 + x21 - 3*x22 + 3*x23 + 2*x24;

Xnum:=(1)*(f0)+(1)*((f1-2*f0));Xden:=(-1)*(f0)+(0)*((f1-2*f0));
Znum:=f2+(0)*(f0)+(-1)*((f1-2*f0));Zden:=Xden;
return <Xnum,Xden,Znum,Xden>;
end function;

function CanonicalHomogeneousMap(a)
u,v,w,t:=Explode(OriginalCanonicalHomogeneousCompactMap(a));assert v eq t;return <w+(1)*u,v,u,v>;
end function;
function CanonicalHomogeneousCompactMap(a)
return CanonicalHomogeneousMap(a);
end function;
function CanonicalToPlane(a)
u,v,w,t:=Explode(CanonicalHomogeneousMap(a));return <u/v,w/t>;
end function;

// BEGIN CERTIFIED CM POINT DATA
// Factual global points, with stable IDs and canonical branch witnesses.
// Coordinates below refer to the monic Q(x,y).
CMPointIDs:=["nsplus29-P001", "nsplus29-P002", "nsplus29-P003", "nsplus29-P004", "nsplus29-P005", "nsplus29-P006", "nsplus29-P007", "nsplus29-P008"];
CMDiscriminants:=[Integers()|-3,-8,-11,-12,-19,-27,-43,-163];
CMCanonicalPoints:=[[Rationals()|10,0,-5,0,-2,-11,1,4,9,6,-2,8,-11,1,-1,8,10,-5,1,15,-2,-9,-12,-4],[Rationals()|6,-9,4,2,9,11,16,14,2,12,-11,5,-25,-8,5,-6,16,-8,4,-24,-11,4,0,-11],[Rationals()|6,-14,-7,14,9,9,-1,-24,4,1,1,10,-3,-32,-2,0,4,-2,12,-3,13,7,10,-1],[Rationals()|14,6,3,-6,-8,21,17,2,19,12,12,4,-7,-7,5,0,-10,5,-1,-7,-18,-3,4,-12],[Rationals()|9,1,6,3,-1,2,24,-8,3,-11,-2,-7,6,-12,-7,-9,24,-12,6,-7,-2,6,0,-2],[Rationals()|16,-24,1,15,-5,10,4,-11,15,3,19,23,1,-2,23,-16,4,-2,1,-6,19,30,0,-10],[Rationals()|7,3,16,-3,-4,-4,23,1,24,-23,6,2,11,11,17,0,24,-12,14,-18,-9,13,2,-6],[Rationals()|1,0,-8,5,7,-1,-10,0,-6,-3,1,0,1,-4,-4,0,-9,8,-2,2,8,-4,-1,2]];
CMProjectivePoints:=[[Rationals()|43,-12,-28],[Rationals()|1,1,0],[Rationals()|0,0,1],[Rationals()|1,0,0],[Rationals()|1,1,1],[Rationals()|1,0,-1],[Rationals()|4,1,-1],[Rationals()|12,14,-7]];
CMRationalPointIDs:=["nsplus29-P001", "nsplus29-P003", "nsplus29-P005", "nsplus29-P006", "nsplus29-P007", "nsplus29-P008"];
CMRationalPointDiscriminants:=[Integers()|-3,-11,-19,-27,-43,-163];
CMRationalPoints:=[[Rationals()|-43/28,3/7],[Rationals()|0,0],[Rationals()|1,1],[Rationals()|-1,0],[Rationals()|-4,-1],[Rationals()|-12/7,-2]];
// Infinity tuple: <stable ID, CM discriminant, ord(x), ord(y)>;
// CMCanonicalPoints supplies the exact point of the normalization.
CMInfinityBranches:=[*<"nsplus29-P002",-8,-1,-1>,<"nsplus29-P004",-12,-1,0>*];
// All global CM points at infinity in the monic presentation:
// nsplus29-P002, D=-8, plane [1:1:0], ord(x)=-1, ord(y)=-1; canonical ['6', '-9', '4', '2', '9', '11', '16', '14', '2', '12', '-11', '5', '-25', '-8', '5', '-6', '16', '-8', '4', '-24', '-11', '4', '0', '-11']
// nsplus29-P004, D=-12, plane [1:0:0], ord(x)=-1, ord(y)=0; canonical ['14', '6', '3', '-6', '-8', '21', '17', '2', '19', '12', '12', '4', '-7', '-7', '5', '0', '-10', '5', '-1', '-7', '-18', '-3', '4', '-12']
// CompactQ uses z=y/CompactToMonicScale(x) when the scale is present.
CMCompactProjectivePoints:=[[Rationals()|43,-12,-28],[Rationals()|1,1,0],[Rationals()|0,0,1],[Rationals()|1,0,0],[Rationals()|1,1,1],[Rationals()|1,0,-1],[Rationals()|4,1,-1],[Rationals()|12,14,-7]];
CMCompactRationalPointIDs:=["nsplus29-P001", "nsplus29-P003", "nsplus29-P005", "nsplus29-P006", "nsplus29-P007", "nsplus29-P008"];
CMCompactRationalPoints:=[[Rationals()|-43/28,3/7],[Rationals()|0,0],[Rationals()|1,1],[Rationals()|-1,0],[Rationals()|-4,-1],[Rationals()|-12/7,-2]];
// All global CM points at infinity in the compact presentation:
// nsplus29-P002, D=-8, plane [1:1:0], ord(x)=-1, ord(z)=-1; canonical ['6', '-9', '4', '2', '9', '11', '16', '14', '2', '12', '-11', '5', '-25', '-8', '5', '-6', '16', '-8', '4', '-24', '-11', '4', '0', '-11']
// nsplus29-P004, D=-12, plane [1:0:0], ord(x)=-1, ord(z)=0; canonical ['14', '6', '3', '-6', '-8', '21', '17', '2', '19', '12', '12', '4', '-7', '-7', '5', '0', '-10', '5', '-1', '-7', '-18', '-3', '4', '-12']
// END CERTIFIED CM POINT DATA
