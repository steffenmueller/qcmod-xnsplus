// All eight known rational points (CM discriminants in the IDs); eight distinct good disks at 13.
// Base point: D=-4, (x,y)=(0,235). The other seven are fitting points; the holdout is a whole correspondence.
PatchPointIDs:=["CM-4","CM-7","CM-8","CM-16","CM-19","CM-28","CM-67","CM-163"];
PatchRationalPoints:=[[Rationals()|0,235],[Rationals()|-1/3,-305/9],[Rationals()|-1/3,46/3],[Rationals()|-2/3,193/3],[Rationals()|-1/2,493/4],[Rationals()|-1,83],[Rationals()|-2/3,-25/27],[Rationals()|-2,-1646]];
PatchBasePoint:=PatchRationalPoints[1];
PatchBasePointID:=PatchPointIDs[1];
