// Small end-to-end test curve: X_ns^+(19), genus 8, quintic model, all 13
// residue disks good at 7. Not part of the N=31 computation.
load "../model/Xns19_quintic_all_CM_p7.m";
pp:=7; PatchName:="N19T"; ExpectedGoodDisks:=13; ExpectedGenus:=8;
ExpectedYDegree:=5; ExpectedXDegree:=15;
PatchPointIDs:=CMRationalPointIDs; PatchRationalPoints:=CMRationalPoints;
PatchBasePoint:=PatchRationalPoints[1]; PatchBasePointID:=PatchPointIDs[1];
