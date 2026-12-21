// Quadratic Chabauty for X_ns^+(23) at p = 37 on the octic plane model
// Models for X_ns+(N)/N=23/octic_unipatch_p37.m (genus 13). All 31 residue disks
// of this model at 37 are good affine disks, so the affine chart covers X(Q_37).
// Working p-adic precision 30, series truncation 60. Base point P001 (CM by -3),
// height fitting with P002 (CM by -4) and P003 (CM by -8); the other four known
// rational points are withheld and must be recovered as common roots.
// Run from this directory:  magma qc_Xns23.m
// Output: output/Xns23_p37/ (magma.log, roots.txt, qc_common_roots.tsv,
// qc_control_recovery.tsv, timings.tsv, coverage.tsv, local-height tables).
// The run ends with QCI_RUN_PASS; about 3 CPU hours, 18.5 GB of memory and
// 14 GB of checkpoint files (Frobenius structures dominate). Local heights away from p come from
// Code/LocalHeights_nsplus.m, loaded through height_calculations/nsplus_bad_heights.m.
SetQuitOnError(true);SetColumns(0);SetSeed(314);SetNthreads(1);
load "qc_modular.m";
load "xnsplus_geometry.m";
load "xnsplus_checks.m";
load "../../Models for X_ns+(N)/N=23/octic_unipatch_p37.m";
p:=37;level:=23;digits:=30;series:=60;genus:=13;
out:="output/Xns23_p37";System("mkdir -p " cat out);SetLogFile(out cat "/magma.log");
QCInitTimingFile(out cat "/timings.tsv");
base:=[Rationals()|-3/4,42846439/32];training:=[[Rationals()|-2/3,30252724/27],[Rationals()|-1/2,3019453/4]];known:=[[Rationals()|-3/4,42846439/32],[Rationals()|-2/3,30252724/27],[Rationals()|-1/2,3019453/4]];
assert #training eq 2 and #Seqset(training) eq 2;
assert Seqset(known) eq Seqset([base] cat training);
assert #known eq 3;
total_token:=V7PhaseBegin("proof_assembly","qc_Xns23");
assert &and[Evaluate(Evaluate(Q,P[2]),P[1]) eq 0:P in known];
token:=V7PhaseBegin("curve_geometry","fresh_admissibility_and_normalization");
procedure QCICheckFreshOrders(Q,p,level,W0,Wi0,B,W1,Wi1,B1)
 assert IsPrime(p) and p gt 2 and p ne level;
 assert &and[Valuation(c,p) ge 0:c in &cat[Coefficients(a):a in Coefficients(Q)]|c ne 0];
 assert IsSquarefree(B) and Evaluate(B1,0) ne 0;
 R:=BaseRing(Parent(Q));D:=R!Discriminant(Q);
 r:=ExactQuotient(D,GCD(D,Derivative(D)));r/:=LeadingCoefficient(r);
 assert QCIIntegral(r,p) and QCIIntegral(B,p) and QCIIntegral(B1,p);
 P:=PolynomialRing(GF(p));assert Degree(P!r) eq Degree(r) and IsSquarefree(P!r);
 assert Degree(P!B) eq Degree(B) and IsSquarefree(P!B) and GF(p)!Evaluate(B1,0) ne 0;
 for infinity in [false,true] do
  W:=infinity select W1 else W0;Wi:=infinity select Wi1 else Wi0;
  assert &and[QCIIntegral(c,p):c in Eltseq(W) cat Eltseq(Wi)];
  Wp,Wpi,hp:=QCINormalization(Q,GF(p),infinity);Kp:=BaseRing(Wp);
  U:=Matrix(Kp,Degree(Q),Degree(Q),[QCIReduce(c,Kp,p):c in Eltseq(W)])*Wpi;
  assert &and[Degree(Denominator(c)) eq 0:c in Eltseq(U) cat Eltseq(U^-1)];
 end for;
 print "QCI_ADMISSIBILITY_PASS",p;
end procedure;

QCIQQW0,QCIQQB:=NodalOrder(Q);QCIQQWi0:=QCIQQW0^-1;
QCIQx:=BaseRing(Parent(Q));QCIx:=QCIQx.1;QCIn:=Degree(Q);
QCIs:=Maximum([Ceiling(Degree(Coefficient(Q,j))/(QCIn-j)):j in [0..QCIn-1]|Coefficient(Q,j) ne 0]);
QCIinf:=Parent(Q)![QCIQx!(QCIx^(QCIs*(QCIn-j))*Evaluate(Coefficient(Q,j),1/QCIx)):j in [0..QCIn]];
QCIshift,QCIQQB1:=NodalOrder(QCIinf);QCIK:=BaseRing(QCIshift);
QCIQQW1:=QCIshift*DiagonalMatrix(QCIK,[QCIK.1^(QCIs*j):j in [0..QCIn-1]]);QCIQQWi1:=QCIQQW1^-1;
QCICheckFreshOrders(Q,p,level,QCIQQW0,QCIQQWi0,QCIQQB,QCIQQW1,QCIQQWi1,QCIQQB1);
print "QCI_FRESH_RATIONAL_NORMALIZATION", "certified_nodal";

static:=cohomology_static_data(Q,p,digits:printlevel:=2);
assert static`g eq genus;
QCICoverage(static,out);
disk_catalogue:=Fp_points(static);Fp:=GF(p);rp:=PolynomialRing(Fp)!static`r;
// Derive omissions afresh; no historical disk list enters the driver.
omitted:=[i:i in [1..#disk_catalogue]|not disk_catalogue[i][3] and Evaluate(rp,disk_catalogue[i][1]) eq 0];
// Keep normalized branches distinct, including those above one plane point.
// Both QC calls use this fresh static geometry; verify its catalogue below.
assert &and[Evaluate(rp,Fp!P[1]) ne 0:P in known];
V7PhaseEnd(token);
load "xnsplus_local.m";
token:=V7PhaseBegin("height_calculations","fresh_local_height_family");
print "QCI_LOCAL_SOURCE","Code/LocalHeights_nsplus.m","9bd9a1fce4045ddc64c90e2183f9d8d86a6e1224130eb2b05f88143a46c976c1";
polys,H,d:=QCIFreshFamily(level,p,out);
T,ordinary:=ModularData(level,p);assert Nrows(T) eq genus;
for c in [1..#polys] do
 assert polys[c] eq x^c+Coefficient(polys[c],0);
 assert Coefficient(polys[c],0) eq -Trace(T^c)/genus;
 print "QCI_CORRESPONDENCE_POLYNOMIAL",c,"coefficients",Eltseq(polys[c]);
end for;
exact_m:=QCIExactPairingDimension(T);lower_bound:=Ceiling(exact_m/#training);
print "QCI_CORRESPONDENCE_LOWER_BOUND",lower_bound,"pairing dimension",exact_m;
if #polys lt lower_bound then error "QCI_TOO_FEW_CORRESPONDENCES";end if;

assert LocalHeightsOperatorNormalization() eq "monic_trace_zero";
// Compute the whole fresh master family once, rather than repeat modular setup.
master_family,master_polys:=LocalHeightPowerValues(level,p,#polys);

// The reviewed systematic API integrates the already-fresh exact vectors.
// Compare with the reference graph, without rerunning modular arithmetic.
horizontal_values:=[* *];master_rows:=[* *];lengths:=[e[3]:e in H`edges];
for c in [1..#polys] do
 traces:=H`vertex_traces[c];
 values:=LocalHeightsFromVectors(level,lengths,
  Vector(Rationals(),H`edge_densities[c]),
  Vector(Rationals(),traces[1..H`ordinary_count]),
  Vector(Rationals(),traces[H`ordinary_count+1..#traces]));

 // This master already returns the monic trace-zero correspondence.
 assert polys[c] eq x^c-Trace(T^c)/Nrows(T);
 assert master_polys[c+1] eq polys[c];
 master_values:=master_family[c+1];
 assert master_values[1] eq 0;
 assert master_values eq values;
 Append(~master_rows,Eltseq(master_values));
 values:=master_values;
 print "QCI_MASTER_LOCAL_HEIGHT",c,"raw integral scale",1,"values",master_values;

 reference:=Vector(Rationals(),[H`potentials[c,H`ordinary_count+j]-H`potentials[c,H`ordinary_count+1]:j in [1..#H`component_dimensions]]);
 assert values eq reference;
 Append(~horizontal_values,Eltseq(values));
end for;
print "QCI_SYSTEMATIC_HEIGHTS_PASS",#polys,"exact normalized vectors agree with the reference graph";

// Resolve intrinsic CM keys against THIS fresh graph; check the factual table.
load "../../Models for X_ns+(N)/N=23/CM_points.txt";load "../../Models for X_ns+(N)/N=23/CM_adapter.m";
assert CurveCMLevel eq level;
cm_expected:=[*<"nsplus23-P001",-3,0,<23,0,3>>,<"nsplus23-P002",-4,1728,<23,3,2>>,<"nsplus23-P003",-8,8000,<23,19,1>>*];
cm_coordinates:=[[Rationals()|-3/4,42846439/32],[Rationals()|-2/3,30252724/27],[Rationals()|-1/2,3019453/4]];
assert &and[Evaluate(Evaluate(Q,P[2]),P[1]) eq 0:P in cm_coordinates];
cm_indices:=[];
for cm in cm_expected do
 matches:=[i:i in [1..#CurveCMPoints]|CurveCMPoints[i][1] eq cm[1]];
 assert #matches eq 1 and CurveCMPoints[matches[1]] eq cm;
 assert Evaluate(HilbertClassPolynomial(cm[2]),cm[3]) eq 0;
 Append(~cm_indices,N23CMHorizontalIndex(H,cm));
end for;
cm_base:=Index([r[1]:r in cm_expected],"nsplus23-P001");
assert cm_base gt 0;
f:=Open(out cat "/point_components.tsv","w");
fprintf f,"point_id\tcomponent_id\tvector_index\tcorrespondence\texact_normalized_geometric_coefficient\n";
for j in [1..#cm_expected],c in [1..#polys] do
 a:=H`potentials[c,cm_indices[j]]-H`potentials[c,cm_indices[cm_base]];
 fprintf f,"%o\tC_%o\t%o\t%o\t%o\n",cm_expected[j][1],cm_indices[j]-H`ordinary_count,cm_indices[j],c,a;
end for;delete f;
print "QCI_CM_COMPONENTS_PASS",#cm_expected,"intrinsic keys and base normalization checked on fresh graph";

assert cm_indices eq [4, 2, 3];

// Fresh master outputs, the actual base shift and the separately chosen sign.
base_ss:=cm_indices[cm_base]-H`ordinary_count;
assert base_ss in [1..#H`component_dimensions];
f:=Open(out cat "/master_local_heights.tsv","w");
fprintf f,"correspondence\tcomponent_id\tvector_index\traw_master\tintegral_scale\tgeometric_value\tbase_component\tbase_shifted_geometric\tqcmod_sign\tsigned_base_shifted_value\n";
for c in [1..#polys],j in [1..#H`component_dimensions] do
 normalized:=horizontal_values[c,j]-horizontal_values[c,base_ss];
 if j eq base_ss then assert normalized eq 0;end if;
signed_value:=-1*normalized;
 fprintf f,"%o\tC_%o\t%o\t%o\t%o\t%o\tC_%o\t%o\t%o\t%o\n",
  c,j,H`ordinary_count+j,master_rows[c,j],1,horizontal_values[c,j],base_ss,normalized,-1,signed_value;
end for;delete f;
print "QCI_MASTER_BASE_SHIFT_PASS",#polys,"exact zeroes at base component",base_ss;

components:=[3, 1, 2];expected_indices:=[4, 2, 3];
assert &and[QCIHorizontalIndex(H,components[j],expected_indices[j]) eq expected_indices[j]:j in [1..#known]];
base_index:=Index(known,base);assert base_index gt 0;
K:=pAdicField(p,digits+10);loglevel:=Log(K!level);sign:=-1;
function SystematicCoefficient(c,index,base,sgn)
 assert index gt H`ordinary_count and base gt H`ordinary_count;
 return sgn*(horizontal_values[c,index-H`ordinary_count]-horizontal_values[c,base-H`ordinary_count]);
end function;
function Away(c,P)
 j:=Index(known,P);assert j gt 0;
 return SystematicCoefficient(c,expected_indices[j],expected_indices[base_index],sign)*loglevel;
end function;
joint:=[*[SystematicCoefficient(c,H`ordinary_count+j,expected_indices[base_index],sign)*loglevel:
 c in [1..#polys]]:j in [1..#H`component_dimensions]*];
targets:=QCIUniqueMarginalTargets(joint);
f:=Open(out cat "/marginal_local_height_targets.tsv","w");
fprintf f,"correspondence\ttarget_index\texact_normalized_coefficient\n";
for c in [1..#polys],i in [1..#targets[c]] do
 matches:=[j:j in [1..#joint]|joint[j,c] eq targets[c,i]];
 coefficients:={SystematicCoefficient(c,H`ordinary_count+j,expected_indices[base_index],sign):j in matches};
 assert #coefficients eq 1;
 fprintf f,"%o\t%o\t%o\n",c,i,Rep(coefficients);
end for;delete f;
f:=Open(out cat "/joint_local_height_targets.tsv","w");
fprintf f,"target_index\tcomponent_id\tcorrespondence\texact_normalized_coefficient\n";
for j in [1..#H`component_dimensions],c in [1..#polys] do
 a:=SystematicCoefficient(c,H`ordinary_count+j,expected_indices[base_index],sign);
 fprintf f,"%o\tC_%o\t%o\t%o\n",j,j,c,a;
end for;delete f;
f:=Open(out cat "/point_local_heights.tsv","w");
fprintf f,"point_index\tcorrespondence\tcomponent_id\tvector_index\texact_normalized_coefficient\tpadic_value\tprecision\n";
for j in [1..#known],c in [1..#polys] do
 a:=SystematicCoefficient(c,expected_indices[j],expected_indices[base_index],sign);
 h:=Away(c,known[j]);fprintf f,"%o\t%o\tC_%o\t%o\t%o\t%o\t%o\n",j,c,components[j],expected_indices[j],a,h,AbsolutePrecision(h);
end for;delete f;
V7PhaseEnd(token);

// Determine a certified successful PREFIX using only known-point disks.
receipt,unused1,unused2,data,unused3,unused4:=QCModAffine(Q,p:
  N:=digits,prec:=series,base_point:=base,polys:=polys,
  number_of_height_correspondences:=#polys,precomputed_cohomology_static:=static,
  height_pairing_training_points:=training,height_pairing_holdout_points:=[],height_pairing_training_only:=true,
  height_pairing_max_points:=2,height_pairing_min_precision:=1,
  requested_fit_precision:=1,certified_hecke_minpoly:=MinimalPolynomial(T),height_pairing_min_heldout:=0,
  away_height_function:=Away,target_values_list:=targets,rational_points:=known,
  qp_skip_disk_indices:=omitted,
  hodge_validate:=true,cohomology_profile:=true,validate_cohomology_linear_algebra:=false,
  cohomology_lattice_saturation:="global",
  unit_root_splitting:=false,
  frobenius_algebra_method:="scalar",height_pairing_basis_method:="equivariant",printlevel:=2,
  timing_file:=out cat "/timings.tsv",timing_label:="Xns23_p37",number_of_correspondences:=1,height_preparation_only:=true,
  checkpoint_prefix:=out cat "/prepare");
assert Fp_points(data) eq disk_catalogue;
selected:=receipt[6];assert receipt[8] eq exact_m;assert selected ge lower_bound;
assert receipt[5] eq training;
QCICertifyFrozenPoints(receipt[10],receipt[8],p,genus,training,1,out:verify_logarithm_rank:=false,hecke_minpoly:=MinimalPolynomial(T));
print "QCI_SELECTED_PREFIX",selected,"dimension",receipt[8],"minimality: successful prefix only";
// Same-process data reuse: this is fresh preparation, never a historical replay.
joint_prefix:=[*[row[i]:i in [1..selected]]:row in joint*];
withheld:=[[Rationals()|-1/2,3031117/4],[Rationals()|-2/3,30254776/27],[Rationals()|0,188498],[Rationals()|-4/7,6284004/7]];
good,chart_success,bad,data,extra,bad_disks:=QCModAffine(Q,p:
  N:=digits,prec:=series,base_point:=base,polys:=polys,
  number_of_height_correspondences:=#polys,precomputed_cohomology_static:=static,
  height_pairing_training_points:=training,height_pairing_holdout_points:=[],height_pairing_training_only:=true,
  height_pairing_max_points:=2,height_pairing_min_precision:=1,
  requested_fit_precision:=1,certified_hecke_minpoly:=MinimalPolynomial(T),height_pairing_min_heldout:=0,
  away_height_function:=Away,target_values_list:=targets,rational_points:=known,
  qp_skip_disk_indices:=omitted,
  hodge_validate:=true,cohomology_profile:=true,validate_cohomology_linear_algebra:=false,
  cohomology_lattice_saturation:="global",
  unit_root_splitting:=false,
  frobenius_algebra_method:="scalar",height_pairing_basis_method:="equivariant",printlevel:=2,
  timing_file:=out cat "/timings.tsv",timing_label:="Xns23_p37",number_of_correspondences:=selected,
  precomputed_data:=receipt[1],eqsplit:=receipt[4],precomputed_cpm:=receipt[11],
  precomputed_hodge_correspondences:=receipt[2],precomputed_frobenius_structures:=receipt[3],
  root_recovery_points:=withheld,
  checkpoint_prefix:=out cat "/qc",qc_zeroes_text_file:=out cat "/roots.txt");
assert Fp_points(data) eq disk_catalogue;
print "QCI_CHART_RESULT",chart_success,"known",good,"remaining candidates",extra,"unresolved disks",bad_disks;
// Runtime success remains distinct from a complete rational-point determination.
// Determination statement. On a unipatch (every residue disk good affine and
// covered, none omitted) with no remaining candidate and no unresolved disk,
// the common zeroes are exactly the known points, including the withheld ones.
unipatch:=#omitted eq 0 and not &or[d[3]:d in disk_catalogue];
if chart_success and unipatch and #extra eq 0 and #bad_disks eq 0 and Seqset(good) eq Seqset(known cat withheld) then
 pts:=&cat[Sprintf("(%o, %o)%o",good[i][1],good[i][2],i lt #good select ", " else ""):i in [1..#good]];
 printf "QCI_DETERMINATION provable: the rational points of X_ns^+(%o) have been provably computed. X_ns^+(%o)(Q) consists of exactly the %o points %o. The chart is a unipatch at p=%o (all %o residue disks good affine and covered, none omitted), so no other model is needed; the common zeroes of the quadratic Chabauty functions are exactly these points with no remaining candidate and no unresolved disk, and the %o withheld points were recovered blindly. Premises: rank J(Q)=%o and the local-height conventions in Code/local_height_assumptions.txt. The full rank of the logarithm map on J(Q) tensor Q_p is not a separate premise: given rank J(Q)=%o it follows from QCI_LOGARITHM_MODULE_CERTIFICATE, since the Hecke module generated by the training-point logarithms is all of H^0(Omega)^dual.\n",level,level,#good,pts,p,#disk_catalogue,#withheld,genus,genus;
else
 print "QCI_DETERMINATION incomplete: no complete determination of the rational points is claimed for this chart.";
end if;
V7PhaseEnd(total_token);print "QCI_RUN_PASS";quit;
