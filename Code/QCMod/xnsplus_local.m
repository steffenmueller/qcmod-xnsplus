// Only fresh arithmetic from the pinned LocalHeights_nsplus.m is accepted.
load "height_calculations/nsplus_bad_heights.m";
function QCIFreshFamily(level,p,out)
 T,O:=ModularData(level,p);g:=Nrows(T);f:=MinimalPolynomial(T);d:=Degree(f);
 assert Evaluate(f,T) eq 0;
 assert Rank(Matrix(Rationals(),[Eltseq(T^i):i in [0..d-1]])) eq d;
 assert d gt 1;
 M,labels:=LocalHeightConstraintMatrix(level,p,d-1);
 assert labels[#labels] eq "trace on full H^1";
 polys:=[QQx|x^i-Trace(T^i)/g:i in [1..d-1]];
 ff:=Open(out cat "/local_constraints.tsv","w");
 fprintf ff,"correspondence\trow_label\texact_evaluation\n";
 for i in [1..#polys] do
  cs:=Matrix(Rationals(),d,1,[Coefficient(polys[i],j):j in [0..d-1]]);
  value:=M*cs;
  assert Evaluate(polys[i],T) eq T^i-Trace(T^i)/g*IdentityMatrix(Rationals(),g);
  // Last row is the full H^1 trace; other rows may be NONZERO.
  assert value[Nrows(M),1] eq 0;
  for j in [1..Nrows(M)] do fprintf ff,"%o\t%o\t%o\n",i,labels[j],value[j,1];end for;
 end for;
 delete ff;
 H:=NsPlusLocalHeightGraph(level,p:polys:=polys);
 ff:=Open(out cat "/horizontal_heights.tsv","w");
 fprintf ff,"correspondence\tcomponent_id\tvector_index\texact_geometric_coefficient\n";
 for i in [1..#polys],j in [1..#H`component_dimensions] do
  fprintf ff,"%o\tC_%o\t%o\t%o\n",i,j,H`ordinary_count+j,H`potentials[i,H`ordinary_count+j];
 end for;
 delete ff;
 print "QCI_FRESH_FAMILY",d,"minimal polynomial",f,"kernel dimension",d-Rank(M);
 return polys,H,d;
end function;

function QCIHorizontalIndex(H,component,expected)
 assert component in [1..#H`component_dimensions];
 index:=H`ordinary_count+component;
 assert index eq expected;
 return index;
end function;
function QCINormalizedCoefficient(H,c,index,base,sign)
 assert sign in [-1,1];
 assert index gt H`ordinary_count and base gt H`ordinary_count;
 assert index le #H`potentials[c] and base le #H`potentials[c];
 return sign*(H`potentials[c,index]-H`potentials[c,base]);
end function;

function QCIExactPairingDimension(T)
 g:=Nrows(T);pairs:=[];
 for i in [1..g] do
  for j in [i..g] do Append(~pairs,<i,j>);end for;
 end for;
 constraints:=[];
 for ij in pairs do
  B:=ZeroMatrix(Rationals(),g,g);B[ij[1],ij[2]]:=1;B[ij[2],ij[1]]:=1;
  Append(~constraints,Eltseq(T*B-B*Transpose(T)));
 end for;
 return #pairs-Rank(Matrix(Rationals(),constraints));
end function;

function QCIUniqueMarginalTargets(joint)
 assert #joint gt 0;
 targets:=[* *];
 for c in [1..#joint[1]] do
  values:=[];
  for row in joint do Include(~values,row[c]);end for;
  Append(~targets,values);
 end for;
 return targets;
end function;
