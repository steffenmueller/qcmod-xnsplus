// Fresh geometric admissibility, independent of saved catalogue labels.
function QCIIntegral(f,p)
 if f eq 0 then return true;end if;
 return Minimum([Valuation(c,p):c in Coefficients(Numerator(f))|c ne 0]) ge
   Minimum([Valuation(c,p):c in Coefficients(Denominator(f))|c ne 0]);
end function;
function QCIReduce(f,K,p)
 if f eq 0 then return K!0;end if;
 nn:=Numerator(f);dd:=Denominator(f);
 v:=Minimum([Valuation(c,p):c in Coefficients(dd)|c ne 0]);nn/:=p^v;dd/:=p^v;
 P:=PolynomialRing(GF(p)); assert P!dd ne 0;
 return Evaluate(P!nn,K.1)/Evaluate(P!dd,K.1);
end function;
function QCINormalization(Q,F,reciprocal)
 K<t>:=RationalFunctionField(F);S<z>:=PolynomialRing(K);R:=PolynomialRing(F);
 xx:=reciprocal select 1/t else t;
 f:=S![Evaluate(R![F!a:a in Coefficients(c)],xx):c in Coefficients(Q)];
 E<a>:=ext<K|f>;O:=MaximalOrderFinite(E);b:=Basis(O);
 W:=Matrix(K,[Eltseq(E!a):a in b]);Wi:=W^-1;
 h:=Discriminant(f)*Determinant(W)^2;assert Degree(Denominator(h)) eq 0;
 return W,Wi,R!(Numerator(h)/LeadingCoefficient(Denominator(h)));
end function;
procedure QCIAdmissibility(Q,p,level)
 assert IsPrime(p) and p gt 2 and p ne level;
 assert &and[Valuation(c,p) ge 0:c in &cat[Coefficients(a):a in Coefficients(Q)]|c ne 0];
 W0,Wi0,B:=QCINormalization(Q,Rationals(),false);
 W1,Wi1,B1:=QCINormalization(Q,Rationals(),true);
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

procedure QCICoverage(static,out)
 catalogue:=Fp_points(static);p:=static`p;P:=PolynomialRing(GF(p));r:=P!static`r;
 f:=Open(out cat "/coverage.tsv","w");
 fprintf f,"disk_id\tkind\tx\ty\tnormalized_basis\tparameter_index\tprocessed\treason\n";
 // The normalization basis tuple distinguishes branches above one plane point.
 for row in catalogue do
  kind:=row[3] select "infinity" else (Evaluate(r,row[1]) eq 0 select "finite_bad" else "good_affine");
  id:=Sprintf("p%o:%o:x%o:b%o",p,row[3] select "inf" else "aff",row[1],row[2]);
  fprintf f,"%o\t%o\t%o\t%o\t%o\t%o\t%o\t%o\n",id,kind,row[1],row[5],row[2],row[4],
    kind eq "good_affine",kind eq "good_affine" select "eligible; root certification pending" else "outside selected good affine chart";
 end for;
 delete f;
end procedure;
