// Certified normalization of a binary-form order with ordinary nodes.
// Unsupported singularities fall back to Magma in model_precompute.m.
// Returns a basis in powers of the COMPACT (possibly nonintegral) y.
function ModEval(f,a,N)
 v:=Parent(N)!0;
 for j in [Degree(f)..0 by -1] do v:=(v*a+Coefficient(f,j)) mod N;end for;
 return v;
end function;

function NodalOrder(f)
 // Begin with the binary-form order. Its generators below are integral even
 // when f is not monic: the powers of the leading coefficient account for
 // the change to the monic function-field generator Y=L*y.
 t0:=Cputime();Sy:=Parent(f);Rx:=BaseRing(Sy);y:=Sy.1;x:=Rx.1;
 n:=Degree(f);L:=LeadingCoefficient(f);D:=Discriminant(f);
 sf:=SquarefreeFactorization(D);
 N:=&*[Rx|pair[1]:pair in sf|pair[2] eq 2];N/:=LeadingCoefficient(N);
 assert IsSquarefree(N) and GCD(N,L) eq 1;
 bb:=[Sy!1] cat [&+[Coefficient(f,n-j)*y^(k-j):j in [0..k-1]]:k in [1..n-1]];
 fm:=Sy![Coefficient(f,j)*L^(n-1-j):j in [0..n-1]]+y^n;
 F<Y>:=FunctionField(fm);K:=BaseField(F);
 Wb:=Matrix(K,n,n,[Coefficient(b,j)/(K!L)^j:j in [0..n-1],b in bb]);
 // Order(Oeq,T,den) interprets T in Basis(Oeq), not in powers of Y.
 // With rational coefficient denominators these bases can differ (e.g.
 // [1,4Y,16Y^2] on N13); conflating them corrupts the infinity order.
 Oeq:=EquationOrderFinite(F);
 Weq:=Matrix(K,n,n,&cat[Eltseq(F!b):b in Basis(Oeq)]);
 transition:=Wb*Weq^-1;
 den:=LCM([Denominator(c):c in Eltseq(transition)]);
 O:=Order(Oeq,Matrix(Rx,den*transition),Rx!den:Check:=false);
 assert Discriminant(O)/LeadingCoefficient(Discriminant(O)) eq D/LeadingCoefficient(D);
 // Discriminant multiplicity two is the candidate nodal part. Normalize the
 // remaining repeated factors with Magma before attempting the node shortcut.
 for pair in sf do
  if pair[2] le 2 then continue;end if;
  for q in Factorization(pair[1]) do
   O:=pMaximalOrder(O,q[1]);
   print "LOCAL_NORMALIZATION",Degree(q[1]),"CPU",Cputime(t0);
  end for;
 end for;
 Wbase:=Matrix(K,n,n,&cat[Eltseq(F!b):b in Basis(O)])*DiagonalMatrix(K,[(K!L)^j:j in [0..n-1]]);
 assert Eltseq(Wbase[1]) eq [K!1] cat [K!0:i in [1..n-1]];
 if Degree(N) eq 0 then
  disc:=Rx!Discriminant(O);disc/:=LeadingCoefficient(disc);assert IsSquarefree(disc);
  return Wbase,disc;
 end if;
 // A primitive polynomial remainder sequence locates the repeated root a
 // modulo the candidate node polynomial N, without splitting its factors.
 f0:=f;f1:=Derivative(f);
 while Degree(f1) gt 1 do
  rr:=f0;
  while Degree(rr) ge Degree(f1) do
   rr:=LeadingCoefficient(f1)*rr-LeadingCoefficient(rr)*y^(Degree(rr)-Degree(f1))*f1;
  end while;
  assert not IsZero(rr);
  c:=GCD(Coefficients(rr));rr:=Sy![ExactQuotient(b,c):b in Coefficients(rr)];
  den:=LCM([Denominator(a):a in &cat[Coefficients(b):b in Coefficients(rr)]]);rr*:=den;
  c:=GCD([Integers()!a:a in &cat[Coefficients(b):b in Coefficients(rr)]]);rr/:=c;
  f0,f1:=Explode([f1,rr]);
 end while;
 g,s,unused:=XGCD(Coefficient(f1,1),N);assert g eq 1;
 a:=(-Coefficient(f1,0)*s) mod N;
 fx:=Sy![Derivative(c):c in Coefficients(f)];fxx:=Sy![Derivative(c,2):c in Coefficients(f)];
 // These are certificates, not generic-position guesses. Every candidate is
 // singular, has nonzero second y derivative and nondegenerate Hessian. If
 // any condition fails, the caller uses the general normalization algorithm.
 assert ModEval(f,a,N) eq 0 and ModEval(Derivative(f),a,N) eq 0 and ModEval(fx,a,N) eq 0;
 assert GCD(ModEval(Derivative(f,2),a,N),N) eq 1;
 assert GCD(ModEval(Derivative(fx)^2-fxx*Derivative(f,2),a,N),N) eq 1;
 // Construct the extra node generator beta/N and express it in the already
 // normalized order. A unit coordinate permits a single exact row replacement.
 beta:=bb[n];ap:=Rx!1;
 for k in [n-2..1 by -1] do ap:=(ap*a) mod N;beta+:=ap*bb[k+1];end for;
 c:=Rx!0;for j in [n..1 by -1] do c:=(c*a+Coefficient(f,j)) mod N;end for;beta+:=c;
 assert Sy![b mod N:b in Coefficients((y-a)*beta-f)] eq 0;
 cp:=Vector(K,[Coefficient(beta,j):j in [0..n-1]])*Wbase^-1;
 assert &and[Degree(Denominator(c)) le 0:c in Eltseq(cp)];
 cp:=[(Rx!c) mod N:c in Eltseq(cp)];
 piv:=[i:i in [n..2 by -1]|GCD(cp[i],N) eq 1][1];
 g,s,unused:=XGCD(cp[piv],N);assert g eq 1;
 cp:=[(c*s) mod N:c in cp];assert cp[piv] eq 1;
 W:=Wbase;newrow:=Vector(K,cp)*Wbase/(K!N);
 for j in [1..n] do W[piv,j]:=newrow[j];end for;
 assert Determinant(W) eq Determinant(Wbase)/(K!N);
 // The determinant checks the expected index N. Squarefree discriminant of
 // the resulting integral order certifies maximality in characteristic zero.
 disc:=D*Determinant(W)^2/(K!L)^(2*n-2);
 assert Degree(Denominator(disc)) eq 0;
 disc:=Rx!disc;disc/:=LeadingCoefficient(disc);assert IsSquarefree(disc);
 print "NODAL_ORDER_CERTIFIED","node_degree",Degree(N),"branch_degree",Degree(disc),"CPU",Cputime(t0);
 return W,disc;
end function;

function GaussValuation(f,p)
 if f eq 0 then return Infinity();end if;
 return Minimum([Valuation(a,p):a in Coefficients(Numerator(f))|a ne 0])-Minimum([Valuation(a,p):a in Coefficients(Denominator(f))|a ne 0]);
end function;

function IntegralMatrixPair(W,p)
 return &and[GaussValuation(c,p) ge 0:c in Eltseq(W)] and &and[GaussValuation(c,p) ge 0:c in Eltseq(W^-1)];
end function;
