// Same-process cache for the rational-connection contraction.  All cached
// factors, divisors and precision belong to one immutable Frobenius ambient.
// This shares conversions and finite-support encodings across correspondences;
// it neither changes producer precision nor treats rational lifts as exact.
BoundedContractionCacheRF:=recformat<source_ring,p,precision,shift,
  modular_ring,left,right,W0inv,QR,zR,packing>;

function PrepareBoundedContraction(left,right,W0invS,R,QR,zR,p,M)
  s:=-Min([ConnectionValuationR(a,p):a in left]);
  t:=-Min([ConnectionValuationR(a,p):a in right]);
  assert &and[ConnectionValuationR(R!a,p) ge 0:a in Eltseq(W0invS)];
  assert ConnectionValuationR(QR,p) ge 0 and ConnectionValuationR(R!zR,p) ge 0;
  assert LeadingCoefficient(QR) eq 1 and LeadingCoefficient(zR) eq 1;
  // Clearing p-denominators costs s+t digits on division.  Using this larger
  // modulus preserves exactly the old O(p^M) representative-arithmetic bound.
  A:=Integers(p^(M+s+t));Ox:=PolynomialRing(A);S:=LaurentSeriesRing(Ox);
  RM:=PolynomialRing(S);
  L:=[ConnectionMapR(p^s*a,RM):a in left];
  F:=[ConnectionMapR(p^t*a,RM):a in right];
  W:=Matrix(S,Nrows(W0invS),Ncols(W0invS),
    [ConnectionMapSeries(a,S):a in Eltseq(W0invS)]);
  packing:=[* *];
  ok,PC:=V9PackingContext(L,F:max_slots:=1500000,max_input_slots:=36000000);
  if ok then
    eu:=[V9Encode(PC,a,PC`vleft):a in L];
    ev:=[V9Encode(PC,a,PC`vright):a in F];
    packing:=<PC,eu,ev>;
  end if;
  printf "EFR14_BOUNDED_CACHE packed=%o modulus_digits=%o shifts=%o,%o\n",ok,M+s+t,s,t;
  return rec<BoundedContractionCacheRF|source_ring:=R,p:=p,precision:=M,
    shift:=s+t,modular_ring:=RM,left:=L,right:=F,W0inv:=W,
    QR:=ConnectionMapR(QR,RM),zR:=Ox!zR,packing:=packing>;
end function;

function CachedBoundedContraction(C,Z,R,p,M,contract)
  assert C`source_ring cmpeq R and C`p eq p and C`precision eq M;
  assert Nrows(Z) eq #C`left and Ncols(Z) eq #C`right;
  assert &and[IsZero(q) or Valuation(q,p) ge 0:q in Eltseq(Z)];
  A:=BaseRing(BaseRing(BaseRing(C`modular_ring)));
  value:=contract(C`left,C`right,ChangeRing(Z,A),C`W0inv,C`modular_ring,
    C`QR,C`zR:method:="packed",packing:=C`packing);
  return Vector([ConnectionSeriesLift(a,BaseRing(R))/p^C`shift:a in Eltseq(value)]);
end function;
