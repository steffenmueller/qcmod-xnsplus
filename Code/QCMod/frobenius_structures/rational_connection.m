// Coleman Frobenius is still computed modulo p^N. Mixed-extension primitives
// can contain p-denominators, however, and Z/p^N cannot represent those.
// Use rational representatives for that connection only when they are needed.
// The representatives are not exact arithmetic data. The inherited Coleman
// producer caps and scalar product errors below precede the existing
// reduction/integration losses; QQ itself supplies no extra p-adic digits.

function ConnectionReduceR(f,p,M)
  R:=Parent(f);S:=BaseRing(R);Ox:=BaseRing(S);
  if Characteristic(BaseRing(Ox)) ne 0 then return f;end if;
  // Keep finite p-adic representatives, including negative valuations. Exact
  // evaluation at a rational lift of a Teich point otherwise produces huge
  // unit denominators. This changes no coefficient modulo p^M and cannot
  // lower its valuation. External producer/error caps still apply.
  result:=[S|];
  for sy in Coefficients(f) do
    if IsZero(sy) then
      value:=S!0;
    else
      row:=[Ox|];
      for a in Coefficients(sy) do
        Append(~row,Ox![reduce_mod_pN_Q(q,p,M):q in Coefficients(a)]);
      end for;
      value:=(S!row)*S.1^Valuation(sy);
    end if;
    if AbsolutePrecision(sy) ne Infinity() then value+:=O(S.1^AbsolutePrecision(sy));end if;
    Append(~result,value);
  end for;
  return R!result;
end function;

function ConnectionNeedsRationals(data)
  p:=data`p;
  for primitives in [*data`f0list,data`finflist,data`fendlist*] do
    for v in primitives,c in Eltseq(v),a in Coefficients(c) do
      qs:=Type(a) eq FldRatElt select [a] else Coefficients(a);
      if exists{q:q in qs|not IsZero(q) and Valuation(q,p) lt 0} then
        return true;
      end if;
    end for;
  end for;
  return exists{q:q in Eltseq(data`F)|not IsZero(q) and Valuation(q,p) lt 0};
end function;

function ConnectionValuationR(f,p)
  values:=[Integers()|0];
  for sy in Coefficients(f),px in Coefficients(sy),q in Coefficients(px) do
    if not IsZero(q) then Append(~values,Valuation(q,p));end if;
  end for;
  return Min(values);
end function;

function ConnectionProductCap(ma,va,mb,vb)
  return Min([ma+vb,mb+va,ma+mb]);
end function;

function ConnectionInputCap(Amb,Z,N,eta_shift)
  // BT20 Prop5.2 is the inherited unchanged-producer contract for F and
  // the assembled primitives at data`N. It is not inferred from rounding
  // their internal arrays to Nmax. BDMTV23 Lemma4.2 requires integral F,Z.
  p:=Amb`p;R:=Amb`R;producer:=Amb`data`N;
  assert N le producer;
  fv:=Min([0] cat [ConnectionValuationR(f,p):f in Amb`fRlist]);
  pv:=Min([0] cat [ConnectionValuationR(f,p):f in Amb`phiomega]);
  bv:=Min([0] cat [ConnectionValuationR(f,p):f in Amb`basisR]);
  Fv:=Min([0] cat [Valuation(q,p):q in Eltseq(Amb`FH1X)|not IsZero(q)]);
  Zv:=Min([0] cat [Valuation(q,p):q in Eltseq(Z)|not IsZero(q)]);
  assert Fv ge 0 and Zv ge 0;
  assert &and[ConnectionValuationR(R!a,p) ge 0:a in Eltseq(Amb`W0S) cat Eltseq(Amb`W0invS)];
  assert ConnectionValuationR(Amb`QR,p) ge 0 and ConnectionValuationR(R!Amb`zR,p) ge 0;
  assert LeadingCoefficient(Amb`QR) eq 1 and LeadingCoefficient(Amb`zR) eq 1;
  // Production's QQ coordinates are lifts of a Teich point, not exact
  // rational-point data. The unchanged no-loss Teich/coordinate routines
  // provide this conservative lower bound at data`N on a good disk.
  B:=producer;
  for q in Amb`bpt do
    if Type(q) notin {FldRatElt,RngIntElt} then B:=Min(B,AbsolutePrecision(q));end if;
    assert IsZero(q) or Valuation(Rationals()!q,p) ge 0;
  end for;
  x0:=Rationals()!Amb`bpt[1];
  assert Valuation(Evaluate(Amb`r,x0)/LeadingCoefficient(Amb`r),p) eq 0;
  fcap:=Min(producer,B+fv);
  FZcap:=ConnectionProductCap(producer,Fv,N,Zv);
  gcap:=ConnectionProductCap(FZcap,Fv+Zv,fcap,fv)+bv;
  PZcap:=ConnectionProductCap(Amb`Nmax,pv,N,Zv);
  zfcap:=ConnectionProductCap(PZcap,pv+Zv,fcap,fv);
  // Scaling a nonintegral eta by p^s before the modular Frobenius action
  // and dividing afterward costs s digits. Its Hodge input cap is N.
  boundaryv:=0;
  for i in [2*Amb`g+1..#Amb`basis] do
    for a in Eltseq(Amb`basis[i]) do
      for q in Coefficients(a) do
        if not IsZero(q) then boundaryv:=Min(boundaryv,Valuation(q,p));end if;
      end for;
    end for;
  end for;
  etacap:=Min(N+boundaryv,Amb`Nmax-eta_shift);
  cap:=Min([N,gcap,zfcap,etacap]);
  printf "QCI_RATIONAL_INPUT_CAP producer=%o primitive=%o phi=%o Z=%o base=%o vf=%o vphi=%o vF=%o vZ=%o vbasis=%o eta_shift=%o cap=%o\n",
    producer,fcap,Amb`Nmax,N,B,fv,pv,Fv,Zv,bv,eta_shift,cap;
  return cap;
end function;

function ConnectionPolynomialLift(f)
  Qx:=PolynomialRing(Rationals());
  if Characteristic(BaseRing(Parent(f))) eq 0 then
    return Qx![Rationals()!c:c in Coefficients(f)];
  end if;
  return Qx![Rationals()!(Integers()!c):c in Coefficients(f)];
end function;

function ConnectionSeriesLift(f,S)
  if Characteristic(BaseRing(BaseRing(S))) ne 0 then return S!f;end if;
  if IsZero(f) then
    value:=S!0;
  else
    Ox:=BaseRing(S);
    value:=(S![Ox!ConnectionPolynomialLift(c):c in Coefficients(f)])*S.1^Valuation(f);
  end if;
  if AbsolutePrecision(f) ne Infinity() then value+:=O(S.1^AbsolutePrecision(f));end if;
  return value;
end function;

function ConnectionMapSeries(f,S)
  Ox:=BaseRing(S);
  value:=IsZero(f) select S!0 else
    (S![Ox!a:a in Coefficients(f)])*S.1^Valuation(f);
  if AbsolutePrecision(f) ne Infinity() then value+:=O(S.1^AbsolutePrecision(f));end if;
  return value;
end function;

function ConnectionMapR(f,R)
  return R![ConnectionMapSeries(s,BaseRing(R)):s in Coefficients(f)];
end function;

function ConnectionBoundedContraction(left,right,Z,W0invS,R,QR,zR,p,M,contract)
  // Clear p-denominators before entering the existing fast modular product.
  // With shifts s,t, modulus p^(M+s+t) gives O(p^M) after division. This
  // bounds arithmetic on the representatives; external input caps still apply.
  // Integral operators and monic divisors introduce no further loss here.
  s:=-Min([ConnectionValuationR(a,p):a in left]);
  t:=-Min([ConnectionValuationR(a,p):a in right]);
  assert &and[IsZero(q) or Valuation(q,p) ge 0:q in Eltseq(Z)];
  assert &and[ConnectionValuationR(R!a,p) ge 0:a in Eltseq(W0invS)];
  assert ConnectionValuationR(QR,p) ge 0 and ConnectionValuationR(R!zR,p) ge 0;
  assert LeadingCoefficient(QR) eq 1 and LeadingCoefficient(zR) eq 1;
  printf "QCI_BOUNDED_CONTRACTION start shifts=%o,%o modulus_digits=%o\n",s,t,M+s+t;
  A:=Integers(p^(M+s+t));Ox:=PolynomialRing(A);S:=LaurentSeriesRing(Ox);
  RM:=PolynomialRing(S);
  L:=[ConnectionMapR(p^s*a,RM):a in left];
  F:=[ConnectionMapR(p^t*a,RM):a in right];
  W:=Matrix(S,Nrows(W0invS),Ncols(W0invS),
    [ConnectionMapSeries(a,S):a in Eltseq(W0invS)]);
  value:=contract(L,F,ChangeRing(Z,A),W,RM,ConnectionMapR(QR,RM),
    Ox!zR:method:="packed");
  out:=Vector([ConnectionSeriesLift(a,BaseRing(R))/p^(s+t):a in Eltseq(value)]);
  printf "QCI_BOUNDED_CONTRACTION shifts=%o,%o modulus_digits=%o output_cap=%o\n",s,t,M+s+t,M;
  return out;
end function;


function ConnectionEvaluationData(f,h,c,F,p,M)
  // Evaluate at good Teich points in a finite p-adic field, never as huge
  // exact rational fractions. Extra relative guard digits ensure absolute
  // coefficient precision M even for p-denominators. NG remains the cap
  // on the true Frobenius structure; this field creates no source digits.
  v:=Min([ConnectionValuationR(a,p):a in f] cat [ConnectionValuationR(h,p)]);
  coordinate_guard:=-Min(0,v);
  for q in c cat Eltseq(F) do
    if not IsZero(q) then v:=Min(v,Valuation(q,p));end if;
  end for;
  guard:=-Min(0,v);K:=pAdicField(p,M+guard);
  S:=LaurentSeriesRing(PolynomialRing(K));R:=PolynomialRing(S);
  printf "QCI_G_EVALUATION arithmetic_cap=%o relative_digits=%o guard=%o\n",M,M+guard,guard;
  return R,[ConnectionMapR(a,R):a in f],ConnectionMapR(h,R),coordinate_guard;
end function;
