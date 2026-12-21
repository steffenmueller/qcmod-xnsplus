// Specialize the already certified integral algebra at a rational x=a.
// Only a finite Taylor jet is needed for the constant multiplication table.
// This is exact rational arithmetic; no p-adic or global precision bound is
// reduced. Poles in the power-basis representation cancel before extraction.
V9FiberRF:=recformat<Q,W,a,p,multiplication,one,coefficient_precision,jet_order>;
function V9NormalizedFiber(Q,W,Wi,a,p : profile:=true,coefficient_precision:=0,jet_order:=1)
  d:=Degree(Q);R:=Parent(Numerator(W[1,1]));lin:=R.1-a;
  function Pole(c)
    return IsZero(c) select 0 else Max(0,Valuation(Denominator(c),lin)-Valuation(Numerator(c),lin));
  end function;
  pw:=Max([Pole(c):c in Eltseq(W)]);pi:=Max([Pole(c):c in Eltseq(Wi)]);
  if pw gt 64 or pi gt 64 then return false,0;end if;
  // After removing powers of t, unit denominator constants certify ALL
  // Taylor coefficients are p-integral, including the omitted tail.
  if jet_order gt 1 then
    for c in Coefficients(Q) cat Eltseq(W) cat Eltseq(Wi) do
      if c eq 0 then continue;end if;
      den:=Denominator(c);den:=den div lin^Valuation(den,lin);
      if Valuation(Evaluate(den,a),p) ne 0 or not &and[Valuation(v,p) ge 0:v in Coefficients(Numerator(c))|v ne 0] then return false,0;end if;
    end for;
  end if;
  // Generous t-adic guard, followed by actual-precision checks on every
  // extracted coefficient. The p-adic coefficient modulus is not involved.
  prec:=jet_order+2*pw+pi+2;L<t>:=LaurentSeriesRing(Rationals(),prec);LY<y>:=PolynomialRing(L);
  timer:=coho_profile_start("v9_fibre_taylor_setup",profile);
  f:=LY![Evaluate(c,t+a):c in Coefficients(Q)];
  b:=[LY![Evaluate(c,t+a):c in Eltseq(W[i])]:i in [1..d]];
  WI:=Matrix(L,d,d,[Evaluate(c,t+a):c in Eltseq(Wi)]);
  A:=Rationals();
  if coefficient_precision gt 0 then
    // Reduce exact input jets coefficientwise, only after certifying every
    // denominator is a p-adic unit. All subsequent arithmetic is EXACT in
    // Z/p^N Z; N is the original point-lift working precision.
    jets:=Coefficients(f) cat &cat[Coefficients(v):v in b] cat Eltseq(WI);
    if not &and[Valuation(c,p) ge 0:c in &cat[Coefficients(v):v in jets]|c ne 0] then return false,0;end if;
    A:=IntegerRing(p^coefficient_precision);LA<tt>:=LaurentSeriesRing(A,prec);LAY:=PolynomialRing(LA);
    function ConvertJet(v)
      if IsZero(v) then return O(tt^AbsolutePrecision(v));end if;
      return (LA![A!c:c in Coefficients(v)])*tt^Valuation(v)+O(tt^AbsolutePrecision(v));
    end function;
    f:=LAY![ConvertJet(v):v in Coefficients(f)];
    b:=[LAY![ConvertJet(v):v in Coefficients(bi)]:bi in b];
    WI:=Matrix(LA,d,d,[ConvertJet(v):v in Eltseq(WI)]);L:=LA;
  end if;
  coho_profile_end("v9_fibre_taylor_setup",timer,profile);
  timer:=coho_profile_start("v9_fibre_multiplication",profile);
  AP:=PolynomialRing(A);
  function Extract(c)
    assert AbsolutePrecision(c) ge jet_order;
    return jet_order eq 1 select A!Coefficient(c,0) else AP![Coefficient(c,k):k in [0..jet_order-1]];
  end function;
  products:=AssociativeArray();
  for i in [1..d],j in [i..d] do
    h:=(b[i]*b[j]) mod f;
    v:=Vector(L,[Coefficient(h,k):k in [0..d-1]])*WI;
    assert &and[AbsolutePrecision(c) gt 0:c in Eltseq(v)];
    // Closure follows from the supplied integral-basis contract, and its
    // needed local consequence is independently checked here.
    assert &and[IsZero(c) or Valuation(c) ge 0:c in Eltseq(v)];
    products[<i,j>]:=[Extract(c):c in Eltseq(v)];
  end for;
  B:=jet_order eq 1 select A else AP;
  mul:=[Matrix(B,d,d,&cat[products[<Min(i,j),Max(i,j)>]:j in [1..d]]):i in [1..d]];
  assert &and[AbsolutePrecision(WI[1,j]) gt 0 and (IsZero(WI[1,j]) or Valuation(WI[1,j]) ge 0):j in [1..d]];
  one:=[Extract(WI[1,j]):j in [1..d]];
  unit_defect:=&+[one[i]*mul[i]:i in [1..d]]-IdentityMatrix(B,d);
  assert jet_order eq 1 select IsZero(unit_defect) else &and[c mod AP.1^jet_order eq 0:c in Eltseq(unit_defect)];
  coho_profile_end("v9_fibre_multiplication",timer,profile);
  if coefficient_precision eq 0 and not &and[Valuation(c,p) ge 0:c in one cat &cat[Eltseq(M):M in mul]|c ne 0] then return false,0;end if;
  return true,rec<V9FiberRF|Q:=Q,W:=W,a:=a,p:=p,multiplication:=mul,one:=one,coefficient_precision:=coefficient_precision,jet_order:=jet_order>;
end function;

// A simple eigencharacter of a finite free algebra lifts uniquely. Select a
// separating element modulo p first, then lift its eigenvalue and solve a
// linear system with UNIT determinant. Verify every algebra product on the
// resulting character, all residues and the full working precision.
function V9LiftFiberCharacter(C,residue,K : profile:=true)
  p:=C`p;k:=GF(p);d:=#C`one;N:=Precision(K);
  assert C`jet_order eq 1;
  assert Prime(K) eq p and #residue eq d;
  assert C`coefficient_precision eq 0 or C`coefficient_precision ge N;
  ms:=[ChangeRing(M,k):M in C`multiplication];
  rr:=[k!a:a in residue];selected:=false;weights:=[k|];
  timer:=coho_profile_start("v9_fibre_separating_element",profile);
  // Deterministic candidates. Failure is a guard, never a claim that a disk
  // has no lift: the established minimal-polynomial fallback remains.
  candidates:=[[Integers()|i eq j select 1 else 0:j in [1..d]]:i in [1..d]];
  candidates cat:=[[Integers()|(j-1)^i:j in [1..d]]:i in [1..2*d]];
  for w in candidates do
    M:=&+[(k!w[i])*ms[i]:i in [1..d]];lambda:=&+[(k!w[i])*rr[i]:i in [1..d]];
    f:=CharacteristicPolynomial(M);
    if Evaluate(f,lambda) eq 0 and Evaluate(Derivative(f),lambda) ne 0 then
      selected:=true;weights:=w;break;
    end if;
  end for;
  coho_profile_end("v9_fibre_separating_element",timer,profile);
  if not selected then return false,[];end if;
  timer:=coho_profile_start("v9_fibre_character_lift",profile);
  MQ:=&+[weights[i]*C`multiplication[i]:i in [1..d]];
  function LiftScalar(c)
    return C`coefficient_precision eq 0 select K!c else K!(Integers()!c);
  end function;
  function LiftMatrix(M)
    return Matrix(K,d,d,[LiftScalar(c):c in Eltseq(M)]);
  end function;
  f:=PolynomialRing(K)![LiftScalar(c):c in Coefficients(CharacteristicPolynomial(MQ))];lambdaK:=K!Integers()!lambda;
  ok,lambdaK:=FastSimpleHenselLift(f,lambdaK);assert ok;
  M0:=M-lambda*IdentityMatrix(k,d);one:=Vector(k,C`one);
  rows:=[RSpace(k,d)|one];indices:=[];
  for i in [1..d] do
    if Rank(Matrix(rows cat [M0[i]])) gt #rows then
      Append(~rows,M0[i]);Append(~indices,i);
    end if;
  end for;
  assert #rows eq d;
  MK:=LiftMatrix(MQ)-lambdaK*IdentityMatrix(K,d);
  AA:=Matrix([Vector(K,[LiftScalar(c):c in C`one])] cat [MK[i]:i in indices]);
  assert Valuation(Determinant(AA)) eq 0;
  values:=Vector(K,[K!1] cat [K!0:i in [2..d]])*Transpose(AA)^-1;
  assert &and[AbsolutePrecision(c) ge N:c in Eltseq(values)];
  assert [k!c:c in Eltseq(values)] eq rr;
  for i in [1..d] do
    defect:=values*Transpose(LiftMatrix(C`multiplication[i]))-values[i]*values;
    assert &and[AbsolutePrecision(c) ge N and Valuation(c) ge N:c in Eltseq(defect)];
  end for;
  coho_profile_end("v9_fibre_character_lift",timer,profile);
  return true,Eltseq(values);
end function;

// Ramified x-fibres: solve the normalized algebra's multiplication equations
// with the known local coordinate fixed. No primitive element or global
// elimination is required. A unit Jacobian minor is selected modulo p; the
// multidimensional Hensel lemma then certifies existence and uniqueness.
// The omitted Taylor tail is O(p^N), because x-a is in p Z_p and the input
// unit-denominator guard proves integrality of the entire analytic tail.
function V9LiftLocalCharacter(C,residue,index,K : profile:=true)
  p:=C`p;k:=GF(p);N:=Precision(K);d:=#C`one;
  assert index in [1..d] and C`jet_order ge N and C`coefficient_precision ge N;
  timer:=coho_profile_start("v9_local_character_lift",profile);
  P:=PolynomialRing(K);
  mul:=[Matrix(P,d,d,[P![K!(Integers()!a):a in Coefficients(c)]:c in Eltseq(M)]):M in C`multiplication];
  one:=[P![K!(Integers()!a):a in Coefficients(c)]:c in C`one];
  target:=K!(Integers()!residue[index]);
  pairs:=[<i,j>:i,j in [1..d]|i le j];
  function System(v)
    t:=v[1];b:=[v[i+1]:i in [1..d]];values:=[];rows:=[];
    for pair in pairs do
      i,j:=Explode(pair);cs:=[Evaluate(mul[i][j,l],t):l in [1..d]];
      Append(~values,b[i]*b[j]-&+[cs[l]*b[l]:l in [1..d]]);
      row:=[-&+[Evaluate(Derivative(mul[i][j,l]),t)*b[l]:l in [1..d]]] cat [-c:c in cs];
      row[i+1]+:=b[j];row[j+1]+:=b[i];Append(~rows,row);
    end for;
    cs:=[Evaluate(c,t):c in one];Append(~values,&+[cs[l]*b[l]:l in [1..d]]-1);
    Append(~rows,[&+[Evaluate(Derivative(one[l]),t)*b[l]:l in [1..d]]] cat cs);
    Append(~values,b[index]-target);Append(~rows,[K|i eq index+1 select 1 else 0:i in [1..d+1]]);
    return Vector(K,values),Matrix(K,rows);
  end function;
  v:=Vector(K,[K!0] cat [K!(Integers()!a):a in residue]);
  vals,J:=System(v);if not &and[Valuation(a) ge 1:a in Eltseq(vals)] then return false,0,[];end if;
  // Always include the local-coordinate equation, then choose independent
  // multiplication/unit equations. The full overdetermined system is checked
  // afterwards; a partial system alone is never accepted.
  indices:=[Nrows(J)];rows:=[ChangeRing(J,k)[Nrows(J)]];
  for i in [1..Nrows(J)-1] do
    row:=ChangeRing(J,k)[i];
    if Rank(Matrix(rows cat [row])) gt #rows then Append(~rows,row);Append(~indices,i);end if;
    if #rows eq d+1 then break;end if;
  end for;
  if #rows ne d+1 then return false,0,[];end if;
  for step in [1..Ceiling(Log(2,N))+2] do
    if &and[Valuation(a) ge N:a in Eltseq(vals)] then break;end if;
    JJ:=Matrix([J[i]:i in indices]);assert Valuation(Determinant(JJ)) eq 0;
    v-:=Vector(K,[vals[i]:i in indices])*Transpose(JJ)^-1;
    vals,J:=System(v);
  end for;
  assert &and[AbsolutePrecision(a) ge N and Valuation(a) ge N:a in Eltseq(vals)];
  assert &and[AbsolutePrecision(a) ge N:a in Eltseq(v)];
  assert Valuation(v[1]) ge 1 and [k!v[i+1]:i in [1..d]] eq residue;
  coho_profile_end("v9_local_character_lift",timer,profile);
  return true,K!C`a+v[1],[v[i+1]:i in [1..d]];
end function;

// The radical of a finite Q-algebra is exactly the kernel of its trace
// pairing. Compute that pairing directly from Newton sums in the POWER
// basis, rather than constructing the full rational multiplication table.
// This exact certificate lets us lift a ramified fibre's reduced points.
function V9ExactFiberRadical(Q,W,a : profile:=true)
  timer:=coho_profile_start("v9_fibre_exact_trace_radical",profile);
  d:=Degree(Q);R:=Parent(Numerator(W[1,1]));lin:=R.1-a;
  pw:=Max([Integers()|0] cat [Valuation(Denominator(c),lin)-Valuation(Numerator(c),lin):c in Eltseq(W)|c ne 0]);
  L<t>:=LaurentSeriesRing(Rationals(),2*pw+3);
  cs:=[L|Evaluate(Coefficient(Q,j),a+t):j in [0..d]];
  assert LeadingCoefficient(Q) eq 1;
  sums:=[L!d];
  for m in [1..2*d-2] do
    v:=L!0;
    for j in [1..Min(m-1,d)] do v+:=cs[d-j+1]*sums[m-j+1];end for;
    if m le d then v+:=m*cs[d-m+1];end if;
    Append(~sums,-v);
  end for;
  H:=Matrix(L,d,d,[sums[i+j-1]:i,j in [1..d]]);
  WW:=Matrix(L,d,d,[Evaluate(c,a+t):c in Eltseq(W)]);
  T:=WW*H*Transpose(WW);
  assert &and[AbsolutePrecision(c) gt 0 and (IsZero(c) or Valuation(c) ge 0):c in Eltseq(T)];
  T0:=Matrix(Rationals(),d,d,[Coefficient(c,0):c in Eltseq(T)]);
  radical:=BasisMatrix(Kernel(T0));
  coho_profile_end("v9_fibre_exact_trace_radical",timer,profile);
  return radical;
end function;

function V9LiftReducedFiberCharacter(C,residue,K,radical : profile:=true)
  p:=C`p;k:=GF(p);d:=#C`one;N:=Precision(K);
  assert C`jet_order eq 1 and C`coefficient_precision ge N;
  timer:=coho_profile_start("v9_reduced_fibre_character",profile);
  // Clearing denominators independently in each exact kernel row preserves
  // its Q-span. A rank drop mod p rejects this shortcut.
  rows:=[];
  for row in Rows(radical) do
    vals:=Eltseq(row);den:=LCM([Denominator(c):c in vals]);
    ints:=[Integers()!(den*c):c in vals];content:=GCD(ints);
    Append(~rows,[K!(c div content):c in ints]);
  end for;
  if #rows eq 0 then return false,[];end if;
  rad:=Matrix(K,rows);if Rank(ChangeRing(rad,k)) ne Nrows(rad) then return false,[];end if;
  ms:=[Matrix(K,d,d,[K!(Integers()!c):c in Eltseq(M)]):M in C`multiplication];
  one:=[K!(Integers()!c):c in C`one];
  pairs:=[<i,j>:i,j in [1..d]|i le j];
  function System(v)
    values:=[];rr:=[];
    for pair in pairs do
      i,j:=Explode(pair);cs:=Eltseq(ms[i][j]);
      Append(~values,v[i]*v[j]-&+[cs[l]*v[l]:l in [1..d]]);
      row:=[-c:c in cs];row[i]+:=v[j];row[j]+:=v[i];Append(~rr,row);
    end for;
    Append(~values,&+[one[l]*v[l]:l in [1..d]]-1);Append(~rr,one);
    for row in Rows(rad) do Append(~values,&+[row[l]*v[l]:l in [1..d]]);Append(~rr,Eltseq(row));end for;
    return Vector(K,values),Matrix(K,rr);
  end function;
  v:=Vector(K,[K!(Integers()!a):a in residue]);vals,J:=System(v);
  if not &and[Valuation(c) ge 1:c in Eltseq(vals)] then return false,[];end if;
  inds:=[];chosen:=[RSpace(k,d)|];J0:=ChangeRing(J,k);
  for i in [1..Nrows(J)] do
    if Rank(Matrix(chosen cat [J0[i]])) gt #chosen then Append(~inds,i);Append(~chosen,J0[i]);end if;
    if #chosen eq d then break;end if;
  end for;
  if #chosen ne d then return false,[];end if;
  for step in [1..Ceiling(Log(2,N))+2] do
    if &and[Valuation(c) ge N:c in Eltseq(vals)] then break;end if;
    JJ:=Matrix([J[i]:i in inds]);assert Valuation(Determinant(JJ)) eq 0;
    v-:=Vector(K,[vals[i]:i in inds])*Transpose(JJ)^-1;vals,J:=System(v);
  end for;
  assert &and[AbsolutePrecision(c) ge N and Valuation(c) ge N:c in Eltseq(vals)];
  assert &and[AbsolutePrecision(c) ge N:c in Eltseq(v)] and [k!c:c in Eltseq(v)] eq residue;
  coho_profile_end("v9_reduced_fibre_character",timer,profile);
  return true,Eltseq(v);
end function;

// The same finite-algebra specialization at a simple p-adic root of r.
// Denominators are certified to be supported on r. Since r'(a) is a unit,
// each denominator is t^m times a unit in the corresponding completed local
// ring. Arithmetic is performed in (Z/p^N)[[t]][1/t]; no global elimination
// or exact number field is constructed.
function V9NormalizedPadicFiber(Q,W,Wi,r,a,K : profile:=true)
  p:=Prime(K);N:=Precision(K);A:=IntegerRing(p^N);AP<T>:=PolynomialRing(A);d:=Degree(Q);
  assert Valuation(Evaluate(r,a)) ge N and Valuation(Evaluate(Derivative(r),a)) eq 0;
  timer:=coho_profile_start("v9_padic_fibre_setup",profile);
  base:=Parent(r);rr:=base!r;input:=Coefficients(Q) cat Eltseq(W) cat Eltseq(Wi);
  polys:=[* *];maxpole:=0;
  for c in input do
    num:=Numerator(c);den:=Denominator(c);
    if not &and[Valuation(v,p) ge 0:v in Coefficients(num) cat Coefficients(den)|v ne 0] then return false,0;end if;
    remaining:=den;
    while Degree(remaining) gt 0 do
      g:=GCD(remaining,rr);if Degree(g) eq 0 then return false,0;end if;
      remaining:=remaining div g;
    end while;
    if Valuation(Coefficient(remaining,0),p) ne 0 then return false,0;end if;
    nn:=Evaluate(AP![A!v:v in Coefficients(num)],T+A!(Integers()!a));
    dd:=Evaluate(AP![A!v:v in Coefficients(den)],T+A!(Integers()!a));
    m:=0;while Coefficient(dd,m) eq 0 and m le Degree(den) do m+:=1;end while;
    if m gt Degree(den) or GCD(Integers()!Coefficient(dd,m),p) ne 1 then return false,0;end if;
    maxpole:=Max(maxpole,m);Append(~polys,<nn,dd,m>);
  end for;
  if maxpole gt 64 then return false,0;end if;
  prec:=3*maxpole+4;L<t>:=LaurentSeriesRing(A,prec);LY:=PolynomialRing(L);
  values:=[L|];
  for entry in polys do
    nn,dd,m:=Explode(entry);
    u:=AP![Coefficient(dd,j):j in [m..Degree(dd)]];
    Append(~values,(Evaluate(nn,t)/Evaluate(u,t))*t^-m);
  end for;
  f:=LY!values[1..d+1];offset:=d+1;
  WW:=Matrix(L,d,d,values[offset+1..offset+d*d]);offset+:=d*d;
  WI:=Matrix(L,d,d,values[offset+1..offset+d*d]);
  b:=[LY!Eltseq(WW[i]):i in [1..d]];
  coho_profile_end("v9_padic_fibre_setup",timer,profile);
  timer:=coho_profile_start("v9_padic_fibre_multiplication",profile);
  products:=AssociativeArray();
  for i in [1..d],j in [i..d] do
    h:=(b[i]*b[j]) mod f;v:=Vector(L,[Coefficient(h,k):k in [0..d-1]])*WI;
    assert &and[AbsolutePrecision(c) gt 0 and (IsZero(c) or Valuation(c) ge 0):c in Eltseq(v)];
    products[<i,j>]:=[Coefficient(c,0):c in Eltseq(v)];
  end for;
  mul:=[Matrix(A,d,d,&cat[products[<Min(i,j),Max(i,j)>]:j in [1..d]]):i in [1..d]];
  assert &and[AbsolutePrecision(WI[1,j]) gt 0 and (IsZero(WI[1,j]) or Valuation(WI[1,j]) ge 0):j in [1..d]];
  one:=[Coefficient(WI[1,j],0):j in [1..d]];
  assert &+[one[i]*mul[i]:i in [1..d]] eq IdentityMatrix(A,d);
  coho_profile_end("v9_padic_fibre_multiplication",timer,profile);
  return true,rec<V9FiberRF|Q:=Q,W:=W,a:=a,p:=p,multiplication:=mul,one:=one,coefficient_precision:=N,jet_order:=1>;
end function;
