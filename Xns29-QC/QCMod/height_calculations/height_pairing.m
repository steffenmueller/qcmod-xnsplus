// Precision-controlled symmetric equivariant pairings and rank-driven fitting.
// A zero Smith pivot means zero at the supplied precision, not an exact
// algebraic identity. No genus-sized or cyclic Hecke module is assumed.

function QCHP_minprec(xs)
  return Minimum([Infinity()] cat [AbsolutePrecision(x):x in Eltseq(xs)]);
end function;

function QCHP_minval(xs)
  return Minimum([Infinity()] cat [Valuation(x):x in Eltseq(xs)]);
end function;

function QCHP_cap(x,K,n)
  if Type(x) in {FldRatElt,RngIntElt} then
    n:=Integers()!n;
  else
    n:=Integers()!Minimum(n,AbsolutePrecision(x));
  end if;
  return K!Rationals()!x+O(K!Prime(K)^n);
end function;

QCHeightBasisRF:=recformat<basis,flat,dimension,precision,input_precision,
  smith_valuations,equation_scale,constraint_rank>;

function QC_height_pairing_basis(operators,p,n : min_precision:=3,printlevel:=0)
  assert IsPrime(p) and #operators gt 0 and n ge min_precision;
  g:=Nrows(operators[1]); assert g gt 0;
  assert &and[Nrows(T) eq g and Ncols(T) eq g:T in operators];
  // Extra relative precision accommodates nonintegral operator entries.
  v:=Minimum([0] cat &cat[[Valuation(Rationals()!c,p):c in Eltseq(T)]:T in operators]);
  K:=pAdicField(p,n-Integers()!v);
  Ts:=[*Matrix(K,g,g,[QCHP_cap(c,K,n):c in Eltseq(T)]):T in operators*];
  actual_n:=Integers()!Minimum(n,Minimum([QCHP_minprec(Eltseq(T)):T in Ts]));
  // Use explicit loops: Magma's multi-index comprehensions are column-major.
  pairs:=[];
  for i in [1..g] do
    for j in [i..g] do Append(~pairs,<i,j>); end for;
  end for;
  m:=#pairs; eqs:=[];
  for ij in pairs do
    B:=ZeroMatrix(K,g,g); B[ij[1],ij[2]]:=1; B[ij[2],ij[1]]:=1;
    Append(~eqs,&cat[Eltseq(T*B-B*Transpose(T)):T in Ts]);
  end for;
  E:=Matrix(K,eqs); actual_n:=Integers()!Minimum(actual_n,QCHP_minprec(Eltseq(E)));
  s:=QCHP_minval(Eltseq(E));
  if s ge actual_n then
    rows:=IdentityMatrix(Integers(),m); r:=0; vals:=[]; usable:=actual_n; s:=0;
  else
    s:=Integers()!s; precision0:=actual_n-s;
    Z:=pAdicRing(p,precision0); E0:=Matrix(Z,m,Ncols(E),Eltseq(E/p^s));
    D,U,V:=SmithForm(E0);
    working:=Integers()!Minimum([precision0,QCHP_minprec(Eltseq(D)),
      QCHP_minprec(Eltseq(U)),QCHP_minprec(Eltseq(V))]);
    vals:=[Integers()!Minimum(working,Valuation(D[i,i])):i in [1..m]];
    r:=#[a:a in vals|a lt working];
    assert &and[vals[i] lt working:i in [1..r]];
    assert &and[vals[i] eq working:i in [r+1..m]];
    loss:=Maximum([0] cat vals[1..r]);
    usable:=working-loss;
    if usable lt min_precision then
      error Sprintf("HEIGHT_PAIRING_PRECISION: constraints leave %o digits (need %o); increase certified operator precision",usable,min_precision);
    end if;
    assert Rank(ChangeRing(U,GF(p))) eq m;
    if r eq m then error "HEIGHT_PAIRING: no symmetric equivariant directions at this precision"; end if;
    free:=Submatrix(U,r+1,1,m-r,m);
    assert Rank(ChangeRing(free,GF(p))) eq m-r;
    assert QCHP_minval(Eltseq(free*E0)) ge working;
    rows:=Matrix(Integers(),m-r,m,[Integers()!x:x in Eltseq(free)]);
  end if;
  if usable lt min_precision then error "HEIGHT_PAIRING_PRECISION: insufficient input precision"; end if;
  basis:=[* *];
  for k in [1..Nrows(rows)] do
    B:=ZeroMatrix(Rationals(),g,g);
    for j in [1..m] do
      B[pairs[j,1],pairs[j,2]]:=rows[k,j]; B[pairs[j,2],pairs[j,1]]:=rows[k,j];
    end for;
    assert &and[QCHP_minval(Eltseq(T*ChangeRing(B,K)-ChangeRing(B,K)*Transpose(T))) ge actual_n:T in Ts];
    Append(~basis,B);
  end for;
  if printlevel gt 0 then
    printf "HEIGHT_PAIRING_BASIS genus=%o dimension=%o constraints=%o input_precision=%o usable_precision=%o equation_scale=%o smith=%o\n",
      g,#basis,r,actual_n,usable,s,vals;
  end if;
  return rec<QCHeightBasisRF|basis:=basis,flat:=rows,dimension:=#basis,
    precision:=usable,input_precision:=actual_n,smith_valuations:=vals,
    equation_scale:=s,constraint_rank:=r>;
end function;

function QC_height_pairing_raw(Phi,beta,g)
  S:=BaseRing(Phi);
  return Vector(S,[Phi[i+1,1]:i in [1..g]]),
    Vector(S,[Phi[2*g+2,g+1+i]-beta[i]:i in [1..g]]);
end function;

function QC_height_pairing_tensor(a,b,space,cap)
  S:=BaseRing(Parent(a)); g:=Nrows(space`basis[1]);
  assert #Eltseq(a) eq g and #Eltseq(b) eq g;
  values:=[S|];
  for B in space`basis do
    left:=a*ChangeRing(B,S);
    Append(~values,&+[left[j]*b[j]:j in [1..g]]);
  end for;
  if Type(a[1]) eq FldPadElt then
    n:=Integers()!Minimum(cap,space`precision+QCHP_minval(Eltseq(a))+QCHP_minval(Eltseq(b)));
    return Vector(S,[QCHP_cap(v,S,n):v in values]),n;
  end if;
  av:=Minimum([Infinity()] cat &cat[[Valuation(c):c in Coefficients(v)]:v in Eltseq(a)]);
  bv:=Minimum([Infinity()] cat &cat[[Valuation(c):c in Coefficients(v)]:v in Eltseq(b)]);
  n:=Integers()!Minimum(cap,space`precision+av+bv);
  K:=BaseRing(S); t:=S.1; capped:=[];
  for v in values do
    order:=Integers()!AbsolutePrecision(v);
    assert Valuation(v) ge 0 and order gt 0;
    f:=S!0+O(t^order);
    for e in [0..order-1] do f+:=QCHP_cap(Coefficient(v,e),K,n)*t^e; end for;
    Append(~capped,f);
  end for;
  return Vector(S,capped),n;
end function;

function QCHP_visible_rank(A)
  if Nrows(A) eq 0 or Ncols(A) eq 0 then return 0; end if;
  n:=Integers()!QCHP_minprec(Eltseq(A));
  if n le 0 then return 0; end if;
  p:=Prime(BaseRing(A));
  assert QCHP_minval(Eltseq(A)) ge 0;
  D:=SmithForm(Matrix(pAdicRing(p,n),Nrows(A),Ncols(A),Eltseq(A)));
  return #[i:i in [1..Minimum(Nrows(D),Ncols(D))]|
    Valuation(D[i,i]) lt AbsolutePrecision(D[i,i])];
end function;

QCHeightFitRF:=recformat<rank,dimension,p,scale,selected,columns,A0,Cinv,
  heights,cap,coefficients,status,reserved>;

function QC_height_pairing_fit(rows,m,p : reserved_rows:=[])
  assert IsPrime(p) and m gt 0;
  assert &and[i ge 1:i in reserved_rows];
  training:=[i:i in [1..#rows]|i notin reserved_rows];
  assert &and[#Eltseq(row[7]) eq m:row in rows];
  caps:=[Integers()!Minimum([row[6],QCHP_minprec(Eltseq(row[7])),AbsolutePrecision(row[5])]):row in rows];
  cap:=#training eq 0 select 1 else Minimum([caps[i]:i in training]);
  floor:=Minimum([0] cat [QCHP_minval(Eltseq(row[7])):row in rows] cat [Valuation(row[5]):row in rows]);
  K:=pAdicField(p,Maximum(2,cap-Integers()!floor));
  fit:=rec<QCHeightFitRF|rank:=0,dimension:=m,p:=p,scale:=0,selected:=[],columns:=[],
    A0:=ZeroMatrix(K,0,m),Cinv:=ZeroMatrix(K,0,0),heights:=ZeroMatrix(K,0,1),
    cap:=cap,coefficients:=ZeroMatrix(K,m,1),status:="UNDERDETERMINED",reserved:=reserved_rows>;
  if #training eq 0 or cap le 0 then return fit; end if;
  A:=Matrix(K,[[QCHP_cap(v,K,cap):v in Eltseq(row[7])]:row in rows]);
  s:=Minimum([QCHP_minval(Eltseq(A[i])):i in training]);
  if s ge cap then return fit; end if;
  s:=Integers()!s; A0:=A/p^s;
  selected:=[]; Af:=ZeroMatrix(GF(p),0,m);
  // Prefer unit pivots, then use visible nonunit pivots if necessary.
  for i in training do
    next:=VerticalJoin(Af,Matrix(GF(p),1,m,Eltseq(A0[i])));
    if Rank(next) gt #selected then Af:=next; Append(~selected,i); end if;
  end for;
  if #selected lt m then
    for i in training do
      if i in selected then continue; end if;
      test:=Matrix(K,[Eltseq(A0[j]):j in selected cat [i]]);
      if QCHP_visible_rank(test) gt #selected then Append(~selected,i); end if;
      if #selected eq m then break; end if;
    end for;
  end if;
  r:=#selected;
  if r eq 0 then return fit; end if;
  selectedA:=Matrix(K,[Eltseq(A0[i]):i in selected]);
  cols:=[]; Cf:=ZeroMatrix(GF(p),r,0);
  for j in [1..m] do
    next:=HorizontalJoin(Cf,Matrix(GF(p),r,1,[selectedA[i,j]:i in [1..r]]));
    if Rank(next) gt #cols then Cf:=next; Append(~cols,j); end if;
  end for;
  if #cols lt r then
    for j in [1..m] do
      if j in cols then continue; end if;
      test:=Matrix(K,[[selectedA[i,k]:k in cols cat [j]]:i in [1..r]]);
      if QCHP_visible_rank(test) gt #cols then Append(~cols,j); end if;
      if #cols eq r then break; end if;
    end for;
  end if;
  assert #cols eq r;
  C:=Matrix(K,[[selectedA[i,j]:j in cols]:i in [1..r]]);
  inv:=C^-1;
  err:=C*inv-IdentityMatrix(K,r);
  checkcap:=Integers()!Minimum(cap-s,QCHP_minprec(Eltseq(err)));
  if checkcap le 0 then error "HEIGHT_PAIRING_PRECISION: pivot inverse has no certified digits"; end if;
  assert QCHP_minval(Eltseq(err)) ge checkcap;
  hs:=Matrix(K,r,1,[QCHP_cap(rows[i,5],K,cap):i in selected]);
  d:=inv*hs; coeffs:=ZeroMatrix(K,m,1);
  // Inversion bound (I'): C is known to cap-s digits, hs to cap digits.
  vinv:=QCHP_minval(Eltseq(inv));
  if cap-s+vinv le 0 then error "HEIGHT_PAIRING_PRECISION: pivot inverse has no certified digits"; end if;
  dcap:=Integers()!Minimum(cap+vinv,cap-s+2*vinv+QCHP_minval(Eltseq(hs)));
  for i in [1..r] do d[i,1]:=d[i,1]+O((K!p)^dcap); end for;
  for i in [1..r] do coeffs[cols[i],1]:=d[i,1]/p^s; end for;
  return rec<QCHeightFitRF|rank:=r,dimension:=m,p:=p,scale:=s,selected:=selected,
    columns:=cols,A0:=selectedA,Cinv:=inv,heights:=hs,cap:=cap,coefficients:=coeffs,
    status:=r eq m select "FULL_RANK" else "UNDERDETERMINED",reserved:=reserved_rows>;
end function;

// Rank and conditioning alone choose the training points. The RHS is masked
// before testing a candidate, so even reserved height values cannot influence
// this choice. A constant second-extension translation can make two points
// degenerate for one correspondence family and independent for another.
// Never assume correspondence image rank equals observable height-fit rank.
function QC_height_fit_condition_score(fit)
  if fit`rank eq 0 then return -Infinity();end if;
  // Conservative digit budget for a unit-sized RHS. This is a selection score,
  // not a claim about the achieved precision of the actual fitted heights.
  inverse_loss:=Maximum(0,-QCHP_minval(Eltseq(fit`Cinv)));
  return fit`cap-fit`scale-inverse_loss;
end function;

function QC_height_minimal_point_fit(rows,m,p,max_points,reserved)
  points:=[];
  for i in [1..#rows] do
    if i notin reserved then Include(~points,rows[i][2]);end if;
  end for;
  best:=QC_height_pairing_fit(rows,m,p:reserved_rows:=[1..#rows]);chosen:=[];
  best_score:=-Infinity();
  candidates:=[ [P] : P in points ];
  if max_points eq 2 then
    candidates cat:= [[points[i],points[j]]:i,j in [1..#points]|i lt j];
  end if;
  masked:=rows;
  for i in [1..#rows] do
    masked[i][5]:=rows[i][5]-rows[i][5];
  end for;
  for candidate in candidates do
    held:=[i:i in [1..#rows]|i in reserved or rows[i][2] notin candidate];
    trial:=QC_height_pairing_fit(masked,m,p:reserved_rows:=held);
    score:=QC_height_fit_condition_score(trial);
    // Full rank takes priority. At equal rank prefer fewer points, then the
    // better-conditioned pivot. Stable enumeration resolves exact ties.
    better:=trial`rank gt best`rank;
    if trial`rank eq best`rank and trial`rank gt 0 then
      better:=#candidate lt #chosen or (#candidate eq #chosen and score gt best_score);
    end if;
    if better then best:=trial;chosen:=candidate;best_score:=score;end if;
  end for;
  held:=[i:i in [1..#rows]|i in reserved or rows[i][2] notin chosen];
  return QC_height_pairing_fit(rows,m,p:reserved_rows:=held),chosen;
end function;

function QC_height_pairing_ready(fit,nobservations,min_heldout)
  return fit`rank eq fit`dimension and nobservations-fit`rank ge min_heldout and
    &and[i le nobservations:i in fit`reserved];
end function;

function QC_height_pairing_evaluate(q,h,cap,fit)
  if fit`rank eq 0 then return 0,0,0,"UNDERDETERMINED",0; end if;
  K:=BaseRing(fit`A0); p:=fit`p; m:=fit`dimension;
  q:=Vector(K,[QCHP_cap(v,K,cap):v in Eltseq(q)]);
  w:=Matrix(K,1,fit`rank,[q[j]/p^fit`scale:j in fit`columns])*fit`Cinv;
  // Restore the original tensor units before comparing precision with the
  // height residual. q/p^scale loses scale digits during normalization;
  // charging its unscaled precision here would count that loss again.
  free:=(Matrix(K,1,m,Eltseq(q/p^fit`scale))-w*fit`A0)*p^fit`scale;
  pred:=(w*fit`heights)[1,1]; res:=pred-QCHP_cap(h,K,cap);
  n:=Integers()!Minimum([cap,AbsolutePrecision(res),QCHP_minprec(Eltseq(free))]);
  visible:=QCHP_minval(Eltseq(free)) lt n;
  if fit`rank eq m and n gt 0 and visible then
    error "HEIGHT_PAIRING: full-rank reconstruction has an unexplained free direction";
  end if;
  status:=n le 0 select "INSUFFICIENT_PRECISION" else
    (visible select "NOT_DETERMINED_BY_TRAINING" else
    (Valuation(res) lt n select "INCONSISTENT" else "AGREES_AT_WORKING_PRECISION"));
  return pred,res,n,status,QCHP_minval(Eltseq(free));
end function;

function QC_height_pairing_finish(rows,fit : min_precision:=3,min_heldout:=0,prefix:="",printlevel:=0)
  if not &and[i le #rows:i in fit`reserved] then
    error "HEIGHT_PAIRING: requested held-out observations were not collected";
  end if;
  if fit`rank ne fit`dimension then
    error Sprintf("HEIGHT_PAIRING_UNDERDETERMINED: certified rank %o of %o from %o equations; the chosen training points do not span this pairing space; choose independent points by tensor rank, add valid height data, or increase precision",fit`rank,fit`dimension,#rows);
  end if;
  heldout:=#rows-#fit`selected;
  if heldout lt min_heldout then error "HEIGHT_PAIRING: insufficient held-out equations"; end if;
  if #prefix gt 0 then
    // Diagnostic coefficients are explicitly unvalidated. The established
    // success-only height_coefficients file is still written after checks.
    F:=Open(prefix cat "_height_fit_diagnostic.m","w");
    fprintf F,"HeightFitValidated:=false; HeightDimension:=%o; HeightRank:=%o;\n",
      fit`dimension,fit`rank;
    fprintf F,"HeightFitCap:=%o; HeightFitScale:=%o; HeightFitInverseMinValuation:=%o; SelectedRows:=%o; ReservedRows:=%o;\n",
      fit`cap,fit`scale,QCHP_minval(Eltseq(fit`Cinv)),fit`selected,fit`reserved;
    fprintf F,"HeightCoefficientPrecisions:=%o;\n",[AbsolutePrecision(v):v in Eltseq(fit`coefficients)];
    fprintf F,"HeightCoefficients:=Matrix(Rationals(),%o,1,%o);\n",
      fit`dimension,[Rationals()!v:v in Eltseq(fit`coefficients)];
    delete F;
    F:=Open(prefix cat "_height_checks.tsv","w");
    fprintf F,"row\tcorrespondence\tpoint\tfitted\ttest_precision\tresidual_valuation\tstatus\n";
    delete F;
  end if;
  checks:=[* *]; tested_min:=Infinity();
  for i in [1..#rows] do
    row:=rows[i]; pred,res,n,status,freeval:=QC_height_pairing_evaluate(row[7],row[5],row[6],fit);
    Append(~checks,<i,row[1],row[2],i in fit`selected,n,Valuation(res),status>);
    if #prefix gt 0 then
      F:=Open(prefix cat "_height_checks.tsv","a");
      fprintf F,"%o\t%o\t%o\t%o\t%o\t%o\t%o\n",
        i,row[1],row[2],i in fit`selected,n,Valuation(res),status;
      delete F; // Flush even the failing row before the error below.
    end if;
    if printlevel gt 0 then
      printf "HEIGHT_PAIRING_CHECK row=%o corr=%o fitted=%o precision=%o residual_valuation=%o status=%o\n",
        i,row[1],i in fit`selected,n,Valuation(res),status;
    end if;
    if status ne "AGREES_AT_WORKING_PRECISION" or n lt min_precision then
      error Sprintf("HEIGHT_PAIRING_CHECK_FAILED: row %o, %o, precision %o (need %o); fit cap %o, tensor scale %o, inverse minimum valuation %o",
        i,status,n,min_precision,fit`cap,fit`scale,QCHP_minval(Eltseq(fit`Cinv)));
    end if;
    tested_min:=Minimum(tested_min,n);
  end for;
  if #prefix gt 0 then
    F:=Open(prefix cat "_height_checks.tsv","w");
    fprintf F,"row\tcorrespondence\tpoint\tfitted\ttest_precision\tresidual_valuation\tstatus\n";
    for c in checks do fprintf F,"%o\t%o\t%o\t%o\t%o\t%o\t%o\n",c[1],c[2],c[3],c[4],c[5],c[6],c[7]; end for;
    delete F;
    F:=Open(prefix cat "_height_coefficients.m","w");
    fprintf F,"HeightDimension:=%o; SelectedRows:=%o;\n",fit`dimension,fit`selected;
    fprintf F,"HeightCoefficients:=Matrix(Rationals(),%o,1,%o);\n",fit`dimension,[Rationals()!v:v in Eltseq(fit`coefficients)];
    fprintf F,"HeightCoefficientPrecisions:=%o;\n",[AbsolutePrecision(v):v in Eltseq(fit`coefficients)];
    delete F;
  end if;
  printf "HEIGHT_PAIRING_FIT_PASS dimension=%o equations=%o heldout=%o minimum_check_precision=%o\n",fit`dimension,#rows,heldout,tested_min;
  return fit`coefficients;
end function;

procedure QC_height_pairing_export_points(prefix,c,rows)
  if #prefix eq 0 then return; end if;
  F:=Open(prefix cat Sprintf("_height_points_corr%o.tsv",c),"w");
  fprintf F,"correspondence\tx\ty\tkind\tindex\trational_representative\tabsolute_precision\tusable_precision\n";
  for row in rows do
    for k in [3,4,5,7] do
      values:=k eq 5 select [row[5]] else Eltseq(row[k]);
      kind:=k eq 3 select "E1" else (k eq 4 select "E2" else (k eq 5 select "local_height" else "tensor"));
      for j in [1..#values] do
        v:=values[j]; n:=Integers()!Minimum(row[6],AbsolutePrecision(v));
        fprintf F,"%o\t%o\t%o\t%o\t%o\t%o\t%o\t%o\n",c,row[2,1],row[2,2],kind,k eq 5 select 0 else j,Rationals()!v,AbsolutePrecision(v),n;
      end for;
    end for;
  end for;
  delete F;
end procedure;
