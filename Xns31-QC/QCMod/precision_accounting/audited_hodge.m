// A conservative Section 4.1 Hodge lambda certificate for the hybrid,
// unramified-at-infinity representation.  This certifies the operator on the
// WHOLE integral correspondence lattice, without evaluating one Hodge problem
// for each of its g(3g-1)/2-1 generators.  Every bound below uses exact rational
// coefficients.  The p-adic Smith computations certify denominators, not an
// approximation to the Hodge outputs.  Unsupported geometry fails closed.

function QCAuditLambdaMinVal(values,p)
  return Minimum([Infinity()] cat [Valuation(Rationals()!a,p):a in values|a ne 0]);
end function;

function QCAuditLambdaFieldMultiplication(K,p)
  if Type(K) eq FldRat then return 0; end if;
  if Characteristic(K) ne 0 or BaseField(K) cmpne Rationals() then
    error "HODGE_LAMBDA: only absolute number-field coefficient coordinates are supported";
  end if;
  d:=Degree(K);
  basis:=[K.1^(i-1):i in [1..d]];
  for i in [1..d] do
    if hodge_hybrid_Q_coordinates(basis[i]) ne
        [Rationals()|i eq j select 1 else 0:j in [1..d]] then
      error "HODGE_LAMBDA: unexpected number-field coefficient basis";
    end if;
  end for;
  // If coordinate vectors of a,b have valuations >= u,v, the coordinates
  // of ab have valuation >= u+v+mu.  Rational scalar multiplication has no mu.
  return QCAuditLambdaMinVal(&cat[hodge_hybrid_Q_coordinates(a*b):
    a,b in basis],p);
end function;

function QCAuditLambdaSeriesMin(series,lo,hi,p)
  if lo gt hi then return Infinity(); end if;
  if AbsolutePrecision(series) le hi then
    error Sprintf("HODGE_LAMBDA: exact series is too short (known through %o, need %o)",
      AbsolutePrecision(series)-1,hi);
  end if;
  return QCAuditLambdaMinVal(&cat[hodge_hybrid_Q_coordinates(Coefficient(series,i)):
    i in [lo..hi]],p);
end function;

function QCAuditLambdaSeriesFamilyMin(series,hi,p)
  values:=[];
  for s in series do
    lo:=Valuation(s);
    if lo lt Infinity() and lo le hi then
      Append(~values,QCAuditLambdaSeriesMin(s,Integers()!lo,Integers()!hi,p));
    end if;
    // Even a zero truncated series must be known through the requested range.
    if AbsolutePrecision(s) le hi then
      error "HODGE_LAMBDA: zero/truncated series does not cover required coefficients";
    end if;
  end for;
  return Minimum([Infinity()] cat values);
end function;

function QCAuditLambdaSolveLoss(M,p : max_precision:=512)
  // For the exact full-row-rank rational M and x*M=b, ord(x)>=ord(b)-loss.
  // Scale to an integral matrix.  A full-rank Smith form mod p^n with all
  // pivots below n certifies its exact Smith valuations (stability over Z_p).
  // Therefore the inverse on its row image has norm at most p^(s+hmax).
  rows:=Nrows(M);
  if rows eq 0 then return 0,0,0,0; end if;
  if rows gt Ncols(M) then error "HODGE_LAMBDA: solve matrix cannot have full row rank";end if;
  s:=Integers()!Minimum(0,QCAuditLambdaMinVal(Eltseq(M),p));
  n:=16;
  while n le max_precision do
    R:=pAdicRing(p,n); A:=ChangeRing(M/p^s,R);
    D,U,V:=SmithForm(A);
    assert D eq U*A*V;
    assert Valuation(Determinant(U)) eq 0 and Valuation(Determinant(V)) eq 0;
    pivots:=[Valuation(D[i,i]):i in [1..rows]];
    if &and[pivots[i] lt AbsolutePrecision(D[i,i]):i in [1..rows]] then
      h:=Maximum(pivots);
      return s+h,s,h,n;
    end if;
    n *:= 2;
  end while;
  error Sprintf("HODGE_LAMBDA: full row rank not certified by p^%o",max_precision);
end function;

function QCAuditedHodgeLambda(H,p : printlevel:=0)
  timer:=Cputime();g:=H`g;d:=H`d;n:=H`infpoints;
  if not IsPrime(p) then error "HODGE_LAMBDA: prime required";end if;
  if #H`omegax ne #H`Omegax or #H`omegax ne #H`xfunx or
      #H`omegax ne #H`b0funx then error "HODGE_LAMBDA: malformed ambient";end if;
  if #H`b0_bpt ne d or H`b0_bpt[1] ne 1 then
    error "HODGE_LAMBDA: normalized constant basis element required";
  end if;
  residue_rows:=[];
  for j in [1..n-1] do
    row:=[];
    for k in [1..#H`omegax] do
      row cat:=hodge_hybrid_Q_coordinates(Coefficient(H`omegax[k][2*g+j],-1));
    end for;
    Append(~residue_rows,row);
  end for;
  if n gt 1 and Matrix(Rationals(),residue_rows) ne H`eta_matrix then
    error "HODGE_LAMBDA: residue matrix does not match exact local series";
  end if;
  eta_loss,eta_scale,eta_pivot,eta_modulus:=QCAuditLambdaSolveLoss(H`eta_matrix,p);
  product_bounds:=[];quadratic_bounds:=[];extra_bounds:=[];
  product_orders:=[];extra_orders:=[];omega_orders:=[];
  multiplication_bounds:=[];
  for k in [1..#H`omegax] do
    if #H`omegax[k] lt 2*g+n-1 or #H`Omegax[k] ne 2*g or
        #H`b0funx[k] ne d then error "HODGE_LAMBDA: malformed local series dimensions";end if;
    ws:=[H`omegax[k][j]:j in [1..2*g]];
    os:=[H`Omegax[k][j]:j in [1..2*g]];
    es:=[H`omegax[k][2*g+j]:j in [1..n-1]];
    vw:=Minimum([Valuation(s):s in ws]);vo:=Minimum([Valuation(s):s in os]);
    ve:=Minimum([Infinity()] cat [Valuation(s):s in es]);
    // All principal-part and residue coefficients of omega*Omega use these
    // finite ranges. Products need coefficients through -1, never an unknown
    // tail. Omega*Omega contributes only through -1 as well.
    aw:=QCAuditLambdaSeriesFamilyMin(ws,-1-vo,p);
    ao:=QCAuditLambdaSeriesFamilyMin(os,-1-vw,p);
    aq:=QCAuditLambdaSeriesFamilyMin(os,-1-vo,p);
    ae:=QCAuditLambdaSeriesFamilyMin(es,-2,p);
    mu:=QCAuditLambdaFieldMultiplication(BaseRing(Parent(ws[1])),p);
    Append(~product_bounds,aw+ao+mu);Append(~quadratic_bounds,2*aq+mu);
    Append(~extra_bounds,ae);Append(~product_orders,vw+vo);
    Append(~extra_orders,ve);Append(~omega_orders,vo);Append(~multiplication_bounds,mu);
    // The source Hodge implementation assumes exact residue-free H^1 forms
    // and Omega=Integral(omega), with no integration constants.
    for j in [1..2*g] do
      if Coefficient(ws[j],-1) ne 0 or
          not IsWeaklyZero(os[j]-Integral(ws[j])) then
        error "HODGE_LAMBDA: inconsistent differential primitives";
      end if;
    end for;
    if Valuation(H`b0funx[k][1]) lt 0 then
      error "HODGE_LAMBDA: purported constant basis element has a pole";
    end if;
  end for;
  eta_bound:=n eq 1 select Infinity() else Minimum(product_bounds)-eta_loss;
  gx_bounds:=[];gx_orders:=[];
  for k in [1..#product_bounds] do
    lower:=Minimum(product_orders[k],extra_orders[k]);
    // Integral(t^j) divides by j+1.  For principal parts j<=-2, so the
    // maximum possible loss is floor(log_p(max(1,-lower-1))).
    integration_loss:=flog(p,Maximum(1,-lower-1));
    integral_bound:=Minimum(product_bounds[k],eta_bound+extra_bounds[k])-integration_loss;
    Append(~gx_bounds,Minimum(integral_bound,quadratic_bounds[k]));
    Append(~gx_orders,Minimum(lower+1,2*omega_orders[k]));
  end for;
  pole0:=Integers()!Minimum([0,H`poleorder_Omegax] cat gx_orders);
  // This function checks x=t^-1 at every place and independent leading
  // coordinates of the integral basis. Consequently it proves that every
  // possible gamma has degree <=D, uniformly over all integral Z.
  degree_bound:=V15HodgeAprioriDegree(H,pole0);
  if degree_bound lt 0 then
    error "HODGE_LAMBDA: unramified infinity/leading-coordinate degree certificate unavailable";
  end if;
  pole:=pole0;
  for k in [1..#H`b0funx],i in [1..d] do
    pole:=Minimum(pole,Valuation(H`b0funx[k][i])-degree_bound);
  end for;
  A:=hodge_hybrid_gamma_matrix(H,Integers()!pole,degree_bound);
  if not IsZero(A[g+1]) then error "HODGE_LAMBDA: constant gamma row is not zero";end if;
  indices:=[i:i in [1..Nrows(A)]|i ne g+1];
  B:=Matrix(Rationals(),[Eltseq(A[i]):i in indices]);
  gamma_loss,gamma_scale,gamma_pivot,gamma_modulus:=QCAuditLambdaSolveLoss(B,p);
  // Dropping exactly the constant row, and proving all other rows independent,
  // shows the normalized Hodge solution is unique. On the row image the
  // bound applies regardless of which particular linear solver found it.
  gamma_bound:=Minimum(gx_bounds)-gamma_loss;
  normalization_bound:=Minimum([0] cat [Valuation(H`x_bpt^j*H`b0_bpt[i],p):
    i in [1..d],j in [0..degree_bound]|H`x_bpt^j*H`b0_bpt[i] ne 0]);
  lambda:=Minimum(eta_bound,gamma_bound+normalization_bound);
  if lambda eq Infinity() then lambda:=0;end if;
  lambda:=Integers()!lambda;
  // Extended integers and homogeneous sequences containing Infinity do not
  // round-trip reliably through Magma 2.29.7 WriteObject. The mathematical
  // output lambda is an ordinary integer; diagnostic bounds are canonical
  // text, including explicit Infinity, rather than precision-bearing data.
  evidence:=[*"hybrid-operator-lambda-v1",Integers()!p,Integers()!g,
    Integers()!d,Integers()!n,lambda,
    Sprint(eta_bound),Sprint(gamma_bound),Sprint(normalization_bound),
    Integers()!pole0,Integers()!pole,Integers()!degree_bound,
    Integers()!eta_loss,Integers()!eta_scale,Integers()!eta_pivot,Integers()!eta_modulus,
    Integers()!gamma_loss,Integers()!gamma_scale,Integers()!gamma_pivot,Integers()!gamma_modulus,
    Sprint(multiplication_bounds),Sprint(product_bounds),Sprint(quadratic_bounds),
    Sprint(extra_bounds),Sprint(gx_bounds)*];
  if printlevel gt 0 then
    printf "HODGE_LAMBDA method=hybrid_operator lambda=%o eta_bound=%o gamma_bound=%o normalization=%o degree=%o pole=%o lattice_dimension=%o cpu=%o\n",
      lambda,eta_bound,gamma_bound,normalization_bound,degree_bound,pole,
      (g*(3*g-1)) div 2-1,Cputime()-timer;
  end if;
  return lambda,evidence;
end function;
