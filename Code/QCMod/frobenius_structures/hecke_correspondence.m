
//////////////////////////////////////////////////
// Function for computing Hecke correspondence  //
//////////////////////////////////////////////////

function HeckeAtPrimePrecision(Finv,Aq,A,polys,p,N)
  // The inherited Frobenius producer is correct entrywise modulo p^N.
  // If v=min v_p(Finv_ij) and N+v>0, the Neumann-series identity gives
  // inverse error >=N+2v, hence error >=min(N,N+1+2v) for F^t+p*F^(-t).
  // A determinant valuation alone does not bound badly conditioned entries.
  v:=Minimum([Valuation(c,p):c in Eltseq(Finv)|c ne 0]);
  if N+v le 0 then error "Insufficient Frobenius precision to certify its inverse";end if;
  cap:=N+Min(0,1+2*v);
  // Recognition is another numerical operation. Certify its actual rational
  // residual against Aq; clearing denominators does not create extra digits.
  cap:=Minimum([cap] cat [Valuation(c,p):c in Eltseq(A-Aq)|c ne 0]);
  aval:=Minimum([0] cat [Valuation(c,p):c in Eltseq(A) cat Eltseq(Aq)|c ne 0]);
  // Telescoping A^k-B^k has error >=cap+(k-1)*aval. Constants are exact
  // input coefficients and therefore introduce no evaluation error.
  cap:=Minimum([cap] cat &cat[[cap+(k-1)*aval+Valuation(Coefficient(f,k),p):
    k in [1..Degree(f)]|Coefficient(f,k) ne 0]:f in polys]);
  if cap le 0 then error "No positive certified Hecke correspondence precision";end if;
  return Integers()!cap;
end function;

hecke_corr := function(data,q : N := 0, basis0:=[],basis1:=[],printlevel:=1,polys:=[])

  // For i=1,...,g-1, construct trace 0 correspondences from powers of the Hecke operator Aq. 
  // The correspondences are given by polynomials in Aq. 
  // We compute Hecke operator Aq using Eichler-Shimura. 
  // N is the precision for the q-adic computation. 
  //
  // Both Aq^i and Zi are encoded as matrices representing their action on H^1_dR(X)
  //
  Q:=data`Q; g:=data`g; d:=Degree(Q); p:=data`p; 
  if IsZero(N) then N := data`N; end if;
  if #basis0 eq 0 then basis0 := [data`basis[i] : i in [1..g]]; end if;
  if #basis1 eq 0 then basis1 := [data`basis[i] : i in [g+1..2*g]]; end if;

  C:=ZeroMatrix(RationalField(),2*g,2*g); // standard symplectic matrix
  for i:=1 to g do
    C[i,g+i]:=1; C[g+i,i]:=-1; 
  end for;

  v0:=0; v1:=0;
  if basis0 ne [] then
    v0:=Minimum(&cat[[Valuation(coef,q):coef in &cat[Coefficients(basis0[i][j]):j in [1..d]]]: i in [1..g]]); // valuation basis0
  end if;

  if basis1 ne [] then
    v1:=Minimum(&cat[[Valuation(coef,q):coef in &cat[Coefficients(basis1[i][j]):j in [1..d]]]: i in [1..g]]); // valuation basis1
  end if;

  v:=Minimum([v0,v1,0]);
  if q eq p then assert v eq 0; end if; // basis should be p-linear
  // multiply by constant to remove denominator in basis0 and basis1
  if v lt 0 then
    for i:=1 to g do
      for j:=1 to d do
        basis0[i][j]:=q^(-v)*basis0[i][j];
        basis1[i][j]:=q^(-v)*basis1[i][j];
      end for;
    end for;
  end if;

  if q ne p then 
    if printlevel gt 0 then print  "\nCompute Coleman data wrt q=", q; end if;
    data:=coleman_data(Q,q,N:basis0:=basis0,basis1:=basis1);
  end if;

  F := data`F;
  if q eq p then F := Submatrix(data`F,1,1,2*g,2*g); end if;// Necessary when q=p
  Finv := Transpose(F)^(-1);
  Aq := Transpose(F)+q*Finv;   // Eichler-Shimura -> Hecke operator
  Zp := pAdicRing(p,N);
  prec_loss_bd := Valuation(Determinant(Finv), p);
  prec_loss_bd +:= q eq p select 1 else 0;

  Zs:=[]; 

  D := LCM([LCM([Denominator(Aq[j,k]):k in [1..2*g]]):j in [1..2*g]]);
  prec_loss_bd +:= Valuation(D, p);
  D_rat := lindepQp(pAdicField(q, N-1)!D);
  A := ZeroMatrix(RationalField(),2*g,2*g);
  for j in [1..2*g] do
    for k in [1..2*g] do
      A[j,k] := lindepQp(pAdicField(q, N-1)!(D*Aq[j,k]))/D_rat;    // recognition of integer in Zp via LLL
    end for;
  end for;

  generated_powers:=#polys eq 0;
  if generated_powers then
    As := [A^i : i in [1..g-1]];
    traces := [Trace(Ai) : Ai in As];
    polys := [x^i-traces[i]/(2*g): i in [1..g-1]];
    // Division by 2g can lose p-adic digits; it is never silently free.
    prec_loss_bd -:= Valuation(2*g,p);
  end if;

  polynomial_loss:=Maximum([0] cat [-Valuation(c,p):c in &cat[Coefficients(poly):poly in polys]|c ne 0]);
  if not generated_powers then prec_loss_bd -:= polynomial_loss;end if;
  if q eq p then
    assert N le data`N;
    safe_precision:=HeckeAtPrimePrecision(Finv,Aq,A,polys,p,N);
    if generated_powers then safe_precision-:=Max(0,Valuation(2*g,p));end if;
    if safe_precision le 0 then error "No positive certified Hecke correspondence precision";end if;
    // For q=p the entrywise Neumann/recognition/polynomial bound above
    // replaces the inherited determinant estimate. A determinant is a
    // product of elementary divisors; it is not the worst entry of F^-1.
    // Taking the minimum of the two needlessly loses genus-dependent digits.
    // The q!=p branch and generated-polynomial 2g denominator loss stay intact.
    legacy_precision:=N+Min(prec_loss_bd,0);
    prec_loss_bd:=safe_precision-N;
    if printlevel gt 0 then
      printf "HECKE_ERROR_BUDGET inverse_and_recognition=%o final=%o legacy_determinant=%o\n",
        safe_precision,N+Min(prec_loss_bd,0),legacy_precision;
    end if;
  end if;
  for poly in polys do
    ZQ := Evaluate(poly, A)*C^(-1);

    // Only remove residual trace within the correspondence precision bound.
    if Trace(ZQ*C) ne 0 then
      if Valuation(Trace(ZQ*C),p) lt N+Min(prec_loss_bd,0) then
        error Sprintf("Hecke trace check failed (trace valuation %o, required %o); inspect the exact polynomial trace and Frobenius accuracy/conditioning",
          Valuation(Trace(ZQ*C),p),N+Min(prec_loss_bd,0));
      end if;
      if q ne p then 
        error "q-adic approximation of nice correspondence not exact.";  
      end if;
      residual_trace:=Trace(ZQ*C);
      if Valuation(2*g,p) eq 0 then
        // The scalar projection stays in Q[A], preserving exact Hecke-algebra
        // reuse. Since 2g is a p-unit, it changes no entry below the already
        // certified correspondence precision. The input polynomial stays the
        // freshly checked polynomial; this is only its numerical representative.
        original:=ZQ;
        ZQ-:=(residual_trace/(2*g))*C^(-1);
        assert Trace(ZQ*C) eq 0;
        assert &and[Valuation(c,p) ge N+Min(prec_loss_bd,0):c in Eltseq(ZQ-original)];
        if printlevel gt 0 then print "HECKE_TRACE_PROJECTION method=scalar precision_preserved=true";end if;
      else
        // Retain the sparse correction when division by 2g would lose digits.
        W:=ZeroMatrix(Rationals(),2*g, 2*g);
        W[1,g+1]:=residual_trace;
        W[g+1,1]:=-residual_trace;
        ZQ:=ZQ+W/2;
        assert Trace(ZQ*C) eq 0;
      end if;
    end if;
    Append(~Zs,ZQ);
  end for;

/*  for i,j in [1..2*g] do
    "This should be large: no sign change", Valuation(Aq[i,j] - As[1,i,j], p);
    "or this: sign change", Valuation(Aq[i,j] + As[1,i,j], p);
  end for;*/

  return Zs, A, prec_loss_bd;
end function;


