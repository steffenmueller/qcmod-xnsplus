//////////////////////////////////////////////
// Functions for computing Hodge structures //
//////////////////////////////////////////////

// This file now contains two Hodge implementations:
//   * hodge_data_split: the original splitting-field implementation;
//   * hodge_ambient_data / hodge_data_from_ambient: a cached, placewise
//     implementation which works directly at the original infinite places and
//     uses trace equations over Q instead of passing to one global splitting
//     field.
// The public hodge_data wrapper below uses the cached/placewise path by
// default and falls back to hodge_data_split if requested.

hodge_Qtrace:=function(a)
  // Return the absolute trace to Q.  Magma's Trace is not needed when the
  // coefficient already lies in Q.
  if Type(Parent(a)) eq FldRat then
    return RationalField()!a;
  else
    return RationalField()!Trace(a);
  end if;
end function;

hodge_trace_basis_from_series:=function(f)
  // A Q-basis used for the trace-pairing equations attached to a local
  // expansion.  At a degree e infinite place, coefficients of Expand(-,P)
  // lie in the residue field k(P); equality in k(P) is enforced by testing
  // Trace(alpha*(-)) against alpha in this basis.
  K:=Parent(Coefficient(f,Valuation(f)));
  if Type(K) eq FldRat then
    return [K!1];
  end if;
  if Degree(K) eq 1 then
    return [K!1];
  end if;
  return [K!1] cat [K.1^i : i in [1..Degree(K)-1]];
end function;

hodge_ambient_format:=recformat<
  Q,g,d,r,W0,basis,FF,Qx,bpt,prec,
  infplaces,infpoints,tracebases,
  omegax,Omegax,b0funx,xfunx,b0fun,
  poleorder_Omegax>;

hodge_ambient_data:=function(data,bpt: prec := 5, printlevel := 0)

  // Compute all Hodge data that is independent of the correspondence Z.
  // This is the expensive part of hodge_data.  Unlike hodge_data_split, this
  // routine does not construct a compositum/normal closure splitting all
  // infinite places.  It works directly over the residue field of each
  // original infinite place, and later hodge_data_from_ambient turns equality
  // in those residue fields into rational linear equations via traces.

  Q:=data`Q; g:=data`g; r:=data`r; W0:=data`W0; basis:=data`basis;
  d:=Degree(Q);

  Qx:=RationalFunctionField(RationalField());
  FF:=fun_field(data); // function field of curve over the rationals
  infplaces:=InfinitePlaces(FF);
  infpoints:=&+[Degree(P) : P in infplaces];
  if printlevel gt 0 then
    printf " Hodge ambient: %o infinite places, total degree %o, relative precision %o.\n",
           #infplaces, infpoints, prec;
  end if;

  b0fun:=[]; // functions b^0 (finite integral basis)
  for i:=1 to d do
    b0i:=FF!0;
    for j:=1 to d do
      b0i:=b0i+Evaluate(W0[i,j],Qx.1)*FF.1^(j-1);
    end for;
    b0fun[i]:=b0i;
  end for;

  L:=[];
  for i:=1 to (2*g+infpoints-1) do
    fun:=FF!0;
    for j:=1 to d do
      fun:=fun+Evaluate(basis[i][j],Qx.1)*b0fun[j];
    end for;
    L[i]:=fun;
  end for;

  omegax:=[* *];  // expansions of omega at each original infinite place
  Omegax:=[* *];  // expansions of tiny single integrals
  b0funx:=[* *];  // expansions of b^0
  xfunx:=[* *];   // expansions of x
  tracebases:=[* *];

  for i:=1 to #infplaces do
    P:=infplaces[i];
    if printlevel gt 1 then
      printf "  Hodge ambient place %o/%o: degree %o.\n", i, #infplaces, Degree(P);
    end if;
    KP := ResidueClassField(P);
    "working with residue field of place:", KP;
  "degree", Degree(KP);
  "disc", Discriminant(KP);
    if printlevel gt 2 then
      printf "    expanding x and zinv.\n";
    end if;

    "expansions for place i", i;
    time xfunP:=Expand(FF!Qx.1,P : RelPrec:=prec+3);
    Append(~xfunx,xfunP);
    Append(~tracebases,hodge_trace_basis_from_series(xfunP));
    dxdt:=Derivative(xfunP);
    zinv:=Expand(FF!(LeadingCoefficient(r)/Evaluate(r,Qx.1)),P : RelPrec:=prec+3);

    omegaP:=[];
    if printlevel gt 2 then
      printf "    expanding omega basis.\n";
    end if;
    for j:=1 to 2*g+infpoints-1 do
      omegaP[j]:=Expand(L[j],P : RelPrec:=prec+3)*dxdt*zinv;
    end for;
    Append(~omegax,omegaP);

    OmegaP:=[];
    if printlevel gt 2 then
      printf "    integrating tiny integrals.\n";
    end if;
    for j:=1 to 2*g do
      // Sign convention (corrected Section 4.1): the paper has dOmega_x = -omega
      // and imposes Res(Omega_x^T Z dOmega_x - eta) = 0 and (4.2). Here
      // Omega = +int(omega) = -Omega_x, and the conditions imposed below,
      // Res(omega^T Z Omega + eta) = 0 and "gx - b_Fil^T N^T Omega - gamma_Fil has
      // no principal part" with gx = int(omega^T Z Omega + eta) + Omega^T Z N N^T Omega,
      // become exactly (4.1) and -(4.2) under Omega -> -Omega_x.
      OmegaP[j]:=Integral(omegaP[j]);
    end for;
    Append(~Omegax,OmegaP);

    b0funP:=[];
    if printlevel gt 2 then
      printf "    expanding finite integral basis.\n";
    end if;
    for j:=1 to d do
      b0funP[j]:=Expand(b0fun[j],P : RelPrec:=prec+3);
    end for;
    Append(~b0funx,b0funP);
  end for;

  poleorder:=0;
  for i:=1 to #infplaces do
    for j:=1 to 2*g do
      poleorder:=Minimum(poleorder,Valuation(Omegax[i][j]));
    end for;
  end for;

  H:=rec<hodge_ambient_format|>;
  H`Q:=Q; H`g:=g; H`d:=d; H`r:=r; H`W0:=W0; H`basis:=basis;
  H`FF:=FF; H`Qx:=Qx; H`bpt:=bpt; H`prec:=prec;
  H`infplaces:=infplaces; H`infpoints:=infpoints; H`tracebases:=tracebases;
  H`omegax:=omegax; H`Omegax:=Omegax; H`b0funx:=b0funx; H`xfunx:=xfunx;
  H`b0fun:=b0fun; H`poleorder_Omegax:=poleorder;
  if printlevel gt 0 then
    printf " Hodge ambient: expansion cache complete.\n";
  end if;
  return H;
end function;

hodge_data_from_ambient:=function(H,Z)

  // Given cached ambient Hodge expansions, compute eta, beta_fil, gamma_fil
  // for a single correspondence Z.

  g:=H`g; d:=H`d; FF:=H`FF; Qx:=H`Qx; bpt:=H`bpt;
  infpoints:=H`infpoints; infplaces:=H`infplaces;
  omegax:=H`omegax; Omegax:=H`Omegax; b0funx:=H`b0funx; xfunx:=H`xfunx;
  tracebases:=H`tracebases;

  // compute expansions of Omega*Z*omega at all points at infinity
  omegaZOmega:=[* *];
  for i:=1 to #infplaces do
    omegaZOmegaP:=0;
    for j:=1 to 2*g do
      for k:=1 to 2*g do
        omegaZOmegaP:=omegaZOmegaP+omegax[i][j]*Z[j,k]*Omegax[i][k];
      end for;
    end for;
    Append(~omegaZOmega,omegaZOmegaP);
  end for;

  // Solve for eta.  Equality of residues at a degree e place is converted
  // into e rational equations using the trace pairing.
  if infpoints eq 1 then
    eta:=Vector(RationalField(),[]);
  else
    v:=[];
    cnt:=0;
    for i:=1 to #infplaces do
      rhs_i:=-Coefficient(omegaZOmega[i],-1);
      for a in tracebases[i] do
        cnt+:=1;
        v[cnt]:=hodge_Qtrace(a*rhs_i);
      end for;
    end for;

    rows:=[];
    for j:=1 to infpoints-1 do
      row:=[];
      cnt:=0;
      for i:=1 to #infplaces do
        coeff_ij:=Coefficient(omegax[i][2*g+j],-1);
        for a in tracebases[i] do
          cnt+:=1;
          row[cnt]:=hodge_Qtrace(a*coeff_ij);
        end for;
      end for;
      rows[j]:=row;
    end for;

    suc,sol:=IsConsistent(Matrix(RationalField(),rows),Vector(RationalField(),v));
    if not suc then
      error "hodge_data_from_ambient: inconsistent eta residue equations";
    end if;
    eta:=Vector(RationalField(),[RationalField()!sol[i] : i in [1..infpoints-1]]);
  end if;

  gx:=[* *]; // functions g_x
  for i:=1 to #infplaces do
    dgxi:=omegaZOmega[i];
    for j:=1 to infpoints-1 do
      dgxi:=dgxi+eta[j]*omegax[i][2*g+j];
    end for;
    Append(~gx,Integral(dgxi));
  end for;

  OmegaZs2Omega:=[* *];
  for i:=1 to #infplaces do
    OmegaZs2OmegaP:=0;
    for j:=1 to 2*g do
      for k:=g+1 to 2*g do
        OmegaZs2OmegaP:=OmegaZs2OmegaP+Omegax[i][j]*Z[j,k]*Omegax[i][k];
      end for;
    end for;
    Append(~OmegaZs2Omega,OmegaZs2OmegaP);
  end for;

  for i:=1 to #infplaces do
    gx[i]:=gx[i]+OmegaZs2Omega[i];
  end for;

  poleorder:=H`poleorder_Omegax;
  poleorder_Omegax:=poleorder;
  for i:=1 to #infplaces do
    poleorder:=Minimum(poleorder,Valuation(gx[i]));
  end for;

  done:=false;
  degx:=0;
  while not done do // try larger and larger degree in x

    for i:=1 to #infplaces do
      for j:=1 to d do
        poleorder:=Minimum(poleorder,Valuation(b0funx[i][j])+degx*Valuation(xfunx[i]));
      end for;
    end for;

    v:=[]; // trace coordinates of principal parts of all gx
    cnt:=0;
    for i:=1 to #infplaces do
      for j:=poleorder to -1 do
        coeff_ij:=Coefficient(gx[i],j);
        for a in tracebases[i] do
          cnt+:=1;
          v[cnt]:=hodge_Qtrace(a*coeff_ij);
        end for;
      end for;
    end for;

    rows:=[];

    for i:=1 to g do
      row:=[];
      cnt:=0;
      for j:=1 to #infplaces do
        for k:=poleorder to -1 do
          coeff_jk:=Coefficient(Omegax[j][i+g],k);
          for a in tracebases[j] do
            cnt+:=1;
            row[cnt]:=hodge_Qtrace(a*coeff_jk);
          end for;
        end for;
      end for;
      rows:=Append(rows,row);
    end for;

    for i:=1 to d do
      for j:=0 to degx do
        row:=[];
        cnt:=0;
        for k:=1 to #infplaces do
          for l:=poleorder to -1 do
            coeff_kl:=Coefficient(b0funx[k][i]*xfunx[k]^j,l);
            for a in tracebases[k] do
              cnt+:=1;
              row[cnt]:=hodge_Qtrace(a*coeff_kl);
            end for;
          end for;
        end for;
        rows:=Append(rows,row);
      end for;
    end for;

    suc,sol:=IsConsistent(Matrix(RationalField(),rows),Vector(RationalField(),v));
    if suc then
      done:=true;
    else
      degx:=degx+1;
    end if;
  end while;

  // read off beta from solution
  beta:=[];
  for i:=1 to g do
    beta[i]:=RationalField()!sol[i];
  end for;

  // read off gamma from solution
  Qt:=PolynomialRing(RationalField());
  gamma:=[];
  cnt:=g;
  for i:=1 to d do
    poly:=Qt!0;
    for j:=0 to degx do
      cnt:=cnt+1;
      poly:=poly+(RationalField()!sol[cnt])*Qt.1^j;
    end for;
    gamma:=Append(gamma,poly);
  end for;

  // subtract constant such that gamma(bpt)=0
  gamma_FF:=FF!0;
  for i:=1 to d do
    gamma_FF:=gamma_FF+Evaluate(gamma[i],Qx.1)*H`b0fun[i];
  end for;
  gamma[1]:=gamma[1]-Evaluate(gamma_FF,bpt);

  return Vector(eta),Vector(beta),Vector(gamma),Integers()!poleorder_Omegax;
end function;

hodge_data_split:=function(data,Z,bpt: prec := 5)

  // Compute the 1-form eta, as a vector of coefficients
  // w.r.t. basis[i] for i=2g+1,...,2g+k-1 where k is the 
  // number of points lying over x=infinity.
  // prec is the relative precision to be used for the expansions
  // To do: We don't want to work over the splitting field!


  Q:=data`Q; g:=data`g; r:=data`r; W0:=data`W0; basis:=data`basis;

  d:=Degree(Q);

  // find the points at infinity:

  Qx:=RationalFunctionField(RationalField()); Qxy:=PolynomialRing(Qx);

  FF:=fun_field(data); // function field of curve over the rationals
  infplaces:=InfinitePlaces(FF);
  infplacesKinf := infplaces;

  Kinf:=RationalField();
  repeat 
    for i:=1 to #infplacesKinf do
      "place", infplacesKinf[i];
      if not IsOne(Degree(infplacesKinf[i])) then
      KP := ResidueClassField(infplacesKinf[i]);
"res class field", KP; 
"degree", Degree(KP);
  "disc", Discriminant(KP);
NC := NormalClosure(KP);
"notmal closure", NC;
"degree", Degree(NC);
  "disc", Discriminant(NC);
      Kinf:=Compositum(Kinf,(NormalClosure(ResidueClassField(infplacesKinf[i])))); // field generated by points at infinity
"new Kinf", Kinf;                                                                                   "degree", Degree(Kinf);
  "disc", Discriminant(Kinf);
      end if;
    end for;

    Kinfx:=RationalFunctionField(Kinf); Kinfxy:=PolynomialRing(Kinfx);

    finf:=Kinfxy!0;
    for i:=0 to d do
      for j:=0 to Degree(Coefficient(Q,i)) do
        finf:=finf+Coefficient(Coefficient(Q,i),j)*Kinfxy.1^i*Kinfx.1^j;
      end for;
    end for;  
    FFKinf:=FunctionField(finf); // function field of curve over Kinf


    infplacesKinf:=InfinitePlaces(FFKinf); // places at infinity all of degree 1, will be denoted by P
  until &and[IsOne(Degree(P)) : P in infplacesKinf];
  
  b0funKinf:=[]; // functions b^0 (finite integral basis)
  for i:=1 to d do
    b0i:=FFKinf!0;
    for j:=1 to d do
      b0i:=b0i+Evaluate(W0[i,j],Kinfx.1)*FFKinf.1^(j-1);
    end for;
    b0funKinf[i]:=b0i;
  end for;

  L:=[];
  for i:=1 to (2*g+#infplacesKinf-1) do
    fun:=FFKinf!0;
    for j:=1 to d do
      fun:=fun+Evaluate(basis[i][j],Kinfx.1)*b0funKinf[j];
    end for;
    L[i]:=fun;
  end for;

  // compute the expansions omega_x, Omega_x, b^0_x

  omegax:=[]; // expansions of omega
  Omegax:=[]; // expansions of Omega
  b0funx:=[]; // expansions of b^0
  xfunx:=[];  // expansions of x

  for i:=1 to #infplacesKinf do

    P:=infplacesKinf[i];
    "expansions for place i", i;
    time xfunx[i]:=Expand(FFKinf!Kinfx.1,P : RelPrec:=prec+3); 
    dxdt:=Derivative(xfunx[i]);
    
    zinv:=Expand(LeadingCoefficient(r)/(FFKinf!Evaluate(r,Kinfx.1)),P : RelPrec:=prec+3);
    
    omegaP:=[];
    for j:=1 to 2*g+#infplacesKinf-1 do
      omegaP[j]:=Expand(L[j],P : RelPrec:=prec+3)*dxdt*zinv;
    end for;
    omegax:=Append(omegax,omegaP);
    
    OmegaP:=[];
    for j:=1 to 2*g do
      // Sign convention (corrected Section 4.1): the paper has dOmega_x = -omega
      // and imposes Res(Omega_x^T Z dOmega_x - eta) = 0 and (4.2). Here
      // Omega = +int(omega) = -Omega_x, and the conditions imposed below,
      // Res(omega^T Z Omega + eta) = 0 and "gx - b_Fil^T N^T Omega - gamma_Fil has
      // no principal part" with gx = int(omega^T Z Omega + eta) + Omega^T Z N N^T Omega,
      // become exactly (4.1) and -(4.2) under Omega -> -Omega_x.
      OmegaP[j]:=Integral(omegaP[j]); 
    end for;
    Omegax:=Append(Omegax,OmegaP);

    b0funP:=[];
    for j:=1 to d do
      b0funP[j]:=Expand(b0funKinf[j],P : RelPrec:=prec+3);
    end for;
    b0funx:=Append(b0funx,b0funP);

  end for;

  // compute expansions of Omega*Z*omega at all points at infinity

  omegaZOmega:=[];
  for i:=1 to #infplacesKinf do
    omegaZOmegaP:=0;
    for j:=1 to 2*g do
      for k:=1 to 2*g do
        omegaZOmegaP:=omegaZOmegaP+omegax[i][j]*Z[j,k]*Omegax[i][k];
      end for;
    end for;
    omegaZOmega:=Append(omegaZOmega,omegaZOmegaP);
  end for;

  // set up the linear system eta*A=v satisfied by eta
  
  v:=[];
  A:=ZeroMatrix(Kinf,#infplacesKinf-1,#infplacesKinf);
  for i:=1 to #infplacesKinf do
    v[i]:=-Coefficient(omegaZOmega[i],-1); // residue of eta at i-th point of infinity 
    for j:=1 to #infplacesKinf-1 do
      A[j,i]:=Coefficient(omegax[i][2*g+j],-1); // residue of omega_{2g+j} at i-th point at infinity
    end for;
  end for;
  //

  eta:=Solution(A,Vector(v)); // solve for eta
  eta:=ChangeRing(eta,RationalField());

  gx:=[]; // functions g_x
  for i:=1 to #infplacesKinf do
    dgxi:=omegaZOmega[i]; 
    for j:=1 to (#infplacesKinf-1) do
      dgxi:=dgxi+eta[j]*omegax[i][2*g+j]; 
    end for;
    gx[i]:=Integral(dgxi);
  end for;

  OmegaZs2Omega:=[];
  for i:=1 to #infplacesKinf do
    OmegaZs2OmegaP:=0;
    for j:=1 to 2*g do
      for k:=g+1 to 2*g do
        OmegaZs2OmegaP:=OmegaZs2OmegaP+Omegax[i][j]*Z[j,k]*Omegax[i][k]; 
      end for;
    end for;
    OmegaZs2Omega[i]:=OmegaZs2OmegaP;
  end for;

  for i:=1 to #infplacesKinf do
    gx[i]:=gx[i]+OmegaZs2Omega[i];
  end for;

  poleorder:=0;
  for i:=1 to #infplacesKinf do
    for j:=1 to 2*g do
      poleorder:=Minimum(poleorder,Valuation(Omegax[i][j]));
    end for;
  end for;
  poleorder_Omegax := poleorder;

  for i:=1 to #infplacesKinf do
    val:=Valuation(gx[i]);
    poleorder:=Minimum(poleorder,val);
  end for;

  done:=false;
  degx:=0;
  while not done do // try larger and larger degree in x
    
    for i:=1 to #infplacesKinf do
      for j:=1 to d do
        poleorder:=Minimum(poleorder,Valuation(b0funx[i][j])+degx*Valuation(xfunx[i]));
      end for;
    end for;

    v:=[]; // coefficients of principal parts of all gx 
    cnt:=0;
    for i:=1 to #infplacesKinf do
      for j:=poleorder to -1 do
        cnt:=cnt+1;
        v[cnt]:=Coefficient(gx[i],j);
      end for;
    end for;

    rows:=[];

    for i:=1 to g do
      row:=[];
      cnt:=0;
      for j:=1 to #infplacesKinf do
        for k:=poleorder to -1 do
          cnt:=cnt+1;
          row[cnt]:=Coefficient(Omegax[j][i+g],k); // coefficients of principal part of Omegax_{i+g} at jth point at infinity
        end for; 
      end for;
      rows:=Append(rows,row);
    end for;

    for i:=1 to d do
      for j:=0 to degx do
        row:=[];
        cnt:=0;
        for k:=1 to #infplacesKinf do
          for l:=poleorder to -1 do
            cnt:=cnt+1;
            row[cnt]:=Coefficient(b0funx[k][i]*xfunx[k]^j,l); // coefficients of principal part of x^j*b^0_i at kth point at infinity
          end for;
        end for;
        rows:=Append(rows,row);  
      end for;
    end for;   
      
    suc,sol:=IsConsistent(Matrix(rows),Vector(v));
    if suc then
      done:=true;
    else // if no success, increase the degree in x
      degx:=degx+1;
    end if;
  
  end while;

  // read off beta from solution

  beta:=[];
  for i:=1 to g do
    beta[i]:=RationalField()!sol[i];
  end for;

  // read off gamma from solution

  Qt:=PolynomialRing(RationalField());
  gamma:=[];
  cnt:=g;
  for i:=1 to d do
    poly:=Qt!0;
    for j:=0 to degx do
      cnt:=cnt+1;
      poly:=poly+(RationalField()!sol[cnt])*Qt.1^j;
    end for;
    gamma:=Append(gamma,poly);
  end for;

  b0fun:=[]; // functions b^0 (finite integral basis)
  for i:=1 to d do
    b0i:=FF!0;
    for j:=1 to d do
      b0i:=b0i+Evaluate(W0[i,j],Qx.1)*FF.1^(j-1);
    end for;
    b0fun[i]:=b0i;
  end for;

  // substract constant such that gamma(bpt)=0

  gamma_FF:=FF!0;
  for i:=1 to d do
    gamma_FF:=gamma_FF+Evaluate(gamma[i],Qx.1)*b0fun[i];
  end for;
  gamma[1]:=gamma[1]-Evaluate(gamma_FF,bpt); 
  //"gamma_FF", gamma_FF;
  //"gamma", gamma;
  //Divisor(gamma_FF);
  //b0fun;


  return Vector(eta),Vector(beta),Vector(gamma),Integers()!poleorder_Omegax;

end function;


hodge_data:=function(data,Z,bpt: prec := 5, ambient := 0, split := false, fallback_split := true)

  // Backwards-compatible public wrapper.  New code should pass a cached
  // ambient record when computing several correspondences with the same data.
  if split then
    return hodge_data_split(data,Z,bpt: prec := prec);
  end if;

  try
    if ambient cmpeq 0 then
      H:=hodge_ambient_data(data,bpt: prec := prec);
    else
      H:=ambient;
    end if;
    return hodge_data_from_ambient(H,Z);
  catch e
    e;
    if fallback_split then
      return hodge_data_split(data,Z,bpt: prec := prec);
    else
      error "hodge_data: cached placewise Hodge computation failed";
    end if;
  end try;
end function;
