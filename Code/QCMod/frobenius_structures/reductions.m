load "finite_arithmetic.m";

reduce_mod_pN_Q:=function(f,p,N);

  // Reduce a rational number f mod p^N.

  if f ne 0 then
    ord:=Valuation(f,p);
    if ord ge N then
      f:=0;
    else
      m:=p^(N-ord);
      Zmodm:=IntegerRing(m);
      unit:=f/(p^ord);
      f:=IntegerRing()!((Zmodm!Numerator(unit))/(Zmodm!Denominator(unit)));
      if 2*f ge m then
        f:=f-m;
      end if;
      f:=p^ord*(RationalField()!f);
    end if;
  end if;
  return f;
end function;


reduce_mod_pN_Qx:=function(f,p,N);

  // Reduce a polynomial f over the rationals mod p^N.
  
  if f eq 0 then
    return f;
  else
    Qx:=Parent(f);
    denom:=LCM([Denominator(coef): coef in Coefficients(f)]);
    f:=f*denom;

    ord,unit:=Valuation(denom,p); 
    m:=p^(N+ord);
    ppow:=p^(ord);

    Zmodm:=IntegerRing(m);
    unitinv:=(Zmodm!unit)^-1;
    Zmodmx:=PolynomialRing(Zmodm);

    f:=Qx!PolynomialRing(IntegerRing())!(unitinv*(Zmodmx!f));
    return f/ppow;
  end if;
end function;

load "frobenius_structures/rational_connection.m";



reduce_mod_pN_Q_mat:=function(A,p,N)

  // Reduce a matrix over the rationals mod p^N

  if A eq 0 then
    return A;
  else
    denom:=LCM([Denominator(elt): elt in Eltseq(A)]);
    A:=A*denom; 
    
    ord,unit:=Valuation(denom,p); 
    m:=p^(N+ord);
    ppow:=p^(ord);

    Zmodm:=IntegerRing(m);
    unitinv:=(Zmodm!unit)^-1;

    A:=ChangeRing(A,IntegerRing());
    A:=ChangeRing(A,Zmodm);
    A:=unitinv*A;;
    A:=ChangeRing(A,IntegerRing());
    A:=ChangeRing(A,RationalField());
    
    return A/ppow;
  end if;
end function;


reduce_mod_pN_Qi:=function(f,p,N);

  // Reduce an element of Qi mod p^N

  if f eq 0 then
    return f;
  else
    Qi:=Parent(f);
    denom:=Denominator(f);
    f:=f*denom;
    
    ord,unit:=Valuation(denom,p); 
    m:=p^(N+ord);
    ppow:=p^(ord);

    Zmodm:=IntegerRing(m);
    unitinv:=(Zmodm!unit)^-1;

    C:=Eltseq(f);
    C:=ChangeUniverse(C,Zmodm);
    C:=[unitinv*elt : elt in C];
    C:=ChangeUniverse(C,IntegerRing());
    C:=ChangeUniverse(C,RationalField());

    return (Qi!C)/ppow;   
  end if;
end function;


reduce_mod_pN_Qi_mat:=function(A,p,N)

  // Reduce a matrix over a numberfield Qi mod p^N

  if A eq 0 then
    return A;
  else
    Qi:=Parent(A[1,1]);
    denom:=LCM([Denominator(elt): elt in Eltseq(A)]);
    A:=A*denom;
    
    ord,unit:=Valuation(denom,p); 
    m:=p^(N+ord);
    ppow:=p^(ord);

    Zmodm:=IntegerRing(m);
    unitinv:=(Zmodm!unit)^-1;  

    C:=Eltseq(A);
    C:=&cat[Eltseq(elt):elt in C];
    C:=ChangeUniverse(C,Zmodm);
    C:=[unitinv*elt : elt in C];
    C:=ChangeUniverse(C,IntegerRing());
    C:=ChangeUniverse(C,RationalField());
    C:=Partition(C,Degree(Qi));
    C:=[Qi!elt:elt in C];
    C:=Partition(C,NumberOfColumns(A));
    A:=Matrix(C);

    return A/ppow;
  end if;
end function;


reduce_mod_pN_Qttinv:=function(f,p,N); 

  // Reduce an element of Q[t,t^{-1}] mod p^N.

  Qttinv:=Parent(f);

  if f eq 0 then
    return f;
  else
    denom:=LCM([Denominator(coef): coef in Coefficients(f)]);
    f:=f*denom;

    ord,unit:=Valuation(denom,p); 
    m:=p^(N+ord);
    ppow:=p^(ord);

    Zmodm:=IntegerRing(m);
    unitinv:=(Zmodm!unit)^-1;
  
    val:=Valuation(f);
    C:=Coefficients(f);
    C:=ChangeUniverse(C,IntegerRing());
    C:=ChangeUniverse(C,Zmodm);
    C:=Coefficients(unitinv*Polynomial(C));
    C:=ChangeUniverse(C,IntegerRing());
    C:=ChangeUniverse(C,RationalField());
   
  end if;
  return (Qttinv.1)^val*(Qttinv!C)/ppow;
end function;


inv_Qi:=function(f,p,N);

  // Invert an element of Qi mod p^N

  Qi:=Parent(f);
  ri:=DefiningPolynomial(Qi);

  C:=Eltseq(f);  
  valset:=[];
  for i:=1 to #C do
    if C[i] ne 0 then
      valset:=Append(valset,Valuation(C[i],p));
    end if;
  end for; 
  val:=Minimum(valset);
  
  N:=N+val;
  f:=f/p^(val);
  
  Fp:=FiniteField(p);
  Fpx:=PolynomialRing(Fp);
  
  rimodp:=Fpx!0;
  C:=Coefficients(ri);
  for i:=1 to #C do
    rimodp:=rimodp+(Fp!C[i])*(Fpx.1)^(i-1);
  end for;
  
  Fpxmodri:=quo<Fpx|rimodp>;
  fmodp:=Fpxmodri!0;
  C:=Eltseq(f);
  for i:=1 to #C do 
    fmodp:=fmodp+(Fp!C[i])*(Fpxmodri.1)^(i-1);
  end for;

  invmodp:=1/fmodp;

  inv:=Qi!0;
  C:=Coefficients(invmodp);
  for i:=1 to #C do
    inv:=inv+(IntegerRing()!C[i])*(Qi.1)^(i-1);
  end for;
  
  prec:=[];
  while N gt 1 do
    prec:=Append(prec,N);
    N:=Ceiling(N/2);
  end while;
  prec:=Reverse(prec);
  
  for i:=1 to #prec do
    inv:=reduce_mod_pN_Qi(inv*(2-inv*f),p,prec[i]);
  end for; 
  
  return inv/(p^(val));

end function;


push_to_Qi_mat:=function(A,Qi)

  // Push a matrix to Qi 

  row:=NumberOfRows(A);
  col:=NumberOfColumns(A);
  B:=ZeroMatrix(Qi,row,col);

  for i:=1 to row do
    for j:=1 to col do
      B[i,j]:=Qi!Eltseq(A[i,j]);
    end for;
  end for;

  return B;

end function;


red_lists:=function(Q,p,N,r,W0,Winf,G0,Ginf,e0,einf,J0,Jinf,T0,Tinf,T0inv,Tinfinv : transition_matrix:=0,structured_inverses:=true) 

  // Precompute the finite and infinite reduction matrices, that will be used in
  // the cohomological reductions (coho_red_fin and coho_red_inf)

  d:=Degree(Q);
  W:=transition_matrix cmpeq 0 select Winf*W0^(-1) else transition_matrix;

  rQ:=Qx!r;
  fac:=Factorisation(rQ);
  lc_rQ:=LeadingCoefficient(rQ);
  rQ:=Numerator(rQ/lc_rQ);
  
  // Finite reduction matrices

  N0:=flog(p,p*e0*(N-1));
  Nw:=N+N0; // working precision, check
  
  riseq:=[];
  redlistfinfac:=[**];
  for i:=1 to #fac do

    redlistfinQi:=[];
    
    ri:=Qx!(fac[i][1]);
    ri:=reduce_mod_pN_Qx(ri,p,Nw); 
    riseq:=Append(riseq,ri);
    if Degree(ri) gt 1 then
      Qi:=ext<RationalField()|ri>; // redefining Qi, same mod p^Nw  
      s:=Qi.1;
    else
      Qi:=RationalField();
      s:=-Evaluate(ri,0); 
    end if;
    
    D:=push_to_Qi_mat(J0[i],Qi);
    D0:=D;
    P:=reduce_mod_pN_Qi_mat(push_to_Qi_mat(T0[i],Qi),p,Nw);
    Pinv:=reduce_mod_pN_Qi_mat(push_to_Qi_mat(T0inv[i],Qi),p,Nw);

    inverse_timer:=Cputime();
    inverse_context:=efr6_shifted_inverse_context(D0,P,Pinv);
    if structured_inverses and inverse_context[1] then
      scalar_ok,lambda:=IsCoercible(Rationals(),inverse_context[4]);
      if scalar_ok then
        // Only scalar divisions follow. Extra digits cover the largest
        // possible scalar denominator valuation over the entire table.
        guard:=Maximum([0] cat [Valuation(l,p):l in [1..p*(N-1)]] cat
          (lambda eq 0 select [] else [Maximum(0,-Valuation(1/l+1/(lambda-l),p)):l in [1..p*(N-1)]]));
        inverse_context:=<true,
          reduce_mod_pN_Qi_mat(inverse_context[2],p,Nw+guard),
          reduce_mod_pN_Qi_mat(inverse_context[3],p,Nw+guard),lambda>;
      end if;
    end if;
    printf "EFR6_FINITE_FACTOR_CONTEXT degree=%o cpu=%o structured=%o\n",Degree(ri),Cputime(inverse_timer),inverse_context[1];
    factor_timer:=Cputime();
    denom:=reduce_mod_pN_Qi(Evaluate(Derivative(rQ),s),p,Nw);
    denominv:=inv_Qi(denom,p,Nw);
    bounded_local:=Degree(ri) gt 1 and Valuation(LeadingCoefficient(ri),p) eq 0 and
      &and[Valuation(c,p) ge 0:c in Coefficients(ri)|c ne 0];
    if bounded_local then
      DZ,DD:=efr6_integer_polynomial_matrix(Matrix(Qx,1,1,[Qx!Eltseq(denominv)]));
    end if;

    for l:=1 to p*(N-1) do
      D:=D-IdentityMatrix(Qi,d);  
      mat:=structured_inverses select efr6_shifted_inverse(inverse_context,l) else Pinv*D^(-1)*P;
      mat:=reduce_mod_pN_Qi_mat(mat,p,Nw);
      if bounded_local then
        values:=Matrix(Qx,d*d,1,[Qx!Eltseq(a):a in Eltseq(mat)]);
        reduced:=efr6_bounded_matrix_product_remainder(values,DZ,DD,ri,p,Nw);
        mat:=Matrix(Qi,d,d,[IsZero(a) select Qi!0 else Qi!Coefficients(a):a in Eltseq(reduced)]);
      else
        mat:=denominv*mat;
        mat:=reduce_mod_pN_Qi_mat(mat,p,Nw);
      end if;
      Append(~redlistfinQi,mat);
      if l mod 100 eq 0 then printf "EFR6_FINITE_FACTOR_PROGRESS degree=%o count=%o cpu=%o\n",Degree(ri),l,Cputime(factor_timer);end if;
    end for;
    redlistfinfac:=Append(redlistfinfac,redlistfinQi);
    printf "EFR6_FINITE_FACTOR_TABLE degree=%o cpu=%o count=%o\n",Degree(ri),Cputime(factor_timer),#redlistfinQi;
  end for;

  rQ0:=reduce_mod_pN_Qx(rQ,p,Nw);

  L:=[];
  for i:=1 to #J0 do
    fiseq:=[];
    for k:=1 to #J0 do
      if k eq i then
        fiseq[k]:=Qx!1;
      else
        fiseq[k]:=Qx!0;
      end if;   
    end for;
    L:=Append(L,reduce_mod_pN_Qx(ChineseRemainderTheorem(fiseq,riseq),p,Nw));
  end for;

  redlistfin:=[];
  bounded_crt:=Valuation(LeadingCoefficient(rQ0),p) eq 0 and
    &and[Valuation(c,p) ge 0:c in Coefficients(rQ0)|c ne 0];
  if bounded_crt then
    LZ,LD:=efr6_integer_polynomial_matrix(Matrix(Qx,#L,1,L));
  end if;
  crt_timer:=Cputime();
  for l:=1 to p*(N-1) do
    if bounded_crt then
      entries:=[Qx|];
      for i in [1..d] do
        for j in [1..d] do
          for k in [1..#J0] do Append(~entries,Qx!Eltseq(redlistfinfac[k][l][i,j]));end for;
        end for;
      end for;
      values:=Matrix(Qx,d*d,#J0,entries);
      product:=efr6_bounded_matrix_product_remainder(values,LZ,LD,rQ0,p,Nw);
      mat:=Matrix(Qx,d,d,Eltseq(product));
    else
      mat:=ZeroMatrix(Qx,d,d);
      for i:=1 to d do
        for j:=1 to d do
          entry:=Qx!0;
          for k:=1 to #J0 do
            entry+:=((Qx!Eltseq(redlistfinfac[k][l][i,j]))*L[k] mod rQ0);
          end for;
          mat[i,j]:=reduce_mod_pN_Qx(entry,p,Nw);
        end for;
      end for;
    end if;
    Append(~redlistfin,mat);
    if l mod 100 eq 0 then printf "EFR6_FINITE_TABLE_CRT count=%o total=%o cpu=%o bounded=%o\n",l,p*(N-1),Cputime(crt_timer),bounded_crt;end if;
  end for;

  // Infinite reduction matrices

  Ninf:=flog(p,-(ord_inf_mat(W^(-1))+1)*einf);
  Nw:=N+(N0+Ninf); // working precision check

  D:=reduce_mod_pN_Q_mat(Jinf,p,Nw);
  P:=reduce_mod_pN_Q_mat(Tinf,p,Nw);
  Pinv:=reduce_mod_pN_Q_mat(Tinfinv,p,Nw);
  redlistinf:=[];
  //"ord_0_mat(W)", ord_0_mat(W); "ord_inf_mat(W)",ord_inf_mat(W); "ord_inf_mat(W^(-1))",ord_inf_mat(W^(-1)); "(-p*(ord_0_mat(W)+ord_inf_mat(W)+1)-ord_inf_mat(W^(-1)))", (-p*(ord_0_mat(W)+ord_inf_mat(W)+1)-ord_inf_mat(W^(-1)));
  for m:=1 to  (-p*(ord_0_mat(W)+ord_inf_mat(W)+1)-ord_inf_mat(W^(-1)))+100 do // 20/04/20 added 100 for fun
    D:=D-IdentityMatrix(RationalField(),d);
    mat:=Pinv*D^(-1)*P;
    mat:=reduce_mod_pN_Q_mat(mat,p,Nw);
    redlistinf:=Append(redlistinf,mat);
  end for;

  return redlistfin,redlistinf;

end function;


convert_to_Qxzzinvd:=function(w,Q); 

  // Converts an element of S^d to one of (Q[x][z,z^{-1}])^d 

  d:=Degree(Q);
  Z:=IntegerRing();
  Qxz<z>:=LaurentSeriesRing(Qx);
  C:=[];
  for i:=1 to d do
    D,val:=Coefficients(w[i]);
    E:=[];
    for j:=1 to #D do
      E[j]:=Qx!ConnectionPolynomialLift(D[j]);  
    end for;
    C[i]:=z^(-1)*(Qxz.1)^(val+1)*(Qxz!E); 
  end for;
  
  return C;
end function;


val_Qxz_d:=function(v)

  // Compute the valuation of an element of (Q[x][z,z^{-1}])^d.  

  val:=Valuation(v[1]);
  for i:=2 to #Eltseq(v) do
    if Valuation(v[i]) lt val then
      val:=Valuation(v[i]);
    end if;
  end for;
  return val;
end function;


coho_red_fin:=function(w,Q,p,N,r,G0,red_list_fin); 

  // Reduce the 1-form w dx/z w.r.t. the basis [b^0_0,..,b^0_{d-1}] in cohomology 
  // until it has logaritmic poles at all points lying over the zeros of r.

  Qxz<z>:=LaurentSeriesRing(Qx);
  
  d:=Degree(Q);
  V:=RSpace(Qx,d);
  Qxzd:=RSpace(Qxz,d);

  M:=r*G0;

  r:=Qx!r;
  lc_r:=LeadingCoefficient(r);
  r:=Numerator(r/lc_r);
  
  f0:=Qxzd!0;

  r:=reduce_mod_pN_Qx(r,p,N); 
  for i:=1 to NumberOfRows(M) do 
    for j:=1 to NumberOfColumns(M) do 
      M[i,j]:=Parent(M[i,j])!reduce_mod_pN_Qx(Numerator(M[i,j]),p,N); 
    end for; 
  end for; 

  zero:=true;
  for i:=1 to d do
    if w[i] ne 0 then
      zero:=false;
    end if;
  end for;

  if zero then
    return w,f0;
  end if;

  l0:=-val_Qxz_d(w);
  if l0 le 0 then
    return w,f0;
  end if;

  wcoefs:=[];
  for i:=1 to d do
    vec:=[Qx|];
    for j:=-l0 to 0 do
      vec[j+l0+1]:=Coefficient(w[i],j);  
    end for;
    wcoefs:=Append(wcoefs,vec);
  end for;

  l:=l0;
  while l gt 0 do
    wvec:=V!0;
    for i:=1 to d do
      wvec[i]:=wcoefs[i][-l+l0+1];
    end for;
    red_mat:=red_list_fin[l];
    vvec:=wvec*red_mat;
    for i:=1 to d do
      vvec[i]:=vvec[i] mod r;
    end for;
    for i:=1 to d do
      f0[i]:=f0[i]+(Qxz!reduce_mod_pN_Qx(vvec[i],p,N))*z^(-l);
    end for;
    mat:=ZeroMatrix(Qx,d,d);
    for i:=1 to d do
      for j:=1 to d do
        mat[i,j]:=(Qx!Numerator(M[i,j]));
      end for;
    end for;
    mat:=mat/lc_r;
    for i:=1 to d do
      mat[i,i]:=mat[i,i]-l*(Qx!Coefficients(Derivative(r)));
    end for;
    uvec:=wvec-vvec*mat; 
    for i:=1 to d do
      uvec[i]:=reduce_mod_pN_Qx((uvec[i] div r)-Derivative(vvec[i]),p,N);
    end for; 
    for i:=1 to d do
      wcoefs[i][-l+l0+1]:=wcoefs[i][-l+l0+1]-wvec[i];
      wcoefs[i][-l+l0+2]:=wcoefs[i][-l+l0+2]+uvec[i]; 
    end for;
    l:=l-1;
  end while;
  
  for i:=1 to d do 
    C:=[];   
    C[1]:=wcoefs[i][l0+1];   
    if w[i] ne 0 then
      for j:=1 to Degree(w[i]) do
        C[j+1]:=Coefficient(w[i],j);  
      end for;
    end if; 
    w[i]:=(Qxz!C);
  end for;

  return w,f0;
end function;


eval_pN:=function(f,g,p,N);  

  // Evaluate f at g mod p^N.

  if f eq 0 then
    return CoefficientRing(Parent(f))!0;
  end if;

  k:=Ceiling((Degree(f)+1)/4);
  h:=[];
  for i:=0 to k-1 do
    h[i+1]:=CoefficientRing(Parent(f))!Coefficient(f,4*i+3);
    for j:=1 to 3 do
      h[i+1]:=h[i+1]*g+Coefficient(f,4*i+3-j);
    end for;
  end for;
  h[k+1]:=0;

  gpow:=reduce_mod_pN_Qx(g^4,p,N);

  while k gt 1 do
    h_old:=h;
    h:=[];
    k:=Ceiling(k/2);
    for i:=0 to k-1 do
      h[i+1]:=reduce_mod_pN_Qx(h_old[2*i+1]+h_old[2*i+2]*gpow,p,N);  
    end for;
    h[k+1]:=0;
    if k gt 1 then
      gpow:=reduce_mod_pN_Qx(gpow^2,p,N);  
    end if;
  end while;
 
  return h[1];
end function;


change_basis_b0binf:=function(w,p,N,r,W0,Winf);

  // Change basis from [b^0_0,..b^0_(d-1)] to [b^{inf}_0,..,b^{inf}_{d-1}].

  d:=NumberOfRows(Winf);
  
  r:=Qx!r;
  lc_r:=LeadingCoefficient(r);
  r:=Numerator(r/lc_r); 

  Qttinv<t>:=LaurentSeriesRing(RationalField());
  Qttinvd:=RSpace(Qttinv,d);
  
  W:=Winf*W0^(-1);
  Winv:=W^(-1);
  wnew:=Qttinvd!0;
  for i:=1 to d do
    temp:=eval_pN(w[i],r,p,N);
    if temp eq 0 then
      wnew[i]:=Qttinv!0;
    else
      wnew[i]:=t^(-Degree(temp))*(Qttinv!Reverse(Coefficients(temp)));
    end if;
  end for;
  w:=wnew*Evaluate(Winv,t^(-1));

  return w;
end function;


coho_red_inf:=function(w,Q,p,N,r,W0,Winf,Ginf,red_list_inf);

  // Reduce the 1-form w dx/z w.r.t. the basis [b^{inf}_0,..,b^{inf}_{d-1}] in cohomology,
  // lowering the pole order at the points lying over the point at infinity.

  d:=Degree(Q);
  degr:=Degree(r);

  Qttinv<t>:=LaurentSeriesRing(RationalField());
  Qttinvd:=RSpace(Qttinv,d);
  Qd:=RSpace(RationalField(),d);
  Qxxinv<x>:=LaurentSeriesRing(RationalField());
  Qxxinvd:=RSpace(Qxxinv,d);
  
  finf:=Qxxinvd!0;

  zero:=true;
  for i:=1 to d do
    if w[i] ne 0 then
      zero:=false;
    end if;
  end for;

  if zero then
    return w,finf;
  end if;

  Minf:=r*Ginf;
  
  W:=Winf*W0^(-1);  
  ord0W:=ord_0_mat(W);

  r:=Qx!r;
  lc_r:=LeadingCoefficient(r);
  r:=Numerator(r/lc_r);
  Minf:=Minf/lc_r;

  Minftinv:=Evaluate(Minf,t^(-1));
  rtinv:=Evaluate(r,1/t);

  rtinv:=reduce_mod_pN_Qttinv(rtinv,p,N); 
  for i:=1 to NumberOfRows(Minftinv) do 
    for j:=1 to NumberOfColumns(Minftinv) do 
      Minftinv[i,j]:=reduce_mod_pN_Qttinv(Minftinv[i,j],p,N); 
    end for; 
  end for; 

  vallist:=[];
  deglist:=[0];
  for i:=1 to d do
    if w[i] ne 0 then
      vallist:=Append(vallist,Valuation(w[i]));
      deglist:=Append(deglist,Degree(w[i]));
    end if;
  end for;

  valw:=Minimum(vallist);
  degw:=Maximum(deglist);
   
  wcoefs:=[];
  for i:=1 to d do
    vec:=[RationalField()|];
    for j:=valw to degw do
      vec[j-valw+1]:=Coefficient(w[i],j);  
    end for;
    wcoefs:=Append(wcoefs,vec);
  end for;

  m0:=-valw-degr+1;
//  "valw", valw; "degr", degr; "m0", m0; "ord0W", ord0W; "m0+ord0W+1",   m0+ord0W+1; "#red_list_inf ", #red_list_inf ;
  
  m:=m0;

  while m gt -(ord0W+1) do
    wvec:=Qd!0;
    for i:=1 to d do
      wvec[i]:=-wcoefs[i][-m+m0+1];
    end for;
    red_mat:=red_list_inf[m];
    vvec:=wvec*red_mat;
    for i:=1 to d do
      finf[i]:=finf[i]+reduce_mod_pN_Q(vvec[i],p,N)*x^(m);
    end for;
    dif:=((Qttinvd!vvec)*t^(-m)*Minftinv)+rtinv*m*t^(1-m)*(Qttinvd!vvec);
    for i:=1 to d do
      difmodpN:=reduce_mod_pN_Qttinv(dif[i],p,N);
      C,val:=Coefficients(difmodpN);
      for j:=1 to #C do                           
        wcoefs[i][j+val-1+m0+degr]:=wcoefs[i][j+val-1+m0+degr]-C[j];  
      end for;
      wcoefs[i][-m+m0+1]:=0;
    end for;
    m:=m-1;
  end while;

  for i:=1 to d do
    w[i]:=reduce_mod_pN_Qttinv(t^(-m0-degr+1)*(Qttinv!wcoefs[i]),p,N);
  end for;  

  return w,finf,m0;
end function;


change_basis_binfb0:=function(w,W0,Winf);

  // Change basis from [b^{inf}_0,..,b^{inf}_{d-1}] to [b^0_0,..b^0_(d-1)].

  t:=Parent(w[1]).1;
  
  W:=Winf*W0^(-1);
  w:=w*Evaluate(W,t^(-1));
  w:=Evaluate(w,t^(-1));
  for i:=1 to NumberOfColumns(w) do
    temp:=w[1,i];
    if temp ne 0 then
      for j:=Valuation(temp) to -1 do
        temp:=temp-Coefficient(temp,j)*t^j;
      end for;
    end if;
    w[1,i]:=temp;
  end for;
  w:=Evaluate(w,Qx.1);
  return w;
end function;


///////////////////////////////////////////////////////////////
// Prepared repeated cohomological reduction                  //
///////////////////////////////////////////////////////////////

// A Coleman/Frobenius run applies the same reduction operator to many
// differentials.  The legacy functions above rebuild the normalized
// connection matrices, the changes of basis at infinity, and the full
// quotient-map product on every call.  Keep a separate context record so old
// serialized Coleman records remain readable.
reduction_context_format:=recformat<
  Q,p,N,Nmax,d,degr,r_monic,r_reduced,lc_r,
  fin_mat_base,fin_derivative,
  fin_quotient_operator,fin_operator_input_width,fin_operator_output_width,
  fin_derivative_quotient_operator,
  fin_integer_operator,fin_integer_derivative_operator,W0_cache,Winf_cache,W_cache,G0_cache,Ginf_cache,
  Qttinv,Qttinvd,Qd,Winv_tinv,W_tinv,Minftinv,rtinv,ord0W,ordinfW,
  red_list_fin,red_list_inf,basis,integrals,
  quo_selected,basis_count,integral_count,ambient_dimension,
  preparation_seconds,fin_integer_tables,structured_quotient_context,v11_modular_tables>;


prepare_reduction_context_reference:=function(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
    red_list_fin,red_list_inf,basis,integrals,quo_map :
    prepare_finite_quotient_operator:=false,transition_matrix:=0)
  tprepare:=Cputime();
  d:=Degree(Q);
  Qxloc:=Parent(r);
  rQ:=Qxloc!r;
  lc_r:=LeadingCoefficient(rQ);
  r_monic:=Numerator(rQ/lc_r);
  r_reduced:=reduce_mod_pN_Qx(r_monic,p,Nmax);
  degr:=Degree(r_monic);

  // Finite reduction uses the same matrix at every pole order, apart from
  // the scalar multiple of r'.  Prepare that invariant matrix once.
  M:=r*G0;
  fin_mat_base:=ZeroMatrix(Qxloc,d,d);
  for i:=1 to d do
    for j:=1 to d do
      entry:=reduce_mod_pN_Qx(Numerator(M[i,j]),p,Nmax);
      fin_mat_base[i,j]:=(Qxloc!entry)/lc_r;
    end for;
  end for;
  fin_derivative:=Qxloc!Coefficients(Derivative(r_reduced));

  // The hot finite loop only uses quo(v*M_l,r), never the full product.
  // Quotient extraction is linear and M_l=M_0-l*r'I, so prepare the fixed
  // coefficient map for -quo(v*M_0,r)-v'.  The l-dependent diagonal term is
  // inexpensive and is applied directly at run time.
  fin_quotient_operator:=ZeroMatrix(RationalField(),0,0);
  fin_derivative_quotient_operator:=ZeroMatrix(RationalField(),0,0);
  fin_operator_input_width:=degr;
  fin_operator_output_width:=0;
  if prepare_finite_quotient_operator then
    max_connection_degree:=Max([0] cat
      [Degree(fin_mat_base[i,j]) : i in [1..d], j in [1..d] |
        not IsZero(fin_mat_base[i,j])]);
    fin_operator_output_width:=Max(degr,max_connection_degree+1);
    fin_quotient_operator:=ZeroMatrix(RationalField(),
      d*fin_operator_input_width,d*fin_operator_output_width);
    fin_derivative_quotient_operator:=ZeroMatrix(RationalField(),
      fin_operator_input_width,fin_operator_output_width);
    xloc:=Qxloc.1;
    for input_component:=1 to d do
      for k:=0 to fin_operator_input_width-1 do
        input_row:=(input_component-1)*fin_operator_input_width+k+1;
        for output_component:=1 to d do
          image:=-(xloc^k*fin_mat_base[input_component,output_component]
            div r_reduced);
          if input_component eq output_component and k gt 0 then
            image-:=k*xloc^(k-1);
          end if;
          image:=reduce_mod_pN_Qx(image,p,Nmax);
          if not IsZero(image) and
              Degree(image) ge fin_operator_output_width then
            error "Prepared finite quotient operator has an unexpected degree";
          end if;
          for ell:=0 to fin_operator_output_width-1 do
            fin_quotient_operator[input_row,
              (output_component-1)*fin_operator_output_width+ell+1]
                :=Coefficient(image,ell);
          end for;
        end for;
      end for;
    end for;
    for k:=0 to fin_operator_input_width-1 do
      image:=reduce_mod_pN_Qx(
        (xloc^k*fin_derivative) div r_reduced,p,Nmax);
      for ell:=0 to fin_operator_output_width-1 do
        fin_derivative_quotient_operator[k+1,ell+1]
          :=Coefficient(image,ell);
      end for;
    end for;
  end if;

  // All repeated changes of basis and the infinite connection data live in
  // one Laurent-series ring, so subsequent reductions need only multiply by
  // the prepared matrices.
  Qttinv<t>:=LaurentSeriesRing(RationalField());
  Qttinvd:=RSpace(Qttinv,d);
  Qd:=RSpace(RationalField(),d);
  W:=transition_matrix cmpeq 0 select Winf*W0^(-1) else transition_matrix;
  Winv_tinv:=Evaluate(W^(-1),t^(-1));
  W_tinv:=Evaluate(W,t^(-1));

  Minf:=(r*Ginf)/lc_r;
  Minftinv:=Evaluate(Minf,t^(-1));
  rtinv:=Evaluate(r_monic,1/t);
  rtinv:=reduce_mod_pN_Qttinv(rtinv,p,Nmax);
  for i:=1 to Nrows(Minftinv) do
    for j:=1 to Ncols(Minftinv) do
      Minftinv[i,j]:=reduce_mod_pN_Qttinv(Minftinv[i,j],p,Nmax);
    end for;
  end for;

  // reduce_with_fs only consumes the H1 coordinates and the terminal
  // integral coordinates.  Multiplying by these rectangular blocks is
  // exactly equivalent to forming the full ambient coordinate vector.
  ambient_dimension:=Nrows(quo_map);
  basis_count:=#basis;
  integral_count:=#integrals;
  quo_basis:=Submatrix(quo_map,1,1,Nrows(quo_map),basis_count);
  if integral_count eq 0 then
    quo_selected:=quo_basis;
  else
    quo_integrals:=Submatrix(quo_map,1,
      Ncols(quo_map)-integral_count+1,Nrows(quo_map),integral_count);
    quo_selected:=HorizontalJoin(quo_basis,quo_integrals);
  end if;

  C:=rec<reduction_context_format|>;
  C`Q:=Q; C`p:=p; C`N:=N; C`Nmax:=Nmax;
  C`d:=d; C`degr:=degr; C`r_monic:=r_monic;
  C`r_reduced:=r_reduced; C`lc_r:=lc_r;
  C`fin_mat_base:=fin_mat_base; C`fin_derivative:=fin_derivative;
  C`fin_quotient_operator:=fin_quotient_operator;
  C`fin_operator_input_width:=fin_operator_input_width;
  C`fin_operator_output_width:=fin_operator_output_width;
  C`fin_derivative_quotient_operator:=fin_derivative_quotient_operator;
  C`Qttinv:=Qttinv; C`Qttinvd:=Qttinvd; C`Qd:=Qd;
  C`Winv_tinv:=Winv_tinv; C`W_tinv:=W_tinv;
  C`Minftinv:=Minftinv; C`rtinv:=rtinv;
  C`ord0W:=ord_0_mat(W);
  C`ordinfW:=ord_inf_mat(W);
  C`red_list_fin:=red_list_fin; C`red_list_inf:=red_list_inf;
  C`basis:=basis; C`integrals:=integrals;
  C`quo_selected:=quo_selected; C`basis_count:=basis_count;
  C`integral_count:=integral_count;
  C`ambient_dimension:=ambient_dimension;
  C`preparation_seconds:=Cputime()-tprepare;
  return C;
end function;


// Keep the upstream rational constructor as an explicit reference/fallback.
// The fast constructor returns exactly its reduced integer coefficient maps.
prepare_reduction_context:=function(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
    red_list_fin,red_list_inf,basis,integrals,quo_map :
    prepare_finite_quotient_operator:=false,transition_matrix:=0,
    finite_kernel:="auto")
  if finite_kernel eq "rational" then
    return prepare_reduction_context_reference(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
      red_list_fin,red_list_inf,basis,integrals,quo_map:
      prepare_finite_quotient_operator:=prepare_finite_quotient_operator,
      transition_matrix:=transition_matrix);
  end if;
  assert finite_kernel eq "auto";
  t:=Cputime();
  C:=prepare_reduction_context_reference(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
    red_list_fin,red_list_inf,basis,integrals,quo_map:
    prepare_finite_quotient_operator:=false,transition_matrix:=transition_matrix);
  C`W0_cache:=W0;C`Winf_cache:=Winf;C`G0_cache:=G0;C`Ginf_cache:=Ginf;
  C`W_cache:=transition_matrix cmpeq 0 select Winf*W0^-1 else transition_matrix;
  if prepare_finite_quotient_operator then
    width:=Maximum([C`degr] cat [Degree(a)+1:a in Eltseq(C`fin_mat_base)|a ne 0]);
    ok,A,D:=efr6_quotient_operators(C`fin_mat_base,C`r_reduced,p,Nmax,width);
    if not ok then
      return prepare_reduction_context_reference(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
        red_list_fin,red_list_inf,basis,integrals,quo_map:
        prepare_finite_quotient_operator:=true,transition_matrix:=transition_matrix);
    end if;
    C`fin_integer_operator:=A;C`fin_integer_derivative_operator:=D;
    C`fin_operator_output_width:=width;
  end if;
  // Convert constant operators once, under an explicit coefficient-slot cap.
  // These are exact numerator/denominator pairs; all p-division guards remain
  // in efr6_bounded_product_remainder. A large table retains the native path.
  table_timer:=coho_profile_start("v7_finite_integer_tables",true);
  slots:=&+[Integers()|&+[Integers()|#Coefficients(a):a in Eltseq(M)]:M in red_list_fin];
  C`fin_integer_tables:=[* *];
  if assigned C`fin_integer_operator and slots le 12000000 then
    for M in red_list_fin do
      AZ,AD:=efr6_integer_polynomial_matrix(M);
      Append(~C`fin_integer_tables,<AZ,AD>);
    end for;
  end if;
  printf "EFR7_TABLE_CACHE poles=%o slots=%o cached=%o\n",#red_list_fin,slots,#C`fin_integer_tables;
  coho_profile_end("v7_finite_integer_tables",table_timer,true);
  // A second, modular table is worthwhile across the many affine forms.
  // Keep the combined integer+modular budget at 12 million slots. Tables
  // include the pole denominator's p-adic guard; rows with extra p-division
  // use the original conversion at N+a instead. No table survives a run.
  tt:=coho_profile_start("v11_finite_modular_tables",true);
  C`v11_modular_tables:=[* *];rings:=AssociativeArray();
  if #C`fin_integer_tables gt 0 and 2*slots le 12000000 then
    for pair in C`fin_integer_tables do
      AZ,AD:=Explode(pair);a:=Valuation(AD,p);
      if not IsDefined(rings,a) then
        Ax:=PolynomialRing(Integers(p^(Nmax+a)));rings[a]:=<Ax,Ax!C`r_reduced>;
      end if;
      Append(~C`v11_modular_tables,<ChangeRing(AZ,rings[a][1]),rings[a][2]>);
    end for;
  end if;
  coho_profile_end("v11_finite_modular_tables",tt,true);
  C`structured_quotient_context:=[* *];
  if assigned C`fin_integer_operator and C`degr ge 32 then
    C`structured_quotient_context:=AlternativeQuotientContext(C`fin_mat_base,C`r_reduced,p,Nmax);
  end if;
  C`preparation_seconds:=Cputime(t);
  return C;
end function;

coho_red_fin_prepared:=function(w,C : profile:=false,certify:=false)
  d:=C`d; p:=C`p; N:=C`Nmax;
  Qxz:=Parent(w[1]); Qxloc:=BaseRing(Qxz);
  V:=RSpace(Qxloc,d);
  f0:=RSpace(Qxz,d)!0;

  if &and[IsZero(w[i]) : i in [1..d]] then
    return w,f0;
  end if;
  l0:=-val_Qxz_d(w);
  if l0 le 0 then
    return w,f0;
  end if;

  // Stream one pole and its carry. Retain the primitive coefficients, which
  // later mixed-extension calculations need, but not a second mutable copy
  // of every coefficient of the input differential.
  carry:=V!0;

  // Primitive coefficients are independent by pole order; assemble once.
  primitive_coeffs:=[[Qxloc!0:j in [1..l0]]:i in [1..d]];
  times:=[RealField(20)!0:j in [1..6]];
  bounded:=assigned C`fin_integer_operator;
  structured_context:=[* *];
  if bounded and C`degr ge 32 then
    try structured_context:=C`structured_quotient_context;
    catch old_context; structured_context:=[* *];end try;
    if #structured_context eq 0 then
      structured_context:=AlternativeQuotientContext(C`fin_mat_base,C`r_reduced,p,N);
    end if;
  end if;
  has_tables:=false;
  try has_tables:=assigned C`fin_integer_tables and #C`fin_integer_tables ge l0;
  catch old_context;has_tables:=false;end try;
  modular_tables:=[* *];
  try
    if assigned C`v11_modular_tables and #C`v11_modular_tables ge l0 then
      modular_tables:=C`v11_modular_tables;
    end if;
  catch legacy_context;end try;
  l:=l0;
  while l gt 0 do
    wvec:=(V![Coefficient(w[i],-l):i in [1..d]])+carry;
    t:=Cputime();
    if bounded then
      if has_tables then
        AZ,AD:=Explode(C`fin_integer_tables[l]);
      else
        AZ,AD:=efr6_integer_polynomial_matrix(C`red_list_fin[l]);
      end if;
      times[1]+:=Cputime(t);t:=Cputime();
      pair:=#modular_tables ge l select modular_tables[l] else [* *];
      vvec:=efr6_bounded_product_remainder(wvec,AZ,AD,C`r_reduced,p,N:prepared:=pair);
    else
      vvec:=wvec*C`red_list_fin[l];
      for i:=1 to d do vvec[i]:=vvec[i] mod C`r_reduced;end for;
    end if;
    times[2]+:=Cputime(t);t:=Cputime();
    for i:=1 to d do
      primitive_coeffs[i][l0-l+1]:=reduce_mod_pN_Qx(vvec[i],p,N);
    end for;
    times[3]+:=Cputime(t);t:=Cputime();

    if bounded and C`degr ge 32 and
        &and[Valuation(c,p) ge 0:c in &cat[Coefficients(a):a in Eltseq(vvec)]|c ne 0] then
      // Apply the polynomial operator directly. Expanding it to a dense
      // coefficient matrix squares the branch-degree dimension needlessly.
      // Negative row valuations must use the rounded dense operator: its
      // coefficient rounding cannot be moved across division by p.
      uvec:=AlternativeBoundedQuotient(vvec,C`fin_mat_base,C`r_reduced,l,p,N:
        prepared:=structured_context);
      times[4]+:=Cputime(t);t:=Cputime();
      for i in [1..d] do
        uvec[i]:=reduce_mod_pN_Qx(uvec[i]+wvec[i] div C`r_reduced,p,N);
      end for;
    elif assigned C`fin_integer_operator or Nrows(C`fin_quotient_operator) gt 0 then
      vflat:=[];
      for i:=1 to d do
        for k:=0 to C`fin_operator_input_width-1 do
          Append(~vflat,Coefficient(vvec[i],k));
        end for;
      end for;
      Vcoeff:=Matrix(RationalField(),d,C`fin_operator_input_width,vflat);
      if assigned C`fin_integer_operator then
        row:=Vector(Rationals(),vflat);
        // The native integer product won the measured non-structured
        // comparison. Keep bounded modular products as an explicit helper.
        uflat:=efr6_integer_row_product(row,C`fin_integer_operator,1);
        VZ,VD:=efr6_integer_matrix(Vcoeff);
        derivative_quotients:=ChangeRing(VZ*C`fin_integer_derivative_operator,Rationals())/VD;
      else
        uflat:=Vector(RationalField(),vflat)*C`fin_quotient_operator;
        derivative_quotients:=Vcoeff*C`fin_derivative_quotient_operator;
      end if;
      times[4]+:=Cputime(t);t:=Cputime();
      uvec:=V!0;
      for i:=1 to d do
        coeffs:=[RationalField() |
          uflat[(i-1)*C`fin_operator_output_width+k+1]
            +l*derivative_quotients[i,k+1]
            : k in [0..C`fin_operator_output_width-1]];
        uvec[i]:=Qxloc!coeffs;
        uvec[i]+:=wvec[i] div C`r_reduced;
        uvec[i]:=reduce_mod_pN_Qx(uvec[i],p,N);
      end for;
    else
      uvec:=wvec-vvec*C`fin_mat_base;
      for i:=1 to d do
        uvec[i]+:=l*vvec[i]*C`fin_derivative;
        uvec[i]:=reduce_mod_pN_Qx(
          (uvec[i] div C`r_reduced)-Derivative(vvec[i]),p,N);
      end for;
    end if;
    times[5]+:=Cputime(t);
    if certify then
      // Independent characteristic-zero differential identity at each pole.
      // No precision bound or nonzero residual is waived by this diagnostic.
      err:=wvec-vvec*C`fin_mat_base;
      for i:=1 to d do
        err[i]+:=l*vvec[i]*C`fin_derivative-C`r_reduced*(Derivative(vvec[i])+uvec[i]);
      end for;
      assert &and[Valuation(c,p) ge N:c in &cat[Coefficients(a):a in Eltseq(err)]|c ne 0];
    end if;
    if profile and ((l0-l) mod 50 eq 0 or l eq 1) then
      printf "EFR6_FINITE pole=%o initial=%o bounded=%o prepare=%o product_remainder=%o primitive=%o quotient=%o normalize=%o\n",
        l,l0,bounded,times[1],times[2],times[3],times[4],times[5];
    end if;
    carry:=uvec;
    l-:=1;
  end while;

  t:=Cputime();
  for i:=1 to d do
    f0[i]:=Qxz!primitive_coeffs[i]*Qxz.1^(-l0);
    coeffs:=[];
    coeffs[1]:=Coefficient(w[i],0)+carry[i];
    if not IsZero(w[i]) then
      for j:=1 to Degree(w[i]) do
        coeffs[j+1]:=Coefficient(w[i],j);
      end for;
    end if;
    w[i]:=Qxz!coeffs;
  end for;
  if profile then printf "EFR6_FINITE_ASSEMBLE cpu=%o\n",Cputime(t);end if;
  return w,f0;
end function;


change_basis_b0binf_prepared:=function(w,C)
  out:=C`Qttinvd!0;
  for i:=1 to C`d do
    temp:=eval_pN(w[i],C`r_monic,C`p,C`Nmax);
    if IsZero(temp) then
      out[i]:=C`Qttinv!0;
    else
      out[i]:=C`Qttinv.1^(-Degree(temp)) *
        (C`Qttinv!Reverse(Coefficients(temp)));
    end if;
  end for;
  return out*C`Winv_tinv;
end function;


coho_red_inf_prepared:=function(w,C)
  d:=C`d; p:=C`p; N:=C`Nmax; degr:=C`degr;
  Qttinv:=C`Qttinv; Qttinvd:=C`Qttinvd; t:=Qttinv.1;
  Qxxinv<x>:=LaurentSeriesRing(RationalField());
  finf:=RSpace(Qxxinv,d)!0;

  if &and[IsZero(w[i]) : i in [1..d]] then
    return w,finf,0;
  end if;
  vallist:=[Valuation(w[i]) : i in [1..d] | not IsZero(w[i])];
  deglist:=[0] cat [Degree(w[i]) : i in [1..d] | not IsZero(w[i])];
  valw:=Minimum(vallist); degw:=Maximum(deglist);
  wcoefs:=[];
  for i:=1 to d do
    Append(~wcoefs,[RationalField() |
      Coefficient(w[i],j) : j in [valw..degw]]);
  end for;

  m0:=-valw-degr+1;
  m:=m0;
  while m gt -(C`ord0W+1) do
    wvec:=C`Qd![-wcoefs[i][-m+m0+1] : i in [1..d]];
    vvec:=wvec*C`red_list_inf[m];
    for i:=1 to d do
      finf[i]+:=reduce_mod_pN_Q(vvec[i],p,N)*x^m;
    end for;
    dif:=((Qttinvd!vvec)*t^(-m)*C`Minftinv)
      +C`rtinv*m*t^(1-m)*(Qttinvd!vvec);
    for i:=1 to d do
      difmodpN:=reduce_mod_pN_Qttinv(dif[i],p,N);
      coeffs,val:=Coefficients(difmodpN);
      for j:=1 to #coeffs do
        wcoefs[i][j+val-1+m0+degr]-:=coeffs[j];
      end for;
      wcoefs[i][-m+m0+1]:=0;
    end for;
    m-:=1;
  end while;

  for i:=1 to d do
    w[i]:=reduce_mod_pN_Qttinv(
      t^(-m0-degr+1)*(Qttinv!wcoefs[i]),p,N);
  end for;
  return w,finf,m0;
end function;


change_basis_binfb0_prepared:=function(w,C)
  t:=C`Qttinv.1;
  w:=w*C`W_tinv;
  w:=Evaluate(w,t^(-1));
  for i:=1 to Ncols(w) do
    temp:=w[1,i];
    if not IsZero(temp) then
      for j:=Valuation(temp) to -1 do
        temp-:=Coefficient(temp,j)*t^j;
      end for;
    end if;
    w[1,i]:=temp;
  end for;
  return Evaluate(w,Parent(C`r_monic).1);
end function;


reduce_with_fs_prepared:=function(dif,C : profile:=false)
  v4_reduction_finite:=coho_profile_start("v4_reduction_finite",profile);
  dif,f0:=coho_red_fin_prepared(dif,C:profile:=profile);
  coho_profile_end("v4_reduction_finite",v4_reduction_finite,profile);
  v4_reduction_to_infinity:=coho_profile_start("v4_reduction_to_infinity",profile);
  dif:=change_basis_b0binf_prepared(dif,C);
  coho_profile_end("v4_reduction_to_infinity",v4_reduction_to_infinity,profile);
  v4_reduction_infinite:=coho_profile_start("v4_reduction_infinite",profile);
  dif,finf,minf:=coho_red_inf_prepared(dif,C);
  coho_profile_end("v4_reduction_infinite",v4_reduction_infinite,profile);
  v4_reduction_to_finite:=coho_profile_start("v4_reduction_to_finite",profile);
  dif:=change_basis_binfb0_prepared(dif,C);

  coho_profile_end("v4_reduction_to_finite",v4_reduction_to_finite,profile);
  v4_reduction_quotient_primitives:=coho_profile_start("v4_reduction_quotient_primitives",profile);
  T:=[];
  for k:=1 to C`d do
    for j:=0 to C`degr-C`ord0W-C`ordinfW-2 do
      Append(~T,Coefficient(dif[1,k],j));
    end for;
  end for;
  selected:=Vector(T)*C`quo_selected;

  coefs:=[reduce_mod_pN_Q(selected[j],C`p,C`N)
    : j in [1..C`basis_count]];
  if C`integral_count eq 0 then
    fend:=Parent(f0)!0;
  else
    fend:=Parent(C`integrals[1])!0;
    for j:=1 to C`integral_count do
      fend+:=reduce_mod_pN_Q(
        selected[C`basis_count+j],C`p,C`Nmax)*C`integrals[j];
    end for;
  end if;
  coho_profile_end("v4_reduction_quotient_primitives",v4_reduction_quotient_primitives,profile);
  return coefs,f0,finf,fend,minf;
end function;


reduce_with_fs:=function(dif,Q,p,N,Nmax,r,W0,Winf,G0,Ginf,red_list_fin,red_list_inf,basis,integrals,quo_map)

    // Reduces the differential dif (given w.r.t. the basis b^0 dx/z) in H^1(U).
    // 
    // returns:
    // --------
    // coefs    : the coefficients of the cohomology class (w.r.t. the given basis of H^1(U))
    // f0,finf,f: the three functions one has to substract the d of, to get from dif to its 
    //            reduction (w.r.t. b^0,b^inf,b^0)

    d:=Degree(Q); 
    degr:=Degree(r);

    dif0:=dif;

    dif,f0:=coho_red_fin(dif,Q,p,Nmax,r,G0,red_list_fin); 
    dif:=change_basis_b0binf(dif,p,Nmax,r,W0,Winf);
    dif,finf,minf:=coho_red_inf(dif,Q,p,Nmax,r,W0,Winf,Ginf,red_list_inf); 
    // minf is the bound on precision loss during reduction above 
    dif:=change_basis_binfb0(dif,W0,Winf);

    W:=Winf*W0^(-1);
    ord0W:=ord_0_mat(W);
    ordinfW:=ord_inf_mat(W);

    T:=[];
    for k:=1 to d do
      for j:=0 to degr-ord0W-ordinfW-2 do
        T:=Append(T,Coefficient(dif[1,k],j));
      end for;
    end for;

    v:=Vector(T)*quo_map;

    coefs:=[];
    for j:=1 to #basis do
      coefs[j]:=reduce_mod_pN_Q(v[j],p,N);
    end for;

    fend:=Parent(integrals[1])!0;
    for j:=1 to #integrals do
      fend:=fend+reduce_mod_pN_Q(v[NumberOfColumns(quo_map)-#integrals+j],p,Nmax)*integrals[j];
    end for;

    // Optional test:

    // test_reduce_with_fs(Vector(dif0),Q,p,N,Nmax,r,W0,Winf,G0,Ginf,red_list_fin,red_list_inf,basis,integrals,quo_map,coefs,f0,finf,f); 

    return coefs,f0,finf,fend,minf; 

end function;
