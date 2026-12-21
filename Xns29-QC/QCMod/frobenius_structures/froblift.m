getrings:=function(p,N)

  // Construct rings mod p^N.

  O:=IntegerRing(p^N);
  Ox<x>:=PolynomialRing(O);
  S<z>:=LaurentSeriesRing(Ox); // z=r
  R<y>:=PolynomialRing(S);
  return O,Ox,S,R;
end function;


radix_reduce:=function(f,r); 

  // Eliminate powers of x >= deg(r) in f.
  
  C:=Coefficients(f);
  for i:=1 to #C do
    if C[i] ne 0 then
      v:=Valuation(C[i]);
      D:=Coefficients(C[i]);
      j:=1;
      while j le #D do 
        if Degree(D[j]) ge Degree(r) then
          a,b:=Quotrem(D[j],BaseRing(BaseRing(Parent(f)))!r); 
          D[j]:= b;
          if #D lt j+1 then
            D[j+1]:=a;
          else
            D[j+1]:=D[j+1]+a;
          end if;      
        end if;
        j:=j+1;
      end while;
      C[i]:=(BaseRing(Parent(f)).1)^v*(BaseRing(Parent(f))!D);
    end if;  
  end for;
  return Parent(f)!C; 
end function;


reduce_mod_Q:=function(f,Q,r); 

  // Eliminate powers of y >= deg(Q) in f.
  
  f:=radix_reduce(f,r);
  Q:=radix_reduce(Q,r);

  while Degree(f) ge Degree(Q) do
    f:=f-Coefficient(f,Degree(f))*(Parent(f).1)^(Degree(f)-Degree(Q))*(Parent(f)!Q);
    f:=radix_reduce(f,r);
  end while;
  // f:=radix_reduce(f,r); // possibly move back into the loop
  
  return f;  
end function;


xpforx:=function(f,xp,r) 

  // Substitute x^p for x in an element of R (without any z).

  // 1) Determine the degree degxf of f in x.
  
  C:=Coefficients(f);
  degxf:=0;
  for i:=1 to #C do
    if (C[i] ne 0) and (Degree(Coefficient(C[i],0)) gt degxf) then
      degxf:=Degree(Coefficient(C[i],0));
    end if;
  end for;

  // 2) Compute the radix_reduction of (x^p)^k for k up to degxf.

  xppow:=[];
  xppow[1]:=Parent(f)!1;
  xppow[2]:=xp;
  for i:=2 to degxf do
    xppow:=Append(xppow,radix_reduce(xppow[i]*xp,r));
  end for;

  // 3) Substitute x^p into f(-,y).

  out:=Parent(f)!0;
  for i:=1 to #C do
    D:=Coefficients(Coefficient(C[i],0));
    for j:=1 to #D do
      out:=out+D[j]*xppow[j]*(Parent(f).1)^(i-1);
    end for;
  end for;

  return out;
end function;


load "frobenius_structures/packed_product.m";
load "frobenius_structures/packed_batch.m";

// V4 contexts are local to one coefficient ring and precision. They do not
// alter N, the Newton schedule, Laurent-series bounds, or certified losses.
// No context is serialized or imported from an earlier run.
efr_radix_context_format:=recformat<R,Q,r>;
efr_substitution_context_format:=recformat<R,r,xp,powers,limit,calls,extensions,fallbacks,prime,direct_calls>;

function efr_radix_context(R,Q,r)
  rr:=BaseRing(BaseRing(R))!r;
  qq:=radix_reduce(R!Q,rr);
  assert LeadingCoefficient(qq) eq 1;
  return rec<efr_radix_context_format | R:=R,Q:=qq,r:=rr>;
end function;

function efr_reduce_mod_Q(f,C)
  // Same elimination order as reduce_mod_Q; fixed Q is already normalized.
  assert Parent(f) cmpeq C`R;
  f:=radix_reduce(f,C`r);
  d:=Degree(C`Q);
  while Degree(f) ge d do
    f-:=Coefficient(f,Degree(f))*(C`R.1)^(Degree(f)-d)*C`Q;
    f:=radix_reduce(f,C`r);
  end while;
  return f;
end function;

function efr_substitution_context(R,xp,r : cache_limit:=256,frobenius_prime:=0)
  assert cache_limit ge 0;
  if frobenius_prime gt 0 then
    assert R!xp eq radix_reduce(R!((BaseRing(BaseRing(R)).1)^frobenius_prime),r);
  end if;
  return rec<efr_substitution_context_format | R:=R,
    r:=BaseRing(BaseRing(R))!r,xp:=R!xp,powers:=[R!1],
    limit:=cache_limit,calls:=0,extensions:=0,fallbacks:=0,prime:=frobenius_prime,direct_calls:=0>;
end function;

procedure efr_xpforx(~C,f,~out)
  // Cache at most limit+1 powers. Above that threshold retain the original
  // routine, releasing its temporary table after use. This bounds retained
  // cache size (not the size of the mathematical answer).
  assert Parent(f) cmpeq C`R;
  C`calls+:=1;
  if IsZero(f) then out:=C`R!0;return;end if;
  coeffs:=Coefficients(f);
  if C`prime gt 0 then
    // Exact sparse substitution f(x,y) -> f(x^p,y), followed by radix
    // normalization. Inputs here have no z dependence. This avoids building
    // every intermediate power of the already radix-reduced x^p.
    Ox:=BaseRing(BaseRing(C`R));Ocoeff:=BaseRing(Ox);converted:=[];
    for c in coeffs do
      assert c eq Parent(c)!Coefficient(c,0);
      cc:=Coefficients(Coefficient(c,0));
      if IsEmpty(cc) then Append(~converted,Ox!0);continue;end if;
      expanded:=[Ocoeff|0:i in [0..C`prime*(#cc-1)]];
      for j in [1..#cc] do expanded[1+C`prime*(j-1)]:=cc[j];end for;
      Append(~converted,Ox!expanded);
    end for;
    out:=radix_reduce(C`R!converted,C`r);
    C`direct_calls+:=1;return;
  end if;
  deg:=Maximum([0] cat [Degree(Coefficient(c,0)):c in coeffs]);
  if deg gt C`limit then
    C`fallbacks+:=1;out:=xpforx(f,C`xp,C`r);return;
  end if;
  powers:=C`powers;
  while #powers le deg do
    if #powers eq 1 then Append(~powers,C`xp);
    else Append(~powers,radix_reduce(powers[#powers]*C`xp,C`r));end if;
    C`extensions+:=1;
  end while;
  C`powers:=powers;
  out:=C`R!0;
  for i:=1 to #coeffs do
    cc:=Coefficients(Coefficient(coeffs[i],0));
    for j:=1 to #cc do
      if not IsZero(cc[j]) then out+:=cc[j]*powers[j]*(C`R.1)^(i-1);end if;
    end for;
  end for;
end procedure;

function efr_lift_product(f,g,r : profile:=false)
  if Degree(r) ge 64 and Characteristic(BaseRing(BaseRing(BaseRing(Parent(f))))) gt 2^32 then
    return efr_packed_product(f,g:profile:=profile);
  end if;
  return f*g;
end function;

pow:=function(f,n,Q,r);

  // Computes f^n for an element f in R

  if n eq 0 then
    return Parent(f)!1;
  end if;

  digits:=Intseq(n,2);
  f2i:=f;
  
  if digits[1] eq 1 then 
    fpow:=f;
  else
    fpow:=Parent(f)!1;
  end if;

  for i:=2 to #digits do
    f2i:=reduce_mod_Q(f2i*f2i,Q,r);
    if digits[i] eq 1 then
      fpow:=reduce_mod_Q(fpow*f2i,Q,r);
    end if;
  end for;

  return fpow;
  
end function;


froblift:=function(Q,p,N,r,Delta,s,W0 : W0_inverse:=0, profile:=false,
    substitution_cache_limit:=256, validate:=false);

  total_timer:=coho_profile_start("v4_lift_total",profile);
  init_timer:=coho_profile_start("v4_lift_initialize",profile);
  // 1) Compute matrix of F_p on R w.r.t. basis [y^i]

  O,Ox,S,R:=getrings(p,N);
  x:=Ox.1; y:=R.1; z:=S.1;

  d:=Degree(Q);

  C:=[];
  for i:=1 to d+1 do
    C[i]:=Ox!(Coefficient(Q,i-1));
  end for;
  Q:=(R!C);

  rQx:=Parent(Numerator(W0[1,1]))!r;
  rQx:=rQx/LeadingCoefficient(rQx);

  r:=(Ox!Coefficients(r));
  Delta:=(Ox!Coefficients(Delta));

  C:=[];
  for i:=1 to Degree(s)+1 do
    C[i]:=Ox!(Coefficient(s,i-1));
  end for;
  s:=(R!C);
  lc:=LeadingCoefficient(r);
  r:=r/lc;
  s:=s/lc;
  Delta:=Delta/lc; 

  cnt:=1;
  while (r^cnt mod Delta ne 0) do
    cnt:=cnt+1;
  end while;
  g:=r^cnt div Delta;

  prec:=[];
  k:=N;
  while k gt 1 do
    prec:=Append(prec,k);
    k:=Ceiling(k/2);
  end while;
  prec:=Reverse(prec);

  alpha:=R!(z^(-p));
  beta:=pow(y,p,Q,r);
  xp:=pow(R!x,p,Q,r);	

  coho_profile_end("v4_lift_initialize",init_timer,profile);
  for i:=1 to #prec do
    step_name:=Sprintf("v4_lift_newton_N%o",prec[i]);
    step_timer:=coho_profile_start(step_name,profile);
    sub_timer:=coho_profile_start("v4_lift_substitution",profile);
    Oi,Oxi,Si,Ri:=getrings(p,prec[i]);
    xpi:=Ri!xp;				
    reduction:=efr_radix_context(Ri,Q,r);
    substitution:=efr_substitution_context(Ri,xpi,r:cache_limit:=substitution_cache_limit,frobenius_prime:=p);
    efr_xpforx(~substitution,Ri!(Oxi!r),~rxp);
    efr_xpforx(~substitution,Ri!(Oxi!g),~gxp);
    efr_xpforx(~substitution,Ri!Q,~Qxp);
    efr_xpforx(~substitution,Ri!s,~sxp);
    coho_profile_end("v4_lift_substitution",sub_timer,profile);
    inv_timer:=coho_profile_start("v4_lift_inverse",profile);
    alpha:=(Ri!alpha); 							
    alpha:=radix_reduce(alpha*radix_reduce(2-alpha*rxp,r),r); // alpha=F_p(1/r)

    alpha_power:=alpha;
    for j:=2 to cnt do
      alpha_power:=radix_reduce(alpha_power*alpha,r);
    end for; 

    alpha1:=radix_reduce(gxp*alpha_power,r); // alpha1=F_p(1/Delta)
	
    coho_profile_end("v4_lift_inverse",inv_timer,profile);
    powers_timer:=coho_profile_start("v4_lift_beta_powers",profile);
    powers:=[];
    powers[1]:=Ri!1;
    for j:=2 to d+1 do
      op:=Sprintf("v5_newton_N%o_power_%o_multiply",prec[i],j-1);
      tt:=coho_profile_start(op,profile);product:=efr_lift_product(Ri!beta,powers[j-1],reduction`r:profile:=profile);
      coho_profile_end(op,tt,profile);
      op:=Sprintf("v5_newton_N%o_power_%o_reduce",prec[i],j-1);
      tt:=coho_profile_start(op,profile);powers[j]:=efr_reduce_mod_Q(product,reduction);
      coho_profile_end(op,tt,profile);
    end for;

    coho_profile_end("v4_lift_beta_powers",powers_timer,profile);
    eval_timer:=coho_profile_start("v4_lift_evaluate_Q_s",profile); 								
 								
    evalQxp:=Ri!0;
    for j:=0 to d do
      evalQxp:=evalQxp+Coefficient(Qxp,j)*powers[j+1];
    end for;
    evalQxp:=radix_reduce(evalQxp,r);
    evalsxp:=Ri!0;
    for j:=0 to Degree(s) do
      evalsxp:=evalsxp+Coefficient(sxp,j)*powers[j+1];
    end for;
    evalsxp:=radix_reduce(evalsxp,r);

    coho_profile_end("v4_lift_evaluate_Q_s",eval_timer,profile);
    correction_timer:=coho_profile_start("v4_lift_correction",profile);
    beta:=(Ri!beta);
    beta:=radix_reduce(beta-efr_reduce_mod_Q(radix_reduce(efr_lift_product(evalQxp,evalsxp,reduction`r:profile:=profile),r),reduction)*(Ri!alpha1),r);
    coho_profile_end("v4_lift_correction",correction_timer,profile);
    if profile then printf "EFR5_SUBSTITUTION precision=%o calls=%o powers=%o fallbacks=%o direct_calls=%o\n",
      prec[i],substitution`calls,substitution`extensions,substitution`fallbacks,substitution`direct_calls;end if;
    coho_profile_end(step_name,step_timer,profile);

  end for;

  // (slow) optional tests:
  // ----------------------
  //radix_reduce(alpha*xpforx(R!(Ox!r),xp,r),r) eq 1;          
  //radix_reduce(alpha1*xpforx(R!(Ox!Delta),xp,r),r) eq 1;     
  //reduce_mod_Q(Evaluate(xpforx(R!Q,xp,r),beta),R!Q,r) eq 0;  

  alpha:=(R!alpha);
  beta:=(R!beta);

  // Optional regression certificate; not a replacement for precision bounds.
  // Same target modulus as upstream; these checks may be expensive.
  if validate then
    assert radix_reduce(alpha*xpforx(R!(Ox!r),xp,r),r) eq 1;
    // At N=1 there is no Newton iteration, hence no alpha1 variable yet.
    // This branch is only a regression certificate, never production work.
    alpha1_check:=N eq 1 select
      radix_reduce(xpforx(R!(Ox!g),xp,r)*pow(alpha,cnt,Q,r),r) else R!alpha1;
    assert radix_reduce(alpha1_check*xpforx(R!(Ox!Delta),xp,r),r) eq 1;
    assert reduce_mod_Q(Evaluate(xpforx(R!Q,xp,r),beta),R!Q,r) eq 0;
  end if;
  reduction:=efr_radix_context(R,Q,r);
  powers_timer:=coho_profile_start("v4_lift_output_powers",profile);
  // 2) Compute matrix of F_p on R w.r.t. basis [y^i/r]
  
  mat:=ZeroMatrix(S,d,d); 
  Fpyir:=z*(alpha);        		 // r*F_p(y^0/r)
  for i:=1 to d do
    mat[1,i]:=Coefficient(Fpyir,i-1);
  end for;
  for i:=2 to d do
    op:=Sprintf("v5_output_power_%o_multiply",i-1);
    tt:=coho_profile_start(op,profile);product:=efr_lift_product(beta,Fpyir,reduction`r:profile:=profile);
    coho_profile_end(op,tt,profile);
    op:=Sprintf("v5_output_power_%o_reduce",i-1);
    tt:=coho_profile_start(op,profile);Fpyir:=efr_reduce_mod_Q(product,reduction);
    coho_profile_end(op,tt,profile); // r*F_p(y^(j+1)/r) = F_p(y)*(r*F_p(y^j/r))
    for j:=1 to d do
      mat[i,j]:=Coefficient(Fpyir,j-1);
    end for;
  end for;

  coho_profile_end("v4_lift_output_powers",powers_timer,profile);
  basis_timer:=coho_profile_start("v4_lift_inverse_basis_convert",profile);
  // 3) Compute the matrix of F_p on R w.r.t. basis [b^0_i/r] (i.e. Fp(W0)*mat*W0^(-1))

  W0inv:=W0_inverse cmpeq 0 select W0^(-1) else W0_inverse;
  ordrW0inv:=ord_r_mat(W0inv,rQx);
  W0invS:=ZeroMatrix(S,d,d);
  for i:=1 to d do
    for j:=1 to d do
      W0invS[i,j]:=Coefficient(radix_reduce(R!(z^(ordrW0inv)*(Ox!Numerator((Parent(W0[1,1])!rQx)^(-ordrW0inv)*W0inv[i,j]))),r),0); // Compute S!W0^(-1)
    end for;
  end for;

  coho_profile_end("v4_lift_inverse_basis_convert",basis_timer,profile);
  multiply_timer:=coho_profile_start("v4_lift_right_basis_product",profile);
  tt:=coho_profile_start("v5_lift_right_matrix_multiply",profile);
  mat:=V9LaurentMatrixProduct(mat,W0invS:profile:=profile);
  coho_profile_end("v5_lift_right_matrix_multiply",tt,profile);
  tt:=coho_profile_start("v5_lift_right_radix_reduction",profile); // Compute mat*W0^(-1)
  for i:=1 to d do
    for j:=1 to d do
      mat[i,j]:=Coefficient(radix_reduce(R!mat[i,j],r),0); 
    end for;
  end for;

  coho_profile_end("v5_lift_right_radix_reduction",tt,profile);
  coho_profile_end("v4_lift_right_basis_product",multiply_timer,profile);
  basis_timer:=coho_profile_start("v4_lift_frobenius_basis_convert",profile);
  ordrW0:=ord_r_mat(W0,rQx);
  tt:=coho_profile_start("v5_lift_alpha_W0_power",profile);
  alpha_W0:=pow(alpha,-ordrW0,Q,r);
  coho_profile_end("v5_lift_alpha_W0_power",tt,profile);
  r_W0:=(Parent(W0[1,1])!rQx)^(-ordrW0);
  substitution:=efr_substitution_context(R,xp,r:cache_limit:=substitution_cache_limit,frobenius_prime:=p);
  batch_indices:=[<i,j>:i,j in [1..d]|not IsZero(W0[i,j])];
  // Factor the COMMON denominator before applying Frobenius. Previously
  // all d^2 numerators repeated r^m/D. Since substitution is a ring map,
  // alpha^m * phi((r^m/D)*n_ij) = (alpha^m*phi(r^m/D))*phi(n_ij).
  // Reassociate only finite Laurent polynomials; unknown tails keep the old
  // precision-aware path. The original p^N coefficient ring is unchanged.
  common_timer:=coho_profile_start("v9_lift_common_basis_denominator",profile);
  multiplier:=alpha_W0;denominator:=r_W0;
  finite_alpha:=&and[AbsolutePrecision(c) eq Infinity():c in Coefficients(alpha_W0)];
  if finite_alpha then
    D:=LCM([Denominator(c):c in Eltseq(W0)]);
    common:=r_W0/(Parent(W0[1,1])!D);
    if Denominator(common) eq 1 and
       &and[Denominator((Parent(c)!D)*c) eq 1:c in Eltseq(W0)] and
       &and[Valuation(c,p) ge 0:c in Coefficients(Numerator(common)) cat &cat[Coefficients(Numerator((Parent(v)!D)*v)):v in Eltseq(W0)]|c ne 0] then
      assert (Parent(W0[1,1])!D)*common eq r_W0;
      efr_xpforx(~substitution,R!(Ox!Numerator(common)),~common_image);
      multiplier:=radix_reduce(efr_lift_product(alpha_W0,common_image,r:profile:=profile),r);
      denominator:=Parent(W0[1,1])!D;
      if profile then printf "EFR9_BASIS_COMMON degree=%o common_degree=%o modulus_exponent=%o certified=true\n",Degree(D),Degree(Numerator(common)),N;end if;
    end if;
  end if;
  coho_profile_end("v9_lift_common_basis_denominator",common_timer,profile);
  batch_polys:=[Ox!Numerator(denominator*W0[ij[1],ij[2]]):ij in batch_indices];
  batch_ok,batch_values:=V9BatchSubstitution(batch_polys,R,p,r:profile:=profile);
  batch_position:=0;
  FpW0S:=ZeroMatrix(S,d,d);
  for i:=1 to d do
    for j:=1 to d do
      if not IsZero(W0[i,j]) then
        label:=Sprintf("v6_lift_basis_entry_%o_%o",i,j);
        tt:=coho_profile_start(label cat "_substitute",profile);
        batch_position+:=1;
        if batch_ok then entry:=batch_values[batch_position];
        else efr_xpforx(~substitution,R!(Ox!Numerator(denominator*W0[i,j])),~entry);end if;
        coho_profile_end(label cat "_substitute",tt,profile);
        tt:=coho_profile_start(label cat "_multiply",profile);
        product:=efr_lift_product(multiplier,entry,reduction`r:profile:=profile);
        coho_profile_end(label cat "_multiply",tt,profile);
        tt:=coho_profile_start(label cat "_normalize",profile);
        FpW0S[i,j]:=Coefficient(radix_reduce(product,r),0);
        coho_profile_end(label cat "_normalize",tt,profile);
      end if;
    end for;
  end for;

  coho_profile_end("v4_lift_frobenius_basis_convert",basis_timer,profile);
  multiply_timer:=coho_profile_start("v4_lift_left_basis_product",profile);
  tt:=coho_profile_start("v5_lift_left_matrix_multiply",profile);
  mat:=V9LaurentMatrixProduct(FpW0S,mat:profile:=profile);
  coho_profile_end("v5_lift_left_matrix_multiply",tt,profile);
  tt:=coho_profile_start("v5_lift_left_radix_reduction",profile); // Compute Fp(W0)*mat*W0^(-1)
  for i:=1 to d do
    for j:=1 to d do 
      mat[i,j]:=Coefficient(radix_reduce(R!mat[i,j],r),0);
    end for;
  end for;

  coho_profile_end("v5_lift_left_radix_reduction",tt,profile);
  coho_profile_end("v4_lift_left_basis_product",multiply_timer,profile);
  coho_profile_end("v4_lift_total",total_timer,profile);
  return mat; // matrix of Fp on R w.r.t. basis [b^0_i/r]

end function;


efr_frobenius_action_format:=recformat<p,N,d,S,Sout,substitution,xp_minus_one>;

function efr_frobenius_action_context(Q,p,N,r : cache_limit:=256)
  O,Ox,S,R:=getrings(p,N-1);
  rr:=Ox!Coefficients(r);rr/:=LeadingCoefficient(rr);
  xp_minus_one:=pow(R!(Ox.1),p-1,R!Q,rr);
  xp:=radix_reduce(xp_minus_one*(R!(Ox.1)),rr);
  Oout,Oxout,Sout,Rout:=getrings(p,N);
  return rec<efr_frobenius_action_format | p:=p,N:=N,d:=Degree(Q),
    S:=S,Sout:=Sout,xp_minus_one:=xp_minus_one,
    substitution:=efr_substitution_context(R,xp,rr:cache_limit:=cache_limit,frobenius_prime:=p)>;
end function;

procedure efr_frobenius_with_context(~C,w,frobmatb0r,~frob : profile:=false,
    accumulate_before_reduce:=true,product_method:="auto")
  timer:=coho_profile_start("v4_form_frobenius_action",profile);
  sub:=C`substitution;R:=sub`R;Ox:=BaseRing(C`S);
  frob:=RSpace(C`S,C`d)!0;
  substitution_cpu:=0.;product_cpu:=0.;normalization_cpu:=0.;
  row_entries:=[C`S|0:i in [1..C`d]];
  for i:=1 to C`d do
    if IsZero(w[i]) then continue;end if;
    t:=Cputime();
    efr_xpforx(~sub,R!(Ox!Coefficients(w[i])),~temp);
    temp:=radix_reduce(C`xp_minus_one*temp,sub`r);
    substitution_cpu+:=Cputime(t);
    assert Degree(temp) le 0;
    tempS:=Coefficient(temp,0);
    if accumulate_before_reduce and product_method eq "auto" then
      row_entries[i]:=tempS;continue;
    end if;
    for j:=1 to C`d do
      if IsZero(frobmatb0r[i,j]) then continue;end if;
      t:=Cputime();
      if accumulate_before_reduce then
        // Radix normalization is linear in this exact residue ring. No
        // polynomial coefficient or Laurent precision is truncated here.
        frob[j]+:=frobmatb0r[i,j]*tempS;
        product_cpu+:=Cputime(t);
      else
        product:=frobmatb0r[i,j]*temp;product_cpu+:=Cputime(t);t:=Cputime();
        frob[j]:=Coefficient(radix_reduce(frob[j]+product,sub`r),0);
        normalization_cpu+:=Cputime(t);
      end if;
    end for;
  end for;
  if accumulate_before_reduce and product_method eq "auto" then
    t:=Cputime();
    block:=V9LaurentMatrixProduct(Matrix(C`S,1,C`d,row_entries),ChangeRing(frobmatb0r,C`S):profile:=profile);
    frob:=Vector(C`S,Eltseq(block));product_cpu+:=Cputime(t);
  end if;
  if accumulate_before_reduce then
    t:=Cputime();
    for j:=1 to C`d do frob[j]:=Coefficient(radix_reduce(R!frob[j],sub`r),0);end for;
    normalization_cpu+:=Cputime(t);
  end if;
  C`substitution:=sub;
  // Retain upstream's one-digit shift and multiplication by p exactly.
  frob:=C`p*(RSpace(C`Sout,C`d)!frob);
  if profile then printf "EFR6_FORM_ACTION substitution=%o products=%o normalization=%o batched_radix=%o\n",
    substitution_cpu,product_cpu,normalization_cpu,accumulate_before_reduce;end if;
  coho_profile_end("v4_form_frobenius_action",timer,profile);
end procedure;

frobenius:=function(w,Q,p,N,r,frobmatb0r)
  C:=efr_frobenius_action_context(Q,p,N,r);
  efr_frobenius_with_context(~C,w,frobmatb0r,~frob);
  return frob;
end function;
