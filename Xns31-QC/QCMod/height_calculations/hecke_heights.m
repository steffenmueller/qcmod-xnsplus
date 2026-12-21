/* Hecke-algebra valued contractions for local heights.

   For a separating self-adjoint operator S on a rank-two module over
   A=Q[a]/f, find a rational basis B=[v,Sv,...,w,Sw,...].  For EVERY supplied
   alternating correspondence Z we certify the polynomial identity

       (Bu)^t Z (Bv) = lambda_Z(u_1*v_2-u_2*v_1 mod f).

   This is a tensor identity over Q, checked on every basis pair. It does
   not infer Hecke provenance from approximate eigenvalues, does not change
   Frobenius primitives, and does not delete boundary or Hodge corrections.
   The algebra-valued product is shared by all correspondences at a point.
*/

AlternativeHeightAlgebraRF:=recformat<degree,polynomial,inverse,weights,Zs,
  certificate,estimated_products,scalar_products,
  inverse_backend,inverse_prime,inverse_precision,inverse_certificate>;

function AlternativeHeightKrylov(S,v,g)
  rows:=[v];
  for j in [2..g] do Append(~rows,rows[#rows]*Transpose(S));end for;
  return Transpose(Matrix(rows));
end function;

// A one-sided exact obstruction, not a reconstruction of the rational
// minimal polynomial. If ell avoids all entry denominators, S is integral
// over Z_(ell), and its monic minimal polynomial over Q has coefficients in
// Z_(ell). Its reduction annihilates S mod ell. Consequently
// deg minpoly(S mod ell) <= deg minpoly(S). A degree > g proves that the
// original degree-g test must fail. A degree <= g proves nothing: all the
// original rational calculations and certificates are still required.
function AlternativeHeightModularDegree(S)
  ell:=NextPrime(2^30);skipped:=0;
  while exists{c:c in Eltseq(S)|Denominator(c) mod ell eq 0} do
    ell:=NextPrime(ell);skipped+:=1;
  end while;
  return Degree(MinimalPolynomial(ChangeRing(S,GF(ell)))),ell,skipped;
end function;

// The reader and writer own atomic persistence and byte-integrity checks.
// Payloads contain independent fields rather than a serialized context record.
// Only a writer with exact readback and a reader with committed-file integrity
// verification may supply these callbacks; the prior proofs are not repeated.
function AlternativeHeightCheckpoint(stage,T,Zs,n,g,f,B,weights,Bi)
  return [* "ALT2_ALGEBRA_CHECKPOINT_V1",stage,T,Zs,n,g,f,B,weights,Bi,true *];
end function;

procedure AlternativeHeightCheckCheckpoint(obj,stage,T,Zs,n,g)
  valid:=false;
  try
    valid:=Type(obj) eq List and #obj eq 11 and
      Type(obj[1]) eq MonStgElt and Type(obj[2]) eq MonStgElt and
      obj[1] eq "ALT2_ALGEBRA_CHECKPOINT_V1" and
      obj[2] eq stage and obj[3] eq T and obj[4] eq Zs and
      BaseRing(obj[3]) cmpeq Rationals() and
      Nrows(obj[3]) eq n and Ncols(obj[3]) eq n and
      Type(obj[4]) eq SeqEnum and #obj[4] eq #Zs and
      &and[BaseRing(Z) cmpeq Rationals() and Nrows(Z) eq n and Ncols(Z) eq n:Z in obj[4]] and
      Type(obj[5]) eq RngIntElt and Type(obj[6]) eq RngIntElt and
      obj[5] eq n and obj[6] eq g and Type(obj[9]) eq List and
      Type(obj[11]) eq BoolElt and obj[11];
    if valid then
      valid:=BaseRing(obj[7]) cmpeq Rationals() and Degree(obj[7]) eq g and
        IsMonic(obj[7]) and Degree(GCD(obj[7],Derivative(obj[7]))) eq 0 and
        BaseRing(obj[8]) cmpeq Rationals() and
        Nrows(obj[8]) eq n and Ncols(obj[8]) eq n and
        #obj[9] eq #Zs and &and[#v eq g and
          &and[Parent(c) cmpeq Rationals():c in v]:v in obj[9]];
    end if;
    if valid then
      valid:=stage eq "preinverse" select obj[10] cmpeq 0 else
        BaseRing(obj[10]) cmpeq Rationals() and
        Nrows(obj[10]) eq n and Ncols(obj[10]) eq n;
    end if;
  catch err
    valid:=false;
  end try;
  if not valid then error "Invalid or mismatched alternative-height checkpoint",stage;end if;
end procedure;

procedure AlternativeHeightCheckInverse(B,Bi)
  // This is exactly B*Bi=I, with only one output column alive at a time.
  n:=Nrows(B);
  assert Ncols(B) eq n and Nrows(Bi) eq n and Ncols(Bi) eq n;
  for j in [1..n] do
    column:=B*Submatrix(Bi,1,j,n,1);
    if not &and[column[i,1] eq (i eq j select 1 else 0):i in [1..n]] then
      error "Alternative-height inverse certificate failed",j;
    end if;
    delete column;
  end for;
end procedure;

/* Exact structured inverse for an already certified height-algebra basis.

   Load after AlternativeHeightCheckInverse.  This helper consumes exactly
   the B,f,Zs,weights fields retained in ALT2_ALGEBRA_CHECKPOINT_V1.  It does
   not modify them and does not change checkpoint formats.

   For each certified tensor, B^t Z B = [0,H;-H^t,0], where H is its moment
   matrix.  If H is nonsingular, B^-1 = [0,-H^-t;H^-1,0] B^t Z.  A full-rank
   reduction at a prime avoiding H's denominators certifies nonsingularity.
   By default the final inverse is certified by the existing streamed
   B*Bi=I checker.  verify:=false returns an explicitly UNVERIFIED candidate
   so the caller can commit its inverse checkpoint before running that same
   mandatory certificate.  No native 2g-by-2g inverse is used on failure.
*/

AlternativeHeightStructuredInverseInfoRF:=recformat<
  dimension,half_dimension,candidates,prime_attempts,denominator_skips,
  selected_kind,selected_index,combination,prime,half_inverse_cpu,
  assembly_cpu,certificate_cpu,verified,total_cpu,total_wall>;

function AlternativeHeightMomentMatrix(f,lambda)
  K:=Rationals();g:=Degree(f);a:=Parent(f).1;
  assert #lambda eq g;
  moments:=[a^j mod f:j in [0..2*g-2]];
  values:=[&+[Coefficient(m,k)*lambda[k+1]:k in [0..g-1]]:m in moments];
  return Matrix(K,g,g,[values[i+j-1]:i,j in [1..g]]);
end function;

function AlternativeHeightFullRankModPrime(H,start_prime,max_prime_trials)
  ell:=NextPrime(start_prime);attempts:=0;skipped:=0;
  for unused in [1..max_prime_trials] do
    attempts+:=1;
    if exists{c:c in Eltseq(H)|Denominator(c) mod ell eq 0} then
      skipped+:=1;
    elif Rank(ChangeRing(H,GF(ell))) eq Nrows(H) then
      return true,ell,attempts,skipped;
    end if;
    ell:=NextPrime(ell);
  end for;
  return false,0,attempts,skipped;
end function;

function AlternativeHeightStructuredInverse(B,f,Zs,weights :
    max_combination_trials:=16,max_prime_trials:=8,start_prime:=2^30,
    profile:=true,verify:=true)
  total_cpu:=Cputime();total_wall:=Realtime();K:=Rationals();
  n:=Nrows(B);g:=n div 2;
  valid:=n eq 2*g and g gt 0 and Ncols(B) eq n and
    BaseRing(B) cmpeq K and BaseRing(Parent(f)) cmpeq K and
    Degree(f) eq g and IsMonic(f) and #Zs gt 0 and #weights eq #Zs and
    max_combination_trials ge 0 and max_prime_trials gt 0 and start_prime ge 2;
  if valid then
    valid:=&and[Nrows(Z) eq n and Ncols(Z) eq n and BaseRing(Z) cmpeq K:Z in Zs]
      and &and[#lambda eq g and &and[Parent(c) cmpeq K:c in lambda]:lambda in weights];
  end if;
  if not valid then error "Invalid structured height inverse input";end if;
  info:=rec<AlternativeHeightStructuredInverseInfoRF|
    dimension:=n,half_dimension:=g,candidates:=0,prime_attempts:=0,
    denominator_skips:=0,selected_kind:="",selected_index:=0,
    combination:=[Integers()|],prime:=0,half_inverse_cpu:=0.0,
    assembly_cpu:=0.0,certificate_cpu:=0.0,verified:=false,total_cpu:=0.0,total_wall:=0.0>;
  found:=false;selected_coefficients:=[Integers()|];
  if profile then
    printf "ALT2_STRUCTURED_INVERSE stage=select event=start dimension=%o half_dimension=%o\n",n,g;
  end if;
  // Only one moment matrix is live at a time.  Test each supplied tensor,
  // followed by a bounded deterministic moment-curve family of combinations.
  // The bounded search may decline a valid basis; it never proves singularity.
  for candidate in [1..#Zs+max_combination_trials] do
    if candidate le #Zs then
      coefficients:=[Integers()|i eq candidate select 1 else 0:i in [1..#Zs]];
      lambda:=weights[candidate];
    else
      t:=candidate-#Zs;
      coefficients:=[t^(i-1):i in [1..#Zs]];
      lambda:=[&+[coefficients[i]*weights[i][j]:i in [1..#Zs]]:j in [1..g]];
    end if;
    H:=AlternativeHeightMomentMatrix(f,lambda);
    good,ell,attempts,skipped:=AlternativeHeightFullRankModPrime(H,start_prime,max_prime_trials);
    info`candidates+:=1;info`prime_attempts+:=attempts;info`denominator_skips+:=skipped;
    if good then
      found:=true;selected_coefficients:=coefficients;info`prime:=ell;
      info`selected_kind:=candidate le #Zs select "individual" else "combination";
      info`selected_index:=candidate le #Zs select candidate else candidate-#Zs;
      info`combination:=coefficients;
      break;
    end if;
    delete H;
  end for;
  if not found then
    info`total_cpu:=Cputime(total_cpu);info`total_wall:=Realtime()-total_wall;
    if profile then
      printf "ALT2_STRUCTURED_INVERSE stage=select event=end accepted=false candidates=%o prime_attempts=%o\n",
        info`candidates,info`prime_attempts;
    end if;
    return false,0,"no certified nondegenerate tensor in bounded search",info;
  end if;
  if profile then
    printf "ALT2_STRUCTURED_INVERSE stage=select event=end accepted=true kind=%o index=%o prime=%o candidates=%o\n",
      info`selected_kind,info`selected_index,info`prime,info`candidates;
  end if;
  if info`selected_kind eq "individual" then
    Z:=Zs[info`selected_index];
  else
    Z:=&+[selected_coefficients[i]*Zs[i]:i in [1..#Zs]];
  end if;
  tick:=Cputime();
  if profile then print "ALT2_STRUCTURED_INVERSE stage=half_inverse event=start";end if;
  Hi:=H^-1;
  info`half_inverse_cpu:=Cputime(tick);delete H;
  if profile then
    printf "ALT2_STRUCTURED_INVERSE stage=half_inverse event=end cpu=%o\n",info`half_inverse_cpu;
  end if;
  tick:=Cputime();Bi:=ZeroMatrix(K,n,n);
  // Form G^-1 B^t Z row by row.  This avoids simultaneously allocating the
  // full 2g-by-2g G^-1 and B^t Z, and retains only one transposed half of B.
  if profile then print "ALT2_STRUCTURED_INVERSE stage=assemble event=start";end if;
  Bt_half:=Transpose(Submatrix(B,1,g+1,n,g));
  for i in [1..g] do
    row:=Matrix(K,1,g,[-Hi[j,i]:j in [1..g]])*Bt_half;
    row:=row*Z;
    for j in [1..n] do Bi[i,j]:=row[1,j];end for;
    delete row;
  end for;
  delete Bt_half;
  Bt_half:=Transpose(Submatrix(B,1,1,n,g));
  for i in [1..g] do
    row:=Matrix(K,1,g,[Hi[i,j]:j in [1..g]])*Bt_half;
    row:=row*Z;
    for j in [1..n] do Bi[g+i,j]:=row[1,j];end for;
    delete row;
  end for;
  delete Bt_half;delete Hi;delete Z;
  info`assembly_cpu:=Cputime(tick);
  if profile then
    printf "ALT2_STRUCTURED_INVERSE stage=assemble event=end cpu=%o\n",info`assembly_cpu;
  end if;
  if verify then
    if profile then print "ALT2_STRUCTURED_INVERSE stage=certificate event=start";end if;
    tick:=Cputime();
    AlternativeHeightCheckInverse(B,Bi);
    info`certificate_cpu:=Cputime(tick);info`verified:=true;
    if profile then
      printf "ALT2_STRUCTURED_INVERSE stage=certificate event=end cpu=%o exact=true\n",info`certificate_cpu;
    end if;
  elif profile then
    print "ALT2_STRUCTURED_INVERSE stage=certificate event=deferred exact=false caller_certificate_required=true";
  end if;
  info`total_cpu:=Cputime(total_cpu);info`total_wall:=Realtime()-total_wall;
  return true,Bi,verify select "certified structured inverse" else
    "structured inverse awaiting certificate",info;
end function;

/* A bounded, certified inverse for the integral-unit case.

   This is deliberately a separate certificate from the exact-Q inverse.
   It proves identities modulo p^M, not identities over Q.  Consumers must
   check their coefficient modulus/error budget before using the proxy.
   Newton iteration and all certificates use finite residue rings.
*/

function ALT2PadicIntegral(q,p)
  return q eq 0 or Valuation(q,p) ge 0;
end function;

function ALT2PadicReduce(q,R)
  return (R!Numerator(q))/(R!Denominator(q));
end function;

function ALT2PadicReduceMatrix(A,R)
  return Matrix(R,Nrows(A),Ncols(A),[ALT2PadicReduce(q,R):q in Eltseq(A)]);
end function;

function ALT2PadicInputReason(B,f,weights,Zs,p,M,max_precision : integral:=true)
  if Type(p) ne RngIntElt then return "prime";end if;
  if p lt 2 or not IsPrime(p) then return "prime";end if;
  if Type(M) ne RngIntElt then return "precision";end if;
  if M lt 1 or M gt max_precision then return "precision";end if;
  try
    n:=Nrows(B);g:=Degree(f);
    if BaseRing(B) cmpeq Rationals() and Ncols(B) eq n and
        n eq 2*g and g gt 0 and BaseRing(Parent(f)) cmpeq Rationals() and
        IsMonic(f) and #weights eq #Zs and #Zs gt 0 then
      valid:=&and[#w eq g and &and[Type(q) eq FldRatElt:q in w]:w in weights]
        and &and[BaseRing(Z) cmpeq Rationals() and
          Nrows(Z) eq n and Ncols(Z) eq n:Z in Zs];
    else valid:=false;end if;
    if not valid then return "dimensions_or_exact_input_types";end if;
    if integral then
      if not &and[ALT2PadicIntegral(q,p):q in Eltseq(B)] then return "nonintegral_basis";end if;
      if not &and[ALT2PadicIntegral(q,p):q in Coefficients(f)] then return "nonintegral_polynomial";end if;
      if not &and[&and[ALT2PadicIntegral(q,p):q in w]:w in weights] then return "nonintegral_weights";end if;
      if not &and[&and[ALT2PadicIntegral(q,p):q in Eltseq(Z)]:Z in Zs] then return "nonintegral_correspondence";end if;
    end if;
  catch err
    return "dimensions_or_exact_input_types";
  end try;
  return "";
end function;

function ALT2PadicScale(values,p)
  return Maximum([0] cat [Valuation(Denominator(q),p):q in values]);
end function;

function ALT2PadicScaledReduce(q,scale,p,R)
  den:=Denominator(q);s:=Valuation(den,p);
  assert scale ge s;
  return (R!Numerator(q))*(R!p)^(scale-s)/(R!(den div p^s));
end function;

function ALT2PadicScaledMatrix(A,scale,p,R)
  return Matrix(R,Nrows(A),Ncols(A),[ALT2PadicScaledReduce(q,scale,p,R):q in Eltseq(A)]);
end function;

function ALT2PadicScaledTensors(f,weights,p,R)
  // Represent a^k mod f after multiplying by p^(k*sf).
  // This recurrence never forms the large exact rational moment matrices.
  g:=Degree(f);sf:=ALT2PadicScale(Coefficients(f),p);
  sw:=ALT2PadicScale(&cat[Eltseq(w):w in weights],p);
  sG:=sw+(2*g-2)*sf;
  fc:=[ALT2PadicScaledReduce(Coefficient(f,j),sf,p,R):j in [0..g-1]];
  moments:=[[R|i eq 1 select 1 else 0:i in [1..g]]];
  for k in [1..2*g-2] do
    prev:=moments[#moments];next:=[R|0] cat prev[1..g-1];
    next:=[(R!p)^sf*next[i]-prev[g]*fc[i]:i in [1..g]];
    Append(~moments,next);
  end for;
  tensors:=[];
  for w in weights do
    wc:=[ALT2PadicScaledReduce(q,sw,p,R):q in w];H:=ZeroMatrix(R,g,g);
    for i,j in [1..g] do
      k:=i+j-2;
      H[i,j]:=(R!p)^((2*g-2-k)*sf)*&+[moments[k+1][l]*wc[l]:l in [1..g]];
    end for;
    Append(~tensors,BlockMatrix(2,2,[ZeroMatrix(R,g,g),H,-Transpose(H),ZeroMatrix(R,g,g)]));
  end for;
  return tensors,sG;
end function;

function ALT2PadicGeneralVerify(B,f,weights,Zs,X,certificate,max_precision)
  p:=certificate[2];M:=certificate[3];
  reason:=ALT2PadicInputReason(B,f,weights,Zs,p,M,max_precision:integral:=false);
  if #reason gt 0 then return false,reason;end if;
  n:=Nrows(B);g:=Degree(f);
  if certificate[4] ne n or certificate[5] ne g or certificate[6] ne #Zs then
    return false,"certificate_dimensions";
  end if;
  if BaseRing(X) cmpne Rationals() or Nrows(X) ne n or Ncols(X) ne n then
    return false,"proxy_dimensions_or_type";
  end if;
  if not &and[q ge 0 and q lt p^max_precision and
      Denominator(q) eq p^Valuation(Denominator(q),p):q in Eltseq(X)] then
    return false,"proxy_not_bounded_p_power_rational";
  end if;
  sB:=ALT2PadicScale(Eltseq(B),p);sX:=ALT2PadicScale(Eltseq(X),p);
  // BX=I+O(p^(M+sX)) implies X-B^-1=O(p^M):
  // B^-1 = X*(BX)^-1 and X is p^(-sX)-integral.
  residual_precision:=M+sX;
  width:=residual_precision+sB+sX;
  if width gt max_precision then return false,"residual_precision_budget";end if;
  R:=Integers(p^width);BR:=ALT2PadicScaledMatrix(B,sB,p,R);
  XR:=ALT2PadicScaledMatrix(X,sX,p,R);
  scaled_identity:=(R!p)^(sB+sX)*IdentityMatrix(R,n);
  if BR*XR ne scaled_identity or XR*BR ne scaled_identity then
    return false,"inverse_residual";
  end if;
  sf:=ALT2PadicScale(Coefficients(f),p);
  sw:=ALT2PadicScale(&cat[Eltseq(w):w in weights],p);
  sG:=sw+(2*g-2)*sf;
  sZ:=ALT2PadicScale(&cat[Eltseq(Z):Z in Zs],p);
  scale:=Max(2*sX+sG,sZ);width:=M+scale;
  if width gt max_precision then return false,"tensor_precision_budget";end if;
  R:=Integers(p^width);XR:=ALT2PadicScaledMatrix(X,sX,p,R);
  tensors,checked_scale:=ALT2PadicScaledTensors(f,weights,p,R);
  assert checked_scale eq sG;
  for k in [1..#Zs] do
    left:=(R!p)^(scale-2*sX-sG)*Transpose(XR)*tensors[k]*XR;
    right:=(R!p)^(scale-sZ)*ALT2PadicScaledMatrix(Zs[k],sZ,p,R);
    if left ne right then return false,Sprintf("tensor_residual_%o",k);end if;
  end for;
  return true,"certified_mod_prime_power";
end function;

function ALT2PadicTensorMatrices(f,weights,R)
  g:=Degree(f);PR<a>:=PolynomialRing(R);
  fr:=PR![ALT2PadicReduce(q,R):q in Coefficients(f)];
  moments:=[PR!1];
  for j in [1..2*g-2] do Append(~moments,(a*moments[#moments]) mod fr);end for;
  tensors:=[];
  for w in weights do
    wr:=[ALT2PadicReduce(q,R):q in w];H:=ZeroMatrix(R,g,g);
    for i,j in [1..g] do
      H[i,j]:=&+[Coefficient(moments[i+j-1],k)*wr[k+1]:k in [0..g-1]];
    end for;
    Append(~tensors,BlockMatrix(2,2,[ZeroMatrix(R,g,g),H,-Transpose(H),ZeroMatrix(R,g,g)]));
  end for;
  return tensors;
end function;

function AlternativeHeightPadicVerify(B,f,weights,Zs,X,certificate : max_precision:=4096)
  // Recompute the mathematical checks. A metadata tag is not a proof.
  try
    metadata:=Type(certificate) eq List and #certificate eq 7 and
      certificate[1] eq "ALT2_PADIC_INVERSE_V1" and
      certificate[7] in {"integral_unit_residual_and_all_tensors",
        "general_residual_and_all_tensors"};
    if not metadata then return false,"certificate_schema";end if;
    if certificate[7] eq "general_residual_and_all_tensors" then
      return ALT2PadicGeneralVerify(B,f,weights,Zs,X,certificate,max_precision);
    end if;
    p:=certificate[2];M:=certificate[3];
    reason:=ALT2PadicInputReason(B,f,weights,Zs,p,M,max_precision);
    if #reason gt 0 then return false,reason;end if;
    n:=Nrows(B);g:=Degree(f);
    if certificate[4] ne n or certificate[5] ne g or certificate[6] ne #Zs then
      return false,"certificate_dimensions";
    end if;
    if BaseRing(X) cmpne Rationals() or Nrows(X) ne n or Ncols(X) ne n then
      return false,"proxy_dimensions_or_type";
    end if;
    modulus:=p^M;
    if not &and[Denominator(q) eq 1 and q ge 0 and q lt modulus:q in Eltseq(X)] then
      return false,"proxy_not_bounded_integral";
    end if;
    R:=Integers(modulus);BR:=ALT2PadicReduceMatrix(B,R);XR:=ChangeRing(X,R);
    I:=IdentityMatrix(R,n);
    if BR*XR ne I or XR*BR ne I then return false,"inverse_residual";end if;
    tensors:=ALT2PadicTensorMatrices(f,weights,R);
    for k in [1..#Zs] do
      if Transpose(XR)*tensors[k]*XR ne ALT2PadicReduceMatrix(Zs[k],R) then
        return false,Sprintf("tensor_residual_%o",k);
      end if;
    end for;
  catch err
    return false,"certificate_exception";
  end try;
  return true,"certified_mod_prime_power";
end function;

function ALT2PadicGeneralInverse(B,f,weights,Zs,p,target_precision,max_precision,profile)
  reason:=ALT2PadicInputReason(B,f,weights,Zs,p,target_precision,max_precision:integral:=false);
  if #reason gt 0 then return false,0,[* *],reason;end if;
  n:=Nrows(B);g:=Degree(f);working:=Min(max_precision,target_precision+16);
  certificate:=[*"ALT2_PADIC_INVERSE_V1",p,target_precision,n,g,#Zs,
    "general_residual_and_all_tensors"*];
  last_reason:="inverse_not_certified";
  while true do
    if profile then printf "ALT2_PADIC_GENERAL working_precision=%o target=%o dimension=%o\n",working,target_precision,n;end if;
    try
      K:=pAdicField(p,working);BK:=ChangeRing(B,K);XK:=BK^-1;
      values:=[Rationals()|];
      for x in Eltseq(XK) do
        if IsZero(x) then Append(~values,0);
        else
          v:=Integers()!Valuation(x);
          // The unit lift preserves all available relative digits.
          Append(~values,p^v*(Rationals()!(x/p^v)));
        end if;
      end for;
      sx:=ALT2PadicScale(values,p);
      available:=Integers()!Min([working] cat [AbsolutePrecision(x):x in Eltseq(XK)]);
      if available+sx gt 0 and available ge target_precision then
        R:=Integers(p^(available+sx));
        X:=Matrix(Rationals(),n,n,[Integers()!ALT2PadicScaledReduce(q,sx,p,R)/p^sx:q in values]);
        ok,last_reason:=AlternativeHeightPadicVerify(B,f,weights,Zs,X,certificate:max_precision:=max_precision);
        if ok then return true,X,certificate,last_reason;end if;
      else last_reason:="insufficient_candidate_precision";
      end if;
    catch err
      last_reason:="padic_inversion_failed";
    end try;
    if working eq max_precision then break;end if;
    working:=Min(max_precision,2*working);
  end while;
  return false,0,[* *],"precision_limit_" cat last_reason;
end function;

function AlternativeHeightPadicInverse(B,f,weights,Zs,p,target_precision : max_precision:=4096,profile:=false,allow_nonunit:=true)
  reason:=ALT2PadicInputReason(B,f,weights,Zs,p,target_precision,max_precision);
  if #reason gt 0 then
    if allow_nonunit then return ALT2PadicGeneralInverse(B,f,weights,Zs,p,target_precision,max_precision,profile);end if;
    return false,0,[* *],reason;
  end if;
  n:=Nrows(B);g:=Degree(f);Fp:=GF(p);Bmodp:=ALT2PadicReduceMatrix(B,Fp);
  if Rank(Bmodp) ne n then
    if allow_nonunit then return ALT2PadicGeneralInverse(B,f,weights,Zs,p,target_precision,max_precision,profile);end if;
    return false,0,[* *],"basis_not_invertible_mod_p";
  end if;
  Xp:=Bmodp^-1;Xi:=Matrix(Integers(),n,n,[Integers()!c:c in Eltseq(Xp)]);
  precision:=1;
  while precision lt target_precision do
    precision:=Min(2*precision,target_precision);R:=Integers(p^precision);
    BR:=ALT2PadicReduceMatrix(B,R);XR:=ChangeRing(Xi,R);
    // If BX=I mod p^e, this has BX'=I mod p^(2e).
    XR:=XR*(2*IdentityMatrix(R,n)-BR*XR);
    Xi:=Matrix(Integers(),n,n,[Integers()!c:c in Eltseq(XR)]);
    if profile then printf "ALT2_PADIC_INVERSE precision=%o dimension=%o\n",precision,n;end if;
  end while;
  X:=ChangeRing(Xi,Rationals());
  certificate:=[*"ALT2_PADIC_INVERSE_V1",p,target_precision,n,g,#Zs,
    "integral_unit_residual_and_all_tensors"*];
  ok,reason:=AlternativeHeightPadicVerify(B,f,weights,Zs,X,certificate:max_precision:=max_precision);
  if not ok then return false,0,[* *],reason;end if;
  return true,X,certificate,reason;
end function;

// Finite inverse contexts have a separately verified tensor congruence.  The
// legacy certificate remains the certificate for the saved algebra tensors;
// it never makes a finite inverse an exact rational inverse.
function AlternativeHeightIsPadic(C)
  return assigned C`inverse_backend and C`inverse_backend eq "padic";
end function;

function AlternativeHeightResidueAllowed(C,p,exponent)
  if not AlternativeHeightIsPadic(C) then return true;end if;
  return C`inverse_prime eq p and exponent ge 1 and
    C`inverse_precision ge exponent and assigned C`inverse_certificate;
end function;

function AlternativeHeightRingAllowed(C,R)
  if not AlternativeHeightIsPadic(C) then return true;end if;
  modulus:=Characteristic(R);
  return modulus gt 1 and (C`inverse_prime^C`inverse_precision) mod modulus eq 0;
end function;

function AlternativeHeightInverseMethod()
  method:=GetEnv("QCMOD_C17_INVERSE_METHOD");
  if method eq "" then method:="structured";end if;
  if not method in {"structured","padic","native"} then
    error "QCMOD_C17_INVERSE_METHOD must be structured, padic, or native";
  end if;
  return method;
end function;


// An inverse error budget is separate from the upstream QC precision.
// Explicit caller policy takes precedence over environment defaults. Every
// consumer must still enforce the existing coefficient/support guards.
function AlternativeHeightInversePrecision(required_floor : requested_precision:=0)
  if Type(required_floor) ne RngIntElt or required_floor lt 1 or required_floor gt 4096 then
    error "Invalid required inverse precision floor (expected integer 1..4096)";
  end if;
  if Type(requested_precision) ne RngIntElt then
    error "Requested inverse precision must be an integer";
  end if;
  selected:=requested_precision;
  if selected eq 0 then
    value:=GetEnv("QCMOD_C17_INVERSE_DIGITS");
    if value eq "" then
      selected:=required_floor;
    else
      if not &and[value[i] in ["0","1","2","3","4","5","6","7","8","9"]:
          i in [1..#value]] then
        error "QCMOD_C17_INVERSE_DIGITS must contain decimal integer digits only";
      end if;
      selected:=StringToInteger(value);
    end if;
  end if;
  if selected lt required_floor or selected gt 4096 then
    error Sprintf("Inverse precision must be at least the required floor %o and at most 4096; requested %o",
      required_floor,selected);
  end if;
  return selected;
end function;


function AlternativeHeightCheckPadicCheckpoint(obj,T,Zs,n,g,p,M)
  assert Type(obj) eq List and #obj eq 11;
  assert obj[1] eq "ALT3_PADIC_ALGEBRA_CHECKPOINT_V1";
  assert Type(obj[11]) eq BoolElt and obj[11];
  // Reuse the exact preinverse identity/shape validator, never the exact
  // inverse validator: obj[9] is a bounded proxy with its own certificate.
  pre:=[*"ALT2_ALGEBRA_CHECKPOINT_V1","preinverse",obj[2],obj[3],obj[4],
    obj[5],obj[6],obj[7],obj[8],0,true*];
  AlternativeHeightCheckCheckpoint(pre,"preinverse",T,Zs,n,g);delete pre;
  cert:=obj[10];
  assert Type(cert) eq List and #cert eq 7 and cert[2] eq p and cert[3] eq M;
  verified,reason:=AlternativeHeightPadicVerify(obj[7],obj[6],obj[8],Zs,obj[9],cert);
  if not verified then error "Invalid finite inverse checkpoint: " cat reason;end if;
  return obj[6],obj[7],obj[8],obj[9],cert;
end function;

// Extra setup checkpoints are optional: callers with the original two
// callbacks retain the original checkpoint interface. The third callback
// returns the verified SHA256 of a committed stage file. Dependencies bind
// exact T/Z/f/B without repeating the large B in every tensor checkpoint.
function AlternativeHeightSetupHash(value)
  return Type(value) eq MonStgElt and #value eq 64;
end function;

function AlternativeHeightCheckMinpolyStage(obj,T,Zs,n,g)
  valid:=false;
  try
    valid:=Type(obj) eq List and #obj eq 7 and
      obj[1] eq "ALT4_HEIGHT_MINPOLY_V2" and obj[2] eq T and obj[3] eq Zs and
      obj[4] eq n and obj[5] eq g and Type(obj[7]) eq BoolElt and obj[7];
    if valid then
      valid:=BaseRing(obj[6]) cmpeq Rationals() and IsMonic(obj[6]) and
        Degree(obj[6]) eq g and Degree(GCD(obj[6],Derivative(obj[6]))) eq 0;
    end if;
  catch err
    valid:=false;
  end try;
  if not valid then error "Invalid or mismatched height minimal-polynomial stage";end if;
  return obj[6];
end function;

function AlternativeHeightCheckCyclicStage(obj,parent_id,n,g)
  valid:=false;
  try
    valid:=Type(obj) eq List and #obj eq 7 and
      obj[1] eq "ALT4_HEIGHT_CYCLIC_V2" and AlternativeHeightSetupHash(parent_id) and
      obj[2] eq parent_id and obj[3] eq n and obj[4] eq g and
      Type(obj[7]) eq BoolElt and obj[7] and
      BaseRing(obj[5]) cmpeq Rationals() and Nrows(obj[5]) eq n and Ncols(obj[5]) eq n and
      Type(obj[6]) eq List and #obj[6] eq 4;
    if valid then
      witness:=obj[6];
      valid:=witness[1] in {"modular","exact"} and
        &and[Type(witness[i]) eq RngIntElt:i in [2..4]] and
        &and[witness[i] ge 1 and witness[i] le n+2:i in [3..4]];
      if valid and witness[1] eq "modular" then
        ell:=witness[2];valid:=IsPrime(ell) and
          &and[Denominator(c) mod ell ne 0:c in Eltseq(obj[5])];
        if valid then valid:=Rank(ChangeRing(obj[5],GF(ell))) eq n;end if;
      elif valid then
        // This fallback is rare. Recheck its exact rank because it has no
        // finite-field full-rank witness; never treat failure as success.
        valid:=witness[2] eq 0 and Rank(obj[5]) eq n;
      end if;
    end if;
  catch err
    valid:=false;
  end try;
  if not valid then error "Invalid or mismatched height cyclic-basis stage";end if;
  return obj[5],obj[6];
end function;

function AlternativeHeightCheckTensorStage(obj,parent_id,n,g,index)
  valid:=false;
  try
    valid:=Type(obj) eq List and #obj eq 7 and
      obj[1] eq "ALT4_HEIGHT_TENSOR_V2" and AlternativeHeightSetupHash(parent_id) and
      obj[2] eq parent_id and obj[3] eq n and obj[4] eq g and obj[5] eq index and
      Type(obj[6]) eq SeqEnum and #obj[6] eq g and
      &and[Parent(c) cmpeq Rationals():c in obj[6]] and
      Type(obj[7]) eq BoolElt and obj[7];
  catch err
    valid:=false;
  end try;
  if not valid then error "Invalid or mismatched height tensor stage",index;end if;
  return obj[6];
end function;

function AlternativeHeightCyclicCandidates(K,n)
  V:=VectorSpace(K,n);candidates:=[V.i:i in [1..n]];
  Append(~candidates,V![1:i in [1..n]]);
  Append(~candidates,V![i:i in [1..n]]);
  return candidates;
end function;

function AlternativeHeightModularCyclicBasis(S,g : first_prime:=1073741827,max_prime_trials:=4)
  K:=Rationals();n:=Nrows(S);assert BaseRing(S) cmpeq K and n eq 2*g;
  assert IsPrime(first_prime) and max_prime_trials ge 0;
  ell:=first_prime;skipped:=0;
  for trial in [1..max_prime_trials] do
    if exists{c:c in Eltseq(S)|Denominator(c) mod ell eq 0} then
      skipped+:=1;ell:=NextPrime(ell);continue;
    end if;
    F:=GF(ell);Sm:=ChangeRing(S,F);candidates:=AlternativeHeightCyclicCandidates(F,n);
    chains:=AssociativeArray(Integers());found:=false;
    for i in [1..#candidates] do
      if not IsDefined(chains,i) then chains[i]:=AlternativeHeightKrylov(Sm,candidates[i],g);end if;
      B1:=chains[i];if Rank(B1) ne g then continue;end if;
      for j in [1..#candidates] do
        if not IsDefined(chains,j) then chains[j]:=AlternativeHeightKrylov(Sm,candidates[j],g);end if;
        Bm:=HorizontalJoin(B1,chains[j]);
        if Rank(Bm) eq n then pair:=<i,j>;found:=true;break;end if;
      end for;
      if found then break;end if;
    end for;
    if found then
      rational_candidates:=AlternativeHeightCyclicCandidates(K,n);
      B:=HorizontalJoin(AlternativeHeightKrylov(S,rational_candidates[pair[1]],g),
                       AlternativeHeightKrylov(S,rational_candidates[pair[2]],g));
      assert ChangeRing(B,F) eq Bm and Rank(Bm) eq n;
      printf "ALT4_CYCLIC_SEARCH method=modular prime=%o trials=%o skipped_denominator_primes=%o candidates=%o rational_chains=2\n",
        ell,trial,skipped,pair;
      return true,B,[*"modular",ell,pair[1],pair[2]*];
    end if;
    ell:=NextPrime(ell);
  end for;
  // Modular failure is not a rational rank obstruction. Preserve the
  // original exact bounded candidate search as a deterministic fallback.
  print "ALT4_CYCLIC_SEARCH method=exact_fallback reason=bounded_modular_search_failed";
  candidates:=AlternativeHeightCyclicCandidates(K,n);
  for i in [1..#candidates] do
    B1:=AlternativeHeightKrylov(S,candidates[i],g);
    if Rank(B1) ne g then continue;end if;
    for j in [1..#candidates] do
      B:=HorizontalJoin(B1,AlternativeHeightKrylov(S,candidates[j],g));
      if Rank(B) eq n then return true,B,[*"exact",0,i,j*];end if;
    end for;
  end for;
  return false,ZeroMatrix(K,n,n),[* *];
end function;

// Keep large temporary tensors inside this scope, so resumed/incremental
// setup never retains a previous G/H/expected while beginning inversion.
function AlternativeHeightExactTensor(B,f,moments,Z,n,g)
  K:=Rationals();
  if Nrows(Z) ne n or Ncols(Z) ne n then return false,[],"correspondence dimension";end if;
  G:=Transpose(B)*ChangeRing(Z,K)*B;
  if Transpose(G) ne -G then return false,[],"nonalternating correspondence";end if;
  lambda:=[G[1,g+j]:j in [1..g]];H:=ZeroMatrix(K,g,g);
  for i,j in [1..g] do
    H[i,j]:=&+[Coefficient(moments[i+j-1],k)*lambda[k+1]:k in [0..g-1]];
  end for;
  expected:=BlockMatrix(2,2,[ZeroMatrix(K,g,g),H,-Transpose(H),ZeroMatrix(K,g,g)]);
  if G ne expected then return false,[],"exact balanced-tensor certificate failed";end if;
  return true,lambda,"certified";
end function;

function AlternativeHeightAlgebra(T,Zs : mode:="auto",amortized_count:=0,
    checkpoints:=[* *],inverse_method:="structured",inverse_prime:=0,inverse_precision:=0)
  if mode eq "scalar" then return false,0,"scalar requested";end if;
  assert mode in {"auto","algebra"};
  assert inverse_method in {"structured","padic","native"};
  if inverse_method eq "padic" then
    assert IsPrime(inverse_prime) and inverse_precision ge 1 and inverse_precision le 4096;
  end if;
  n:=Nrows(T);g:=n div 2;K:=Rationals();
  if n ne 2*g or g eq 0 or #Zs eq 0 then return false,0,"invalid dimensions";end if;
  // Two padded Karatsuba products. Auto avoids predictably unprofitable
  // small families; this is an operation-count guard, not a speed promise.
  padded:=1;products:=2;
  while padded lt g do padded*:=2;products*:=3;end while;
  // Auxiliary fitting correspondences do not need all disks. Their presence
  // must not spuriously make an expensive all-disk family appear profitable.
  reuse_count:=amortized_count eq 0 select #Zs else Min(#Zs,amortized_count);
  if mode eq "auto" and products ge 2*g*reuse_count then
    return false,0,"too few correspondences to amortize algebra product";
  end if;
  assert #checkpoints in {0,2,3};
  resumed:=false;resume_stage:="";
  if #checkpoints ge 2 then
    Tidentity:=ChangeRing(T,K);
    Zidentity:=[ChangeRing(Z,K):Z in Zs];
    reader:=checkpoints[1];writer:=checkpoints[2];
    if inverse_method eq "padic" then
      answer:=reader("padic_complete");
      if answer[1] then
        f,B,weights,Bi,inverse_cert:=AlternativeHeightCheckPadicCheckpoint(
          answer[2],Tidentity,Zidentity,n,g,inverse_prime,inverse_precision);
        delete answer;
        print "ALT3_PADIC_CHECKPOINT stage=complete event=restored";
        return true,rec<AlternativeHeightAlgebraRF|degree:=g,polynomial:=f,
          inverse:=Bi,weights:=weights,Zs:=Zs,certificate:=true,
          inverse_backend:="padic",inverse_prime:=inverse_prime,
          inverse_precision:=inverse_precision,inverse_certificate:=inverse_cert,
          estimated_products:=products,scalar_products:=2*g*#Zs>,"certified finite p-adic";
      end if;
      stages:=["preinverse","complete","inverse"];
    else
      stages:=["complete","inverse","preinverse"];
    end if;
    for stage in stages do
      answer:=reader(stage);
      if answer[1] then
        obj:=answer[2];
        AlternativeHeightCheckCheckpoint(obj,stage,Tidentity,Zidentity,n,g);
        f:=obj[7];B:=obj[8];weights:=obj[9];
        if stage ne "preinverse" and inverse_method ne "padic" then Bi:=obj[10];end if;
        delete obj;delete answer;
        resumed:=true;resume_stage:=stage;
        printf "ALT2_ALGEBRA_CHECKPOINT stage=%o event=restored\n",stage;
        break;
      end if;
    end for;
  end if;
  if not resumed then
    S:=Transpose(ChangeRing(T,K));early_checkpoints:=#checkpoints eq 3;
    minpoly_restored:=false;cyclic_restored:=false;weights:=[* *];
    minpoly_id:="";cyclic_id:="";ell:=NextPrime(2^30);
    if early_checkpoints then
      stage_identity:=checkpoints[3];
      minpoly_answer:=reader("setup_minpoly_v2");
      cyclic_answer:=reader("setup_cyclic_v2");
      if cyclic_answer[1] and not minpoly_answer[1] then
        error "Height cyclic stage is present without its minimal-polynomial parent";
      end if;
      if minpoly_answer[1] then
        f:=AlternativeHeightCheckMinpolyStage(minpoly_answer[2],Tidentity,Zidentity,n,g);
        minpoly_id:=stage_identity("setup_minpoly_v2");assert AlternativeHeightSetupHash(minpoly_id);
        minpoly_restored:=true;
        print "ALT4_ALGEBRA_CHECKPOINT stage=minpoly event=restored";
      end if;
      if cyclic_answer[1] then
        B,cyclic_witness:=AlternativeHeightCheckCyclicStage(cyclic_answer[2],minpoly_id,n,g);
        cyclic_id:=stage_identity("setup_cyclic_v2");assert AlternativeHeightSetupHash(cyclic_id);
        cyclic_restored:=true;
        print "ALT4_ALGEBRA_CHECKPOINT stage=cyclic event=restored";
      end if;
      delete minpoly_answer;delete cyclic_answer;
      missing_tensor:=false;
      for index in [1..#Zs] do
        answer:=reader(Sprintf("setup_tensor_v2_%o",index));
        if answer[1] then
          if not cyclic_restored or missing_tensor then
            error "Height tensor stages have a missing parent or noncontiguous prefix",index;
          end if;
          lambda:=AlternativeHeightCheckTensorStage(answer[2],cyclic_id,n,g,index);
          Append(~weights,lambda);
        else
          missing_tensor:=true;
        end if;
        delete answer;
      end for;
      if #weights gt 0 then printf "ALT4_ALGEBRA_CHECKPOINT stage=tensors event=restored count=%o\n",#weights;end if;
    end if;
    if not minpoly_restored then
      tc:=Cputime();tw:=Realtime();
      printf "ALT2_ALGEBRA_STAGE stage=modular_degree event=start dimension=%o target_degree=%o\n",n,g;
      modular_degree,ell,skipped:=AlternativeHeightModularDegree(S);
      printf "ALT2_ALGEBRA_STAGE stage=modular_degree event=end cpu=%o wall=%o prime=%o skipped_primes=%o degree=%o\n",
        Cputime(tc),Realtime()-tw,ell,skipped,modular_degree;
      if modular_degree gt g then
        print "ALT2_ALGEBRA_PREFILTER rejected=true reason=certified_degree_exceeds_genus";
        return false,0,"operator is not a degree-g etale generator";
      end if;
      print "ALT2_ALGEBRA_PREFILTER rejected=false exact_checks_required=true";
      tc:=Cputime();tw:=Realtime();
      print "ALT2_ALGEBRA_STAGE stage=rational_minpoly event=start";
      f:=MinimalPolynomial(S);
      printf "ALT2_ALGEBRA_STAGE stage=rational_minpoly event=end cpu=%o wall=%o degree=%o\n",
        Cputime(tc),Realtime()-tw,Degree(f);
      if Degree(f) ne g or Degree(GCD(f,Derivative(f))) ne 0 then
        return false,0,"operator is not a degree-g etale generator";
      end if;
      if early_checkpoints then
        assert writer("setup_minpoly_v2",[*"ALT4_HEIGHT_MINPOLY_V2",Tidentity,Zidentity,n,g,f,true*]);
        minpoly_id:=stage_identity("setup_minpoly_v2");assert AlternativeHeightSetupHash(minpoly_id);
        print "ALT4_ALGEBRA_CHECKPOINT stage=minpoly event=saved";
      end if;
    end if;
    if not cyclic_restored then
      tc:=Cputime();tw:=Realtime();
      print "ALT2_ALGEBRA_STAGE stage=cyclic_basis event=start";
      found,B,cyclic_witness:=AlternativeHeightModularCyclicBasis(S,g:first_prime:=ell);
      printf "ALT2_ALGEBRA_STAGE stage=cyclic_basis event=end cpu=%o wall=%o found=%o\n",
        Cputime(tc),Realtime()-tw,found;
      if not found then return false,0,"no bounded-search rank-two cyclic basis";end if;
      if early_checkpoints then
        assert writer("setup_cyclic_v2",[*"ALT4_HEIGHT_CYCLIC_V2",minpoly_id,n,g,B,cyclic_witness,true*]);
        cyclic_id:=stage_identity("setup_cyclic_v2");assert AlternativeHeightSetupHash(cyclic_id);
        print "ALT4_ALGEBRA_CHECKPOINT stage=cyclic event=saved";
      end if;
    end if;
    tc:=Cputime();tw:=Realtime();
    printf "ALT2_ALGEBRA_STAGE stage=tensor_certificates event=start count=%o restored=%o\n",#Zs,#weights;
    P:=Parent(f);a:=P.1;moments:=[a^j mod f:j in [0..2*g-2]];
    for index in [#weights+1..#Zs] do
      tensor_ok,lambda,tensor_reason:=AlternativeHeightExactTensor(B,f,moments,Zs[index],n,g);
      if not tensor_ok then return false,0,tensor_reason;end if;
      Append(~weights,lambda);
      if early_checkpoints then
        assert writer(Sprintf("setup_tensor_v2_%o",index),
          [*"ALT4_HEIGHT_TENSOR_V2",cyclic_id,n,g,index,lambda,true*]);
        printf "ALT4_ALGEBRA_CHECKPOINT stage=tensor event=saved index=%o count=%o\n",index,#Zs;
      end if;
    end for;
    printf "ALT2_ALGEBRA_STAGE stage=tensor_certificates event=end cpu=%o wall=%o count=%o\n",
      Cputime(tc),Realtime()-tw,#Zs;
    delete S;delete moments;
    if #checkpoints ge 2 then
      assert writer("preinverse",AlternativeHeightCheckpoint("preinverse",Tidentity,Zidentity,n,g,f,B,weights,0));
      print "ALT2_ALGEBRA_CHECKPOINT stage=preinverse event=saved";
    end if;
  end if;
  if inverse_method eq "padic" then
    printf "ALT3_INVERSE_BACKEND method=padic prime=%o target_precision=%o\n",inverse_prime,inverse_precision;
    inverse_ok,Bi,inverse_cert,inverse_reason:=AlternativeHeightPadicInverse(
      B,f,weights,Zs,inverse_prime,inverse_precision:profile:=true);
    if not inverse_ok then error "Certified p-adic inverse declined: " cat inverse_reason;end if;
    if #checkpoints ge 2 then
      value:=[*"ALT3_PADIC_ALGEBRA_CHECKPOINT_V1",Tidentity,Zidentity,n,g,
        f,B,weights,Bi,inverse_cert,true*];
      assert writer("padic_complete",value);delete value;
      print "ALT3_PADIC_CHECKPOINT stage=complete event=saved";
    end if;
    return true,rec<AlternativeHeightAlgebraRF|degree:=g,polynomial:=f,
      inverse:=Bi,weights:=weights,Zs:=Zs,certificate:=true,
      inverse_backend:="padic",inverse_prime:=inverse_prime,
      inverse_precision:=inverse_precision,inverse_certificate:=inverse_cert,
      estimated_products:=products,scalar_products:=2*g*#Zs>,"certified finite p-adic";
  end if;
  tc:=Cputime();tw:=Realtime();
  printf "ALT3_INVERSE_BACKEND method=%o exact=true\n",inverse_method;
  print "ALT2_ALGEBRA_STAGE stage=basis_inverse event=start";
  if not resumed or resume_stage eq "preinverse" then
    inverse_cpu:=Cputime();inverse_wall:=Realtime();
    print "ALT2_ALGEBRA_STAGE stage=basis_inverse_solve event=start";
    if inverse_method eq "structured" then
      inverse_ok,Bi,inverse_reason,inverse_info:=AlternativeHeightStructuredInverse(
        B,f,Zs,weights:verify:=false);
      if not inverse_ok then
        error "Structured inverse declined; saved work is retained: " cat inverse_reason;
      end if;
    else
      Bi:=B^-1;
    end if;
    printf "ALT2_ALGEBRA_STAGE stage=basis_inverse_solve event=end cpu=%o wall=%o\n",
      Cputime(inverse_cpu),Realtime()-inverse_wall;
    if #checkpoints ge 2 then
      saved:=writer("inverse",AlternativeHeightCheckpoint("inverse",
        Tidentity,Zidentity,n,g,f,B,weights,Bi));
      assert saved;
      print "ALT2_ALGEBRA_CHECKPOINT stage=inverse event=saved";
    end if;
  end if;
  verify_cpu:=Cputime();verify_wall:=Realtime();
  print "ALT2_ALGEBRA_STAGE stage=basis_inverse_certificate event=start";
  AlternativeHeightCheckInverse(B,Bi);
  printf "ALT2_ALGEBRA_STAGE stage=basis_inverse_certificate event=end cpu=%o wall=%o\n",
    Cputime(verify_cpu),Realtime()-verify_wall;
  if #checkpoints ge 2 and resume_stage ne "complete" then
    saved:=writer("complete",AlternativeHeightCheckpoint("complete",
      Tidentity,Zidentity,n,g,f,B,weights,Bi));
    assert saved;
    print "ALT2_ALGEBRA_CHECKPOINT stage=complete event=saved";
  end if;
  printf "ALT2_ALGEBRA_STAGE stage=basis_inverse event=end cpu=%o wall=%o\n",
    Cputime(tc),Realtime()-tw;
  return true,rec<AlternativeHeightAlgebraRF|degree:=g,polynomial:=f,
    inverse:=Bi,weights:=weights,Zs:=Zs,certificate:=true,inverse_backend:="exact",
    inverse_prime:=0,inverse_precision:=0,inverse_certificate:=[* *],
    estimated_products:=products,scalar_products:=2*g*#Zs>,"certified";
end function;

function AlternativeHeightKaratsuba(u,v : product_method:="native")
  n:=#u;assert #v eq n;
  if n eq 1 then
    return [product_method eq "packed" select efr_packed_product(u[1],v[1]) else u[1]*v[1]];
  end if;
  h:=n div 2;assert n eq 2*h;
  a:=AlternativeHeightKaratsuba(u[1..h],v[1..h]:product_method:=product_method);
  b:=AlternativeHeightKaratsuba(u[h+1..n],v[h+1..n]:product_method:=product_method);
  c:=AlternativeHeightKaratsuba([u[i]+u[h+i]:i in [1..h]],
    [v[i]+v[h+i]:i in [1..h]]:product_method:=product_method);
  out:=[Parent(u[1])!0:i in [1..2*n-1]];
  for i in [1..2*h-1] do
    out[i]+:=a[i];out[h+i]+:=c[i]-a[i]-b[i];out[2*h+i]+:=b[i];
  end for;
  return out;
end function;

function AlternativeHeightUniversal(C,omega,Omega : product_method:="native",profile:=false,finite_local:=false)
  assert C`certificate;g:=C`degree;n:=2*g;R:=Parent(omega[1]);
  assert finite_local or AlternativeHeightRingAllowed(C,R);
  timer:=coho_profile_start("v8_family_change_basis",profile);
  u:=[&+[(R!C`inverse[i,j])*omega[j]:j in [1..n]]:i in [1..n]];
  v:=[&+[(R!C`inverse[i,j])*Omega[j]:j in [1..n]]:i in [1..n]];
  coho_profile_end("v8_family_change_basis",timer,profile);
  padded:=1;while padded lt g do padded*:=2;end while;
  z:=[R!0:i in [g+1..padded]];
  // Encode common factors once rather than at every Karatsuba leaf.
  // The shared strides bound every leaf product, including sums of factors.
  if product_method eq "packed" then
    packed,PC:=V9PackingContext(u,v);
    if packed then
      timer:=coho_profile_start("v9_family_encode",profile);
      eu:=[V9Encode(PC,a,PC`vleft):a in u];
      ev:=[V9Encode(PC,a,PC`vright):a in v];ez:=[PC`U!0:i in [g+1..padded]];
      coho_profile_end("v9_family_encode",timer,profile);
      timer:=coho_profile_start("v9_family_encoded_products",profile);
      ea:=AlternativeHeightKaratsuba(eu[1..g] cat ez,ev[g+1..n] cat ez);
      eb:=AlternativeHeightKaratsuba(eu[g+1..n] cat ez,ev[1..g] cat ez);
      coho_profile_end("v9_family_encoded_products",timer,profile);
      timer:=coho_profile_start("v9_family_decode",profile);
      out:=[V9Decode(PC,ea[i]-eb[i]):i in [1..2*g-1]];
      coho_profile_end("v9_family_decode",timer,profile);
      timer:=coho_profile_start("v8_family_coefficient_reduction",profile);
      for j in [2*g-1..g+1 by -1] do
        for k in [0..g-1] do out[j-g+k]-:=(R!Coefficient(C`polynomial,k))*out[j];end for;
      end for;
      coho_profile_end("v8_family_coefficient_reduction",timer,profile);
      printf "EFR9_FAMILY method=shared_encoding slots_per_product=%o\n",PC`slots;
      return out[1..g];
    end if;
  end if;
  timer:=coho_profile_start("v8_family_left_product",profile);
  a:=AlternativeHeightKaratsuba(u[1..g] cat z,v[g+1..n] cat z:product_method:=product_method);
  coho_profile_end("v8_family_left_product",timer,profile);
  timer:=coho_profile_start("v8_family_right_product",profile);
  b:=AlternativeHeightKaratsuba(u[g+1..n] cat z,v[1..g] cat z:product_method:=product_method);
  coho_profile_end("v8_family_right_product",timer,profile);
  timer:=coho_profile_start("v8_family_coefficient_reduction",profile);
  out:=[a[i]-b[i]:i in [1..2*g-1]];
  for j in [2*g-1..g+1 by -1] do
    for k in [0..g-1] do out[j-g+k]-:=(R!Coefficient(C`polynomial,k))*out[j];end for;
  end for;
  coho_profile_end("v8_family_coefficient_reduction",timer,profile);
  return out[1..g];
end function;

function AlternativeHeightScalar(omega,Omega,Z)
  n:=#Omega;R:=Parent(omega[1]);out:=R!0;
  for i in [1..n] do
    right:=R!0;
    for j in [1..n] do
      if not IsZero(Z[i,j]) then right+:=Z[i,j]*Omega[j];end if;
    end for;
    if not IsZero(right) then out+:=omega[i]*right;end if;
  end for;
  return out;
end function;

// A local finite-backend result is accepted only at the native scalar
// coefficient precision and the native Z-dependent t-adic support bound.
// The proxy arithmetic remains exact over Q; the certified tensor error is
// added explicitly before restoring p-adic error terms.  In particular, a
// p-adically tiny extra leading term is capped before its t-valuation is used.
function AlternativeHeightPadicFamily(C,omega,Omega,K : validate:=false)
  n:=2*C`degree;assert #Omega eq n and #omega ge n;
  if Type(K) ne FldPad or Prime(K) ne C`inverse_prime or
      not (BaseRing(Parent(omega[1])) cmpeq Rationals()) or
      not (BaseRing(Parent(Omega[1])) cmpeq Rationals()) then
    values:=[*AlternativeHeightScalar(omega,Omega,ChangeRing(Z,K)):Z in C`Zs*];
    print "ALT3_PADIC_LOCAL fallback=unsupported_input_ring";
    return values,[* *];
  end if;
  p:=Prime(K);N:=Precision(K);
  vomega:=[Minimum([Infinity()] cat [Valuation(c,p):c in Coefficients(w)]):w in omega[1..n]];
  vOmega:=[Minimum([Infinity()] cat [Valuation(c,p):c in Coefficients(w)]):w in Omega];
  if exists{v:v in vomega cat vOmega|v eq Infinity()} then
    // O(t^m) has an unknown tail, not an exact zero. Its missing known
    // coefficients give no finite coefficient-valuation error bound.
    values:=[*AlternativeHeightScalar(omega,Omega,ChangeRing(Z,K)):Z in C`Zs*];
    print "ALT3_PADIC_LOCAL fallback=missing_coefficient_valuation_bound";
    return values,[* *];
  end if;
  // There is no uncertain coefficient information in these rational
  // representatives. Their inherited accuracy is restored using K below.
  universal:=AlternativeHeightUniversal(C,omega,Omega:finite_local:=true);
  values:=[* *];accepted:=0;fallbacks:=0;
  for k in [1..#C`Zs] do
    ZK:=ChangeRing(C`Zs[k],K);
    bounds:=[];starts:=[];
    for i,j in [1..n] do
      if IsZero(ZK[i,j]) or IsZero(omega[i]) or IsZero(Omega[j]) then continue;end if;
      Append(~bounds,N+vomega[i]+Valuation(ZK[i,j])+vOmega[j]);
      Append(~starts,Valuation(omega[i])+Valuation(Omega[j]));
    end for;
    finite_bound:=#bounds gt 0 and Minimum(bounds) ne Infinity() and
      Minimum(vomega) ne Infinity() and Minimum(vOmega) ne Infinity();
    permitted:=finite_bound;
    if permitted then
      cap:=Integers()!Minimum(bounds);
      permitted:=C`inverse_precision+Minimum(vomega)+Minimum(vOmega) ge cap;
    end if;
    if permitted then
      value:=&+[C`weights[k][i]*universal[i]:i in [1..C`degree]];
      required:=AbsolutePrecision(Parent(omega[1])!0);
      for i in [1..n] do
        js:=[j:j in [1..n]|not IsZero(ZK[i,j]) and not IsZero(Omega[j])];
        if #js eq 0 then continue;end if;
        rp:=Minimum([AbsolutePrecision(Omega[j]):j in js]);
        rv:=Minimum([Valuation(Omega[j]):j in js]);
        if rp eq Infinity() then permitted:=false;break;end if;
        while rv lt rp and IsZero(&+[ZK[i,j]*Coefficient(Omega[j],rv):j in js]) do rv+:=1;end while;
        if rv lt rp then
          required:=Min(required,Min(AbsolutePrecision(omega[i])+rv,rp+Valuation(omega[i])));
        end if;
      end for;
      permitted:=permitted and required ne Infinity() and
        AbsolutePrecision(value) ne Infinity() and AbsolutePrecision(value) ge required;
    end if;
    if permitted then
      // Include lower proxy terms before capping: the tensor certificate
      // proves that any spurious such coefficients vanish at this precision.
      lo:=Integers()!Min(Minimum(starts),Valuation(value));
      hi:=Integers()!required;
      if hi le lo then permitted:=false;end if;
    end if;
    if permitted then
      Rout<t>:=LaurentSeriesRing(K,hi-lo);
      coeffs:=[K!Coefficient(value,j)+O(K!p^cap):j in [lo..hi-1]];
      value:=(Rout!coeffs)*t^lo+O(t^hi);accepted+:=1;
    else
      value:=AlternativeHeightScalar(omega,Omega,ZK);fallbacks+:=1;
    end if;
    if validate then
      reference:=AlternativeHeightScalar(omega,Omega,ZK);
      assert AbsolutePrecision(value) ge AbsolutePrecision(reference);
      if AbsolutePrecision(reference) eq Infinity() then
        // Exact cancellation can leave an exact zero with infinite t-adic
        // valuation and precision. Do not coerce those bounds to integers.
        assert value eq reference;
      else
        start:=Min(Valuation(value),Valuation(reference));
        if start ne Infinity() then
          lo:=Integers()!start;
          for j in [lo..Integers()!AbsolutePrecision(reference)-1] do
            u:=Coefficient(value,j);v:=Coefficient(reference,j);
            assert Valuation(u-v) ge Min(AbsolutePrecision(u),AbsolutePrecision(v));
          end for;
        end if;
      end if;
    end if;
    Append(~values,value);
  end for;
  printf "ALT3_PADIC_LOCAL accepted=%o scalar_fallbacks=%o tensor_precision=%o\n",accepted,fallbacks,C`inverse_precision;
  return values,universal;
end function;

function AlternativeHeightPadicLift(M)
  // Magma ChangeRing(M,Q) can truncate at the field's nominal precision,
  // losing positive-valuation digits. Lift each unit part instead.
  K:=BaseRing(M);
  if Type(K) ne FldPad then return ChangeRing(M,Rationals());end if;
  p:=Prime(K);values:=[];
  for x in Eltseq(M) do
    if IsZero(x) then Append(~values,Rationals()!0);
    else
      v:=Integers()!Valuation(x);q:=p^v*(Rationals()!(x/p^v));
      assert Valuation(K!q-x) ge AbsolutePrecision(x);
      Append(~values,q);
    end if;
  end for;
  return Matrix(Rationals(),Nrows(M),Ncols(M),values);
end function;

function AlternativeHeightFamily(C,omega,Omega,K : validate:=false)
  if AlternativeHeightIsPadic(C) then
    return AlternativeHeightPadicFamily(C,omega,Omega,K:validate:=validate);
  end if;
  cpu_timer:=Cputime();universal:=AlternativeHeightUniversal(C,omega,Omega);
  universal_cpu:=Cputime(cpu_timer);cpu_timer:=Cputime();values:=[* *];support_fallbacks:=0;
  if Type(K) eq FldPad then
    p:=Prime(K);N:=Precision(K);
    vomega:=[Minimum([Infinity()] cat [Valuation(c,p):c in Coefficients(w)]):w in omega[1..#Omega]];
    vOmega:=[Minimum([Infinity()] cat [Valuation(c,p):c in Coefficients(w)]):w in Omega];
  end if;
  for k in [1..#C`Zs] do
    value:=&+[C`weights[k][i]*universal[i]:i in [1..C`degree]];
    // Evaluate the stored rational tensor exactly, then restore a certified
    // p-adic error bound below. No approximate basis inversion occurs here.
    ZK:=ChangeRing(C`Zs[k],K);
    required:=AbsolutePrecision(Parent(omega[1])!0);
    for i in [1..#Omega] do
      js:=[j:j in [1..#Omega]|not IsZero(ZK[i,j]) and not IsZero(Omega[j])];
      if #js eq 0 then continue;end if;
      rp:=Minimum([AbsolutePrecision(Omega[j]):j in js]);
      rv:=Minimum([Valuation(Omega[j]):j in js]);
      // Only the leading nonzero coefficient of the native right-hand sum
      // is needed to reproduce its series-support bound.
      while rv lt rp and IsZero(&+[ZK[i,j]*Coefficient(Omega[j],rv):j in js]) do rv+:=1;end while;
      if rv lt rp then
        required:=Min(required,Min(AbsolutePrecision(omega[i])+rv,rp+Valuation(omega[i])));
      end if;
    end for;
    if AbsolutePrecision(value) lt required then
      value:=AlternativeHeightScalar(omega,Omega,ZK);support_fallbacks+:=1;
    end if;
    if Type(K) eq FldPad then
      // The exact rational tensor evaluation must not invent p-adic digits.
      // Every native scalar product has precision at least
      // N+v(omega_i)+v(Z_ij)+v(Omega_j). Take a common certified bound.
      bounds:=[];starts:=[];
      for i,j in [1..#Omega] do
        if IsZero(ZK[i,j]) or IsZero(omega[i]) or IsZero(Omega[j]) then continue;end if;
        vo:=vomega[i];vO:=vOmega[j];
        Append(~bounds,N+vo+Valuation(ZK[i,j])+vO);
        Append(~starts,Valuation(omega[i])+Valuation(Omega[j]));
      end for;
      if #bounds gt 0 then
        cap:=Integers()!Minimum(bounds);lo:=Integers()!Minimum(starts);
        hi:=Integers()!AbsolutePrecision(value);Rout<t>:=LaurentSeriesRing(K,hi-lo);
        coeffs:=[K!Coefficient(value,j)+O(K!p^cap):j in [lo..hi-1]];
        value:=(Rout!coeffs)*t^lo+O(t^hi);
      else
        value:=ChangeRing(value,K);
      end if;
    end if;
    if validate then
      reference:=AlternativeHeightScalar(omega,Omega,ZK);
      assert AbsolutePrecision(value) ge AbsolutePrecision(reference);
      if Type(K) eq FldPad then
        lo:=Integers()!Min(Valuation(value),Valuation(reference));
        for j in [lo..Integers()!AbsolutePrecision(reference)-1] do
          u:=Coefficient(value,j);v:=Coefficient(reference,j);
          assert Valuation(u-v) ge Min(AbsolutePrecision(u),AbsolutePrecision(v));
        end for;
      else
        assert value eq reference;
      end if;
    end if;
    Append(~values,value);
  end for;
  printf "ALT2_HEIGHT_FAMILY degree=%o correspondences=%o universal_cpu=%o projection_cpu=%o support_fallbacks=%o\n",
    C`degree,#values,universal_cpu,Cputime(cpu_timer),support_fallbacks;
  return values,universal;
end function;

// A full family of local heights with shared first extension coordinate.
// No local-height adjointness is presumed: each beta/gamma correction and
// each bottom row is retained. Linear combinations are taken only AFTER
// these corrections. Inputs may be p-adic numbers or power series.
function AlternativeLocalHeightFamily(Phis,betas,gammas,splitting,g)
  assert #Phis gt 0 and #Phis eq #betas and #Phis eq #gammas;
  R:=BaseRing(Phis[1]);alpha:=Vector(R,[Phis[1][i+1,1]:i in [1..2*g]]);
  left:=Vector(R,Eltseq(alpha)[1..g])*Transpose(ChangeRing(splitting,R));
  right:=alpha-left;values:=[R|];
  for k in [1..#Phis] do
    assert Vector(R,[Phis[k][i+1,1]:i in [1..2*g]]) eq alpha;
    beta:=Vector(R,[0:i in [1..g]] cat Eltseq(betas[k]));
    last:=Vector(R,[Phis[k][2*g+2,i+1]:i in [1..2*g]]);
    Append(~values,Phis[k][2*g+2,1]-gammas[k]-DotProduct(left,last)-DotProduct(right,beta));
  end for;
  return values;
end function;
