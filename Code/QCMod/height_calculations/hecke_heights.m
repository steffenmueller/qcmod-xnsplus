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
  certificate,estimated_products,scalar_products>;

function AlternativeHeightKrylov(S,v,g)
  rows:=[v];
  for j in [2..g] do Append(~rows,rows[#rows]*Transpose(S));end for;
  return Transpose(Matrix(rows));
end function;

function AlternativeHeightAlgebra(T,Zs : mode:="auto",amortized_count:=0)
  if mode eq "scalar" then return false,0,"scalar requested";end if;
  assert mode in {"auto","algebra"};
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
  S:=Transpose(ChangeRing(T,K));f:=MinimalPolynomial(S);
  if Degree(f) ne g or Degree(GCD(f,Derivative(f))) ne 0 then
    return false,0,"operator is not a degree-g etale generator";
  end if;
  V:=VectorSpace(K,n);candidates:=[V.i:i in [1..n]];
  Append(~candidates,V![1:i in [1..n]]);
  Append(~candidates,V![i:i in [1..n]]);
  found:=false;
  for v in candidates do
    B1:=AlternativeHeightKrylov(S,v,g);
    if Rank(B1) ne g then continue;end if;
    for w in candidates do
      B:=HorizontalJoin(B1,AlternativeHeightKrylov(S,w,g));
      if Rank(B) eq n then found:=true;break;end if;
    end for;
    if found then break;end if;
  end for;
  if not found then return false,0,"no bounded-search rank-two cyclic basis";end if;
  P:=Parent(f);a:=P.1;moments:=[a^j mod f:j in [0..2*g-2]];
  weights:=[* *];
  for Z in Zs do
    if Nrows(Z) ne n or Ncols(Z) ne n then return false,0,"correspondence dimension";end if;
    Zrat:=ChangeRing(Z,K);G:=Transpose(B)*Zrat*B;
    if Transpose(G) ne -G then return false,0,"nonalternating correspondence";end if;
    lambda:=[G[1,g+j]:j in [1..g]];
    H:=ZeroMatrix(K,g,g);
    for i,j in [1..g] do
      H[i,j]:=&+[Coefficient(moments[i+j-1],k)*lambda[k+1]:k in [0..g-1]];
    end for;
    expected:=BlockMatrix(2,2,[ZeroMatrix(K,g,g),H,-Transpose(H),ZeroMatrix(K,g,g)]);
    if G ne expected then return false,0,"exact balanced-tensor certificate failed";end if;
    Append(~weights,lambda);
  end for;
  Bi:=B^-1;assert B*Bi eq IdentityMatrix(K,n);
  return true,rec<AlternativeHeightAlgebraRF|degree:=g,polynomial:=f,
    inverse:=Bi,weights:=weights,Zs:=Zs,certificate:=true,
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

function AlternativeHeightUniversal(C,omega,Omega : product_method:="native",profile:=false)
  assert C`certificate;g:=C`degree;n:=2*g;R:=Parent(omega[1]);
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
