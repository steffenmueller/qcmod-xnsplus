/* Exact products in the Hecke variable, with finite Laurent coefficients.

   The coefficient ring and modulus are unchanged. Every expensive scalar
   product is reduced in the same quotient (Q,z-r). CRT and interpolation
   use only rational constants with invertible denominators in that ring.
   This module changes multiplication, never a height or precision bound.
*/

function V13ReduceHecke(a,f,R)
  d:=Degree(f);assert IsMonic(f);
  b:=a;
  while #b lt d do Append(~b,R!0);end while;
  for j in [#b..d+1 by -1] do
    for k in [0..d-1] do b[j-d+k]-:=(R!Coefficient(f,k))*b[j];end for;
  end for;
  return b[1..d];
end function;

function V13Interpolation(r,A)
  // Infinity gives the leading coefficient; finite points give the rest.
  // A nonunit denominator selects Karatsuba, without losing p-adic digits.
  points:=r eq 3 select [-1,0,1,2] else [-2,-1,0,1,2,3];
  m:=2*r-1;assert #points eq m-1;
  M:=Matrix(Rationals(),m,m,&cat[[t^j:j in [0..m-1]]:t in points] cat
    [j eq m-1 select 1 else 0:j in [0..m-1]]);
  inverse:=M^-1;
  if not &and[GCD(Denominator(c),Characteristic(A)) eq 1:c in Eltseq(inverse)] then
    return false,points,inverse;
  end if;
  assert M*inverse eq IdentityMatrix(Rationals(),m);
  return true,points,inverse;
end function;

function V13PairLeaf(a,b,c,d,C : max_slots:=1000000,profile:=false,path:="")
  t:=Cputime();
  if profile then printf "EFR13_LEAF_BEGIN path=%o\n",path;end if;
  if C cmpeq 0 then
    // Shared Kronecker encodings already have a proved common support.
    // Their coefficient products stay encoded until the final linear decode.
    value:=a*b-c*d;
    if profile then printf "EFR13_ENCODED_LEAF path=%o cpu=%o\n",path,Cputime(t);end if;
    return value;
  end if;
  tm:=coho_profile_start("v13_leaf_radix_products",profile);
  left,nl,sl:=V10RadixProduct(a,b,C:max_slots:=max_slots);
  right,nr,sr:=V10RadixProduct(c,d,C:max_slots:=max_slots);
  value:=left-right;delete left;delete right;
  coho_profile_end("v13_leaf_radix_products",tm,profile);
  tm:=coho_profile_start("v13_leaf_quotient_reduction",profile);
  value:=efr_reduce_mod_Q(value,C);
  coho_profile_end("v13_leaf_quotient_reduction",tm,profile);
  if profile then printf "EFR13_LEAF_END path=%o tiles=%o peak_encoded_slots=%o cpu=%o\n",path,nl+nr,Maximum(sl,sr),Cputime(t);end if;
  return value;
end function;

function V13PairKaratsuba(a,b,c,d,C : max_slots:=1000000,profile:=false,path:="")
  n:=#a;R:=Parent(a[1]);assert #b eq n and #c eq n and #d eq n;
  if n eq 1 then
    return [V13PairLeaf(a[1],b[1],c[1],d[1],C:max_slots:=max_slots,profile:=profile,path:=path)];
  end if;
  h:=n div 2;assert n eq 2*h;
  out:=[R!0:i in [1..2*n-1]];
  lo:=V13PairKaratsuba(a[1..h],b[1..h],c[1..h],d[1..h],C:max_slots:=max_slots,profile:=profile,path:=path cat "0");
  if &and[IsZero(v):v in a[h+1..n] cat b[h+1..n] cat c[h+1..n] cat d[h+1..n]] then
    // Both high halves vanish: the middle call would repeat the low call.
    for i in [1..#lo] do out[i]:=lo[i];end for;return out;
  end if;
  hi:=V13PairKaratsuba(a[h+1..n],b[h+1..n],c[h+1..n],d[h+1..n],C:max_slots:=max_slots,profile:=profile,path:=path cat "1");
  mid:=V13PairKaratsuba([a[i]+a[h+i]:i in [1..h]],[b[i]+b[h+i]:i in [1..h]],
    [c[i]+c[h+i]:i in [1..h]],[d[i]+d[h+i]:i in [1..h]],C:max_slots:=max_slots,profile:=profile,path:=path cat "2");
  for i in [1..2*h-1] do
    out[i]+:=lo[i];out[2*h+i]+:=hi[i];out[h+i]+:=mid[i]-lo[i]-hi[i];
  end for;
  return out;
end function;

function V13PairProduct(a,b,c,d,C : max_slots:=1000000,profile:=false,path:="",method:="auto")
  n:=#a;R:=Parent(a[1]);
  A:=C cmpeq 0 select BaseRing(R) else BaseRing(BaseRing(BaseRing(R)));
  assert #b eq n and #c eq n and #d eq n and n gt 0;
  if n le 2 then return V13PairKaratsuba(a,b,c,d,C:max_slots:=max_slots,profile:=profile,path:=path);end if;
  r:=n in [3,5,6] select 3 else 4;
  ok,points,inverse:=V13Interpolation(r,A);
  if method eq "karatsuba" or not ok then
    padded:=1;while padded lt n do padded*:=2;end while;
    z:=[R!0:i in [n+1..padded]];
    return V13PairKaratsuba(a cat z,b cat z,c cat z,d cat z,C:max_slots:=max_slots,profile:=profile,path:=path)[1..2*n-1];
  end if;
  block:=(n+r-1) div r;
  sides:=[* *];
  for v in [*a,b,c,d*] do
    chunks:=[* *];
    for j in [0..r-1] do
      chunk:=[R|i le n select v[i] else R!0:i in [j*block+1..(j+1)*block]];
      Append(~chunks,chunk);
    end for;
    Append(~sides,chunks);
  end for;
  values:=[* *];
  for t in points do
    evaluated:=[*[R|&+[R|(R!t)^j*sides[k][j+1][i]:j in [0..r-1]]:i in [1..block]]:k in [1..4]*];
    Append(~values,V13PairProduct(evaluated[1],evaluated[2],evaluated[3],evaluated[4],C:
      max_slots:=max_slots,profile:=profile,path:=path cat Sprintf(".%o",t),method:=method));
  end for;
  high:=Maximum(1,n-(r-1)*block);
  // Avoid padding the short infinity evaluation into a second full product.
  Append(~values,V13PairProduct(sides[1][r][1..high],sides[2][r][1..high],sides[3][r][1..high],sides[4][r][1..high],C:
    max_slots:=max_slots,profile:=profile,path:=path cat ".inf",method:=method));
  out:=[R!0:i in [1..2*n-1]];
  for j in [0..2*r-2] do
    for i in [1..2*block-1] do
      index:=j*block+i;
      if index gt #out then continue;end if;
      out[index]+:=&+[R|(R!inverse[j+1,k])*values[k][i]:k in [1..#values]|i le #values[k]];
    end for;
  end for;
  return out;
end function;

function V13CRTData(f,A)
  factors:=[pair[1]:pair in Factorization(f)];
  if #factors le 1 then return false,factors,[Parent(f)|];end if;
  if not &and[GCD(Denominator(c),Characteristic(A)) eq 1:c in &cat[Coefficients(h):h in factors]] then
    return false,factors,[Parent(f)|];
  end if;
  projectors:=[Parent(f)|];
  for h in factors do
    q:=ExactQuotient(f,h);one,s,t:=XGCD(q,h);assert one eq 1;
    e:=(s*q) mod f;
    if not &and[GCD(Denominator(c),Characteristic(A)) eq 1:c in Coefficients(e)] then
      return false,factors,[Parent(f)|];
    end if;
    assert (e^2-e) mod f eq 0;Append(~projectors,e);
  end for;
  assert (&+projectors) mod f eq 1;
  assert &and[(projectors[i]*projectors[j]) mod f eq 0:i,j in [1..#projectors]|i ne j];
  return true,factors,projectors;
end function;

function V13FamilyFromCoefficients(C,u,v,Q,r : max_slots:=1000000,profile:=false,method:="auto",encoded:=false)
  g:=C`degree;R:=Parent(u[1]);
  A:=encoded select BaseRing(R) else BaseRing(BaseRing(BaseRing(R)));
  assert C`certificate and #u eq 2*g and #v eq 2*g;
  assert &and[Parent(a) cmpeq R:a in u cat v];
  if not encoded then
    assert &and[&and[AbsolutePrecision(c) eq Infinity():c in Coefficients(a)]:a in u cat v];
  end if;
  RC:=encoded select 0 else efr_radix_context(R,Q,r);
  t:=coho_profile_start("v13_family_component_products",profile);
  ok,factors,projectors:=V13CRTData(C`polynomial,A);
  if method eq "global" then ok:=false;end if;
  if ok then
    out:=[R!0:i in [1..g]];
    printf "EFR13_FAMILY method=crt_toom factor_degrees=%o\n",[Degree(f):f in factors];
    for k in [1..#factors] do
      f:=factors[k];m:=Degree(f);
      sides:=[*V13ReduceHecke(w,f,R):w in [*u[1..g],v[g+1..2*g],u[g+1..2*g],v[1..g]*]*];
      value:=V13PairProduct(sides[1],sides[2],sides[3],sides[4],RC:
        max_slots:=max_slots,profile:=profile,path:=Sprintf("C%o",k));
      value:=V13ReduceHecke(value,f,R);
      // Reconstruct by scalar-linear CRT maps; no expensive R-products here.
      H:=Parent(C`polynomial);
      columns:=[Coefficients((projectors[k]*H.1^j) mod C`polynomial):j in [0..m-1]];
      for i in [1..g] do
        out[i]+:=&+[R|value[j]*(R!columns[j][i]):j in [1..m]|i le #columns[j]];
      end for;
    end for;
  else
    print "EFR13_FAMILY method=global_unit_guarded_product";
    out:=V13PairProduct(u[1..g],v[g+1..2*g],u[g+1..2*g],v[1..g],RC:max_slots:=max_slots,profile:=profile,path:="G");
    out:=V13ReduceHecke(out,C`polynomial,R);
  end if;
  coho_profile_end("v13_family_component_products",t,profile);
  return out;
end function;
