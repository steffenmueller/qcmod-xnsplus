// Exact arithmetic in (Z/p^N)[x,z,z^-1,y]/(Q,z-r).
// Only finite Laurent polynomials enter here. Canonical quotient reduction
// is a ring homomorphism; neither p-adic precision nor primitives are truncated.
// The cap bounds dense encoded coefficient slots per leaf, NOT total RAM.
function V10Bounds(f)
  if IsZero(f) then return <0,0,0,0>;end if;
  lo:=Infinity();hi:=-Infinity();dx:=-1;
  for c in Coefficients(f) do
    assert AbsolutePrecision(c) eq Infinity();
    if IsZero(c) then continue;end if;
    lo:=Min(lo,Valuation(c));hi:=Max(hi,Valuation(c)+#Coefficients(c)-1);
    for a in Coefficients(c) do dx:=Max(dx,Degree(a));end for;
  end for;
  return <Integers()!lo,Integers()!hi,dx,Degree(f)>;
end function;
function V10Slots(f,g)
  a:=V10Bounds(f);b:=V10Bounds(g);
  return (a[3]+b[3]+1)*(a[2]-a[1]+b[2]-b[1]+1)*(a[4]+b[4]+1);
end function;

// Split without multiplying by a large monomial: exponent offsets stay in
// the exact Laurent support. Eventually every nonzero term is a scalar
// monomial, so this recursion terminates for every positive slot cap.
function V10Split(f)
  R:=Parent(f);S:=BaseRing(R);Ox:=BaseRing(S);b:=V10Bounds(f);
  if Degree(f) gt 0 then
    h:=(Degree(f)+1) div 2;
    a:=R![Coefficient(f,i):i in [0..h-1]];
    return a,f-a;
  end if;
  c:=Coefficient(f,0);
  if b[2] gt b[1] then
    h:=(b[2]-b[1]+2) div 2;
    a:=R!((S![Coefficient(c,b[1]+i):i in [0..h-1]])*S.1^b[1]);
    return a,f-a;
  end if;
  assert b[3] gt 0;
  h:=(b[3]+1) div 2;px:=Coefficient(c,b[1]);
  a:=R!((S!(Ox![Coefficient(px,i):i in [0..h-1]]))*S.1^b[1]);
  return a,f-a;
end function;

function V10RadixProduct(f,g,C : max_slots:=1000000)
  R:=Parent(f);S:=BaseRing(R);assert Parent(g) cmpeq R and max_slots gt 0;
  if IsZero(f) or IsZero(g) then return R!0,0,0;end if;
  // Remove empty leading y slots before encoding or subdividing. Restore
  // the monomial in the quotient algebra; this avoids tiling empty padding.
  fy:=Min([i:i in [0..Degree(f)]|not IsZero(Coefficient(f,i))]);
  gy:=Min([i:i in [0..Degree(g)]|not IsZero(Coefficient(g,i))]);
  if fy+gy gt 0 then
    ff:=R![Coefficient(f,i):i in [fy..Degree(f)]];
    gg:=R![Coefficient(g,i):i in [gy..Degree(g)]];
    value,tiles,peak:=V10RadixProduct(ff,gg,C:max_slots:=max_slots);
    return value*R.1^(fy+gy),tiles,peak;
  end if;
  slots:=V10Slots(f,g);
  if slots le max_slots then
    return radix_reduce(efr_packed_product(f,g:max_encoded_length:=max_slots),C`r),1,slots;
  end if;
  // Strip monomial shifts before splitting: packing bounds use y/x degrees,
  // whereas a translated monomial needs only one multiplication.
  // If no nontrivial split remains, native monomial multiplication is exact
  // and sparse, irrespective of the dense encoded index of its only term.
  monomial:=true;
  for v in [f,g] do
    count:=0;
    for c in Coefficients(v),a in Coefficients(c) do count+:=#Terms(a);end for;
    monomial:=monomial and count eq 1;
  end for;
  if monomial then return radix_reduce(f*g,C`r),1,1;end if;
  a:=V10Bounds(f);b:=V10Bounds(g);
  // Choose an operand that actually has multiple terms, avoiding an
  // unchanged second half for a high-degree single monomial.
  nf:=&+[&+([0] cat [#Terms(a):a in Coefficients(c)]):c in Coefficients(f)];
  ng:=&+[&+([0] cat [#Terms(a):a in Coefficients(c)]):c in Coefficients(g)];
  if nf ge ng then
    f0,f1:=V10Split(f);
    if IsZero(f0) then
      // Split by its occupied support when low y/x indices are empty.
      cs:=Coefficients(f);ys:=[i:i in [0..Degree(f)]|not IsZero(cs[i+1])];
      if #ys gt 1 then f0:=R!cs[ys[1]+1]*R.1^ys[1];f1:=f-f0;
      else
        sy:=cs[ys[1]+1];zs:=[i:i in [Valuation(sy)..Valuation(sy)+#Coefficients(sy)-1]|not IsZero(Coefficient(sy,i))];
        if #zs gt 1 then f0:=R!Coefficient(sy,zs[1])*R!(S.1^zs[1])*R.1^ys[1];f1:=f-f0;
        else px:=Coefficient(sy,zs[1]);term:=Terms(px)[1];f0:=R!term*R!(S.1^zs[1])*R.1^ys[1];f1:=f-f0;end if;
      end if;
    end if;
    assert not IsZero(f0) and not IsZero(f1);
    out,n0,s0:=V10RadixProduct(f0,g,C:max_slots:=max_slots);delete f0;
    tail,n1,s1:=V10RadixProduct(f1,g,C:max_slots:=max_slots);
  else
    out,n0,s0:=V10RadixProduct(g,f,C:max_slots:=max_slots);
    return out,n0,s0;
  end if;
  return out+tail,n0+n1,Max(s0,s1);
end function;

// Tile products are reduced by z-r as they stream into one scalar
// product. Reduce by Q once here, before a Karatsuba parent can retain the
// result. This keeps all retained Karatsuba coefficients canonical without
// repeating the expensive y-elimination for every small tile.
function V10BoundedProduct(f,g,C : max_slots:=1000000)
  value,tiles,peak:=V10RadixProduct(f,g,C:max_slots:=max_slots);
  return efr_reduce_mod_Q(value,C),tiles,peak;
end function;

// Retain only the output accumulator and one child result. Each leaf is
// reduced before returning; sums of normal forms are already normal forms.
function V10QuotientKaratsuba(u,v,C : max_slots:=1000000,profile:=false,path:="L")
  n:=#u;R:=Parent(u[1]);assert #v eq n;
  if &and[IsZero(a):a in u] or &and[IsZero(a):a in v] then return [R!0:i in [1..2*n-1]];end if;
  if n eq 1 then
    t:=Cputime();if profile then printf "EFR10_LEAF_BEGIN path=%o raw_slots=%o cap=%o\n",path,V10Slots(u[1],v[1]),max_slots;end if;
    value,tiles,peak:=V10BoundedProduct(u[1],v[1],C:max_slots:=max_slots);
    if profile then printf "EFR10_LEAF_END path=%o tiles=%o peak_encoded_slots=%o cpu=%o\n",path,tiles,peak,Cputime(t);end if;
    return [value];
  end if;
  h:=n div 2;assert n eq 2*h;out:=[R!0:i in [1..2*n-1]];
  a:=V10QuotientKaratsuba(u[1..h],v[1..h],C:max_slots:=max_slots,profile:=profile,path:=path cat "0");
  for i in [1..2*h-1] do out[i]+:=a[i];out[h+i]-:=a[i];end for;delete a;
  a:=V10QuotientKaratsuba(u[h+1..n],v[h+1..n],C:max_slots:=max_slots,profile:=profile,path:=path cat "1");
  for i in [1..2*h-1] do out[2*h+i]+:=a[i];out[h+i]-:=a[i];end for;delete a;
  a:=V10QuotientKaratsuba([u[i]+u[h+i]:i in [1..h]],[v[i]+v[h+i]:i in [1..h]],C:
    max_slots:=max_slots,profile:=profile,path:=path cat "2");
  for i in [1..2*h-1] do out[h+i]+:=a[i];end for;
  return out;
end function;

// The product checkpoint carries its own modulus and exact algebra certificate.
function V10ReadFamilyInput(prefix,C,Q,r)
  F:=Open(prefix cat "_complete.bin","r");tag:=ReadObject(F);delete F;
  assert tag eq <"qcmod-v10-family-input",2*C`degree,2*C`degree>;
  meta:=[* *];
  for i in [1..6] do
    F:=Open(Sprintf("%o_meta_%o.bin",prefix,i),"r");Append(~meta,ReadObject(F));delete F;
  end for;
  R:=Parent(Q);S:=BaseRing(R);Ox:=BaseRing(S);A:=BaseRing(Ox);
  assert meta[1] eq "qcmod-v10-family-input";
  assert Characteristic(BaseRing(BaseRing(BaseRing(Parent(meta[2]))))) eq Characteristic(A);
  assert R!meta[2] eq Q and Ox!meta[3] eq r;
  D:=meta[4];assert D`certificate and D`degree eq C`degree;
  assert D`polynomial eq C`polynomial and D`inverse eq C`inverse;
  assert D`weights eq C`weights and D`Zs eq C`Zs;
  assert meta[5] eq 2*C`degree and meta[6] eq 2*C`degree;
  sides:=[* *];
  for side in [1,2] do
    values:=[R|];
    for i in [1..2*C`degree] do
      F:=Open(Sprintf("%o_%o_%o.bin",prefix,side,i),"r");D:=ReadObject(F);delete F;
      Append(~values,frob_R_element_from_checkpoint_data(D,R,S,Ox,A));
    end for;
    Append(~sides,values);
  end for;
  return sides[1],sides[2];
end function;

// Stream independent objects; a completion manifest is written last. These
// are product inputs only, not a replacement for a validated Coleman bundle.
procedure V10WriteFamilyInput(prefix,C,u,v,Q,r)
  if prefix eq "" then return;end if;
  checkpoint_exists:=false;
  try F:=Open(prefix cat "_complete.bin","r");delete F;checkpoint_exists:=true;catch missing;end try;
  if checkpoint_exists then
    a,b:=V10ReadFamilyInput(prefix,C,Q,r);assert a eq u and b eq v;return;
  end if;
  t:=coho_profile_start("v10_family_input_checkpoint",true);
  metadata:=[*"qcmod-v10-family-input",Q,r,C,#u,#v*];
  for i in [1..#metadata] do
    F:=Open(Sprintf("%o_meta_%o.bin",prefix,i),"w");WriteObject(F,metadata[i]);delete F;
  end for;
  for side in [1,2] do
    values:=side eq 1 select u else v;
    for i in [1..#values] do
      F:=Open(Sprintf("%o_%o_%o.bin",prefix,side,i),"w");
      WriteObject(F,frob_R_element_checkpoint_data(values[i]));delete F;
    end for;
  end for;
  efr_atomic_write(prefix cat "_complete.bin",<"qcmod-v10-family-input",#u,#v>);
  coho_profile_end("v10_family_input_checkpoint",t,true);
end procedure;

// Versioned production caches use native objects and streaming, integrity-
// checked I/O. Legacy V10 files above remain diagnostic only and untouched.
function V16FamilyBackend(C)
  return [*assigned C`inverse_backend select C`inverse_backend else "unassigned",
    AlternativeHeightIsPadic(C),
    assigned C`inverse_prime select C`inverse_prime else 0,
    assigned C`inverse_precision select C`inverse_precision else 0,
    assigned C`inverse_certificate select C`inverse_certificate else 0,
    assigned C`estimated_products select C`estimated_products else -1,
    assigned C`scalar_products select C`scalar_products else -1*];
end function;

function V16FamilyContext(C,Q,r)
  R:=Parent(Q);S:=BaseRing(R);Ox:=BaseRing(S);A:=BaseRing(Ox);
  return [*"QCMod-V16-native-family-identity-v1",Characteristic(A),
    Sprint(Type(R)),Sprint(Type(S)),Sprint(Type(Ox)),Sprint(Type(A)),
    C`degree,C`polynomial,C`inverse,C`weights,C`Zs,C`certificate,
    V16FamilyBackend(C),Q,r*];
end function;

function V16FamilyNativeRow(value,R)
  assert Type(value) eq Type(R!0);
  assert Characteristic(Parent(value)) eq Characteristic(R);
  assert Sprint(Type(BaseRing(Parent(value)))) eq Sprint(Type(BaseRing(R)));
  assert &and[AbsolutePrecision(c) eq Infinity():c in Coefficients(value)];
  row:=R!value;
  assert &and[AbsolutePrecision(c) eq Infinity():c in Coefficients(row)];
  assert [AbsolutePrecision(c):c in Coefficients(row)] eq
    [AbsolutePrecision(c):c in Coefficients(value)];
  assert row eq value;
  return row;
end function;

procedure V16FamilyWriteRows(F,values)
  WriteObject(F,#values);
  for value in values do WriteObject(F,value);end for;
end procedure;

procedure V16FamilyVerifyRows(F,values,R)
  assert ReadObject(F) eq #values;
  for value in values do
    observed:=ReadObject(F);row:=V16FamilyNativeRow(observed,R);
    assert row eq value;
    assert [AbsolutePrecision(c):c in Coefficients(row)] eq
      [AbsolutePrecision(c):c in Coefficients(value)];
    delete observed;delete row;
  end for;
end procedure;

function V16FamilyReadRows(F,R,count)
  assert ReadObject(F) eq count;values:=[R|];
  for i in [1..count] do
    observed:=ReadObject(F);row:=V16FamilyNativeRow(observed,R);
    Append(~values,row);delete observed;delete row;
  end for;
  return values;
end function;

function V16ReadFamilyCache(path,context,io,R,count,stage,omega,Omega)
  action:=io[3];verify_value:=io[5];
  if not action(path,"verify","") then return false,[R|],[R|];end if;
  F:=Open(path,"r");
  assert ReadObject(F) eq <"QCMod-V16-native-family-cache-v1",stage,count,#context>;
  for item in context do verify_value(F,item);end for;
  V16FamilyVerifyRows(F,omega,R);V16FamilyVerifyRows(F,Omega,R);
  first:=V16FamilyReadRows(F,R,count);
  second:=stage eq "inputs" select V16FamilyReadRows(F,R,count) else [R|];
  delete F;
  printf "EFR16_FAMILY_CHECKPOINT stage=%o event=restored verified=true\n",stage;
  return true,first,second;
end function;

procedure V16WriteFamilyCache(path,context,io,first,second,stage,omega,Omega)
  action:=io[3];write_value:=io[4];verify_value:=io[5];
  assert not action(path,"verify","");
  partial:=path cat ".partial";assert action(partial,"prepare","");
  R:=Parent(first[1]);count:=#first;
  header:=<"QCMod-V16-native-family-cache-v1",stage,count,#context>;
  F:=Open(partial,"w");WriteObject(F,header);
  for item in context do write_value(F,item);end for;
  V16FamilyWriteRows(F,omega);V16FamilyWriteRows(F,Omega);
  V16FamilyWriteRows(F,first);
  if stage eq "inputs" then V16FamilyWriteRows(F,second);end if;
  delete F;
  // Read back one native row at a time. No duplicate u/v or universal list.
  F:=Open(partial,"r");assert ReadObject(F) eq header;
  for item in context do verify_value(F,item);end for;
  V16FamilyVerifyRows(F,omega,R);V16FamilyVerifyRows(F,Omega,R);
  V16FamilyVerifyRows(F,first,R);
  if stage eq "inputs" then V16FamilyVerifyRows(F,second,R);end if;
  delete F;
  assert action(partial,"publish",path);
  assert action(path,"verify","");
  printf "EFR16_FAMILY_CHECKPOINT stage=%o event=saved verified=true\n",stage;
end procedure;

load "frobenius_structures/component_products.m";

function V10FrobeniusUniversal(C,omega,Omega,Q,r : profile:=false,max_slots:=1000000,
    shared_slots:=1500000,checkpoint_prefix:="",checkpoint_io:=[* *])
  assert C`certificate;g:=C`degree;n:=2*g;R:=Parent(omega[1]);
  assert AlternativeHeightRingAllowed(C,R);
  if AlternativeHeightIsPadic(C) and checkpoint_prefix ne "" then
    checkpoint_prefix cat:=Sprintf("_padic_p%o_m%o",C`inverse_prime,C`inverse_precision);
  end if;
  assert #omega eq n and #Omega eq n;
  // A quotient relation with an unknown Laurent tail cannot identify a cache.
  assert &and[AbsolutePrecision(c) eq Infinity():c in Coefficients(Q)];
  assert Type(Parent(r)) eq Type(BaseRing(BaseRing(R)));
  assert &and[&and[AbsolutePrecision(c) eq Infinity():c in Coefficients(a)]:a in omega cat Omega];
  assert #checkpoint_io in {0,5};
  use_cache:=checkpoint_prefix ne "" and #checkpoint_io eq 5;
  input_restored:=false;
  if use_cache then
    context:=V16FamilyContext(C,Q,r);
    Append(~context,<"native-v16-product-method-v1",max_slots,shared_slots>);
    input_path:=checkpoint_prefix cat "_native_v16_inputs.bin";
    product_path:=checkpoint_prefix cat "_native_v16_universal.bin";
    restored,out,unused:=V16ReadFamilyCache(product_path,context,checkpoint_io,R,g,"universal",omega,Omega);
    if restored then return out;end if;
    input_restored,u,v:=V16ReadFamilyCache(input_path,context,checkpoint_io,R,n,"inputs",omega,Omega);
  end if;
  RC:=efr_radix_context(R,Q,r);
  if not input_restored then
  t:=coho_profile_start("v10_family_change_basis",profile);
  u:=[R!0:i in [1..n]];v:=u;
  for i in [1..n] do
    ti:=Cputime();
    for j in [1..n] do
      if IsZero(C`inverse[i,j]) then continue;end if;
      c:=R!C`inverse[i,j];u[i]+:=c*omega[j];v[i]+:=c*Omega[j];
    end for;
    u[i]:=efr_reduce_mod_Q(u[i],RC);v[i]:=efr_reduce_mod_Q(v[i],RC);
    if profile then printf "EFR10_BASIS row=%o total=%o cpu=%o\n",i,n,Cputime(ti);end if;
  end for;
  coho_profile_end("v10_family_change_basis",t,profile);
  if use_cache then
    V16WriteFamilyCache(input_path,context,checkpoint_io,u,v,"inputs",omega,Omega);
  else
    // Preserve the legacy diagnostic API; these files never drive production
    // restore because their identity excludes the live pre-transform inputs.
    V10WriteFamilyInput(checkpoint_prefix,C,u,v,Q,r);
  end if;
  end if;
  // Shared encodings retain their proved support and memory guards. The same
  // component product works while encoded; large families reduce each leaf.
  // Exceeding the guard never invokes unbounded native Laurent products.
  ok,PC:=V9PackingContext(u,v:max_slots:=shared_slots,max_input_slots:=36000000);
  if ok then
    t:=coho_profile_start("v10_family_shared_encoding",profile);
    eu:=[V9Encode(PC,a,PC`vleft):a in u];ev:=[V9Encode(PC,a,PC`vright):a in v];
    encoded:=V13FamilyFromCoefficients(C,eu,ev,0,0:encoded:=true,profile:=profile);
    coho_profile_end("v10_family_shared_encoding",t,profile);
    // Hecke reduction is inside the component product, before decoding.
    // Only g rather than 2g-1 Laurent objects are built at the same modulus.
    assert #encoded eq g;
    t:=coho_profile_start("v11_family_decode",profile);
    out:=[V9Decode(PC,encoded[i]):i in [1..g]];
    coho_profile_end("v11_family_decode",t,profile);
    printf "EFR13_FAMILY method=shared_component_encoding slots=%o\n",PC`slots;
    delete encoded;delete eu;delete ev;delete PC;
  else
    out:=V13FamilyFromCoefficients(C,u,v,Q,r:max_slots:=max_slots,profile:=profile);
  end if;
  delete u;delete v;delete RC;
  if use_cache then
    V16WriteFamilyCache(product_path,context,checkpoint_io,out,[R|],"universal",omega,Omega);
  end if;
  return out;
end function;
