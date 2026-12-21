// Exact Kronecker multiplication for finite Laurent polynomials in z with
// polynomial coefficients in x, and an outer polynomial variable y.
// No coefficient modulus, Laurent support, or precision is changed.
// Finite-precision series use Magma's original multiplication unchanged.
function efr_packed_product(f,g : max_encoded_length:=9000000,profile:=false)
  R:=Parent(f);assert Parent(g) cmpeq R;
  if IsZero(f) or IsZero(g) then return f*g;end if;
  S:=BaseRing(R);Ox:=BaseRing(S);A:=BaseRing(Ox);
  ff:=Coefficients(f);gg:=Coefficients(g);
  if &or[AbsolutePrecision(c) ne Infinity():c in ff cat gg] then
    if profile then print "EFR5_PRODUCT method=native reason=finite_series_precision";end if;
    return f*g;
  end if;
  vf:=Minimum([Valuation(c):c in ff|not IsZero(c)]);
  vg:=Minimum([Valuation(c):c in gg|not IsZero(c)]);
  zf:=Maximum([Valuation(c)+#Coefficients(c)-1:c in ff|not IsZero(c)])-vf;
  zg:=Maximum([Valuation(c)+#Coefficients(c)-1:c in gg|not IsZero(c)])-vg;
  xf:=Maximum([Maximum([-1] cat [Degree(a):a in Coefficients(c)]):c in ff]);
  xg:=Maximum([Maximum([-1] cat [Degree(a):a in Coefficients(c)]):c in gg]);
  bx:=xf+xg+1;bz:=zf+zg+1;
  slots:=bx*bz*(Degree(f)+Degree(g)+1);
  if slots gt max_encoded_length then
    if profile then printf "EFR5_PRODUCT method=native reason=packing_cap slots=%o\n",slots;end if;
    return f*g;
  end if;
  if profile then printf "EFR5_PRODUCT method=exact_packing slots=%o x_stride=%o z_stride=%o\n",slots,bx,bz;end if;
  U:=PolynomialRing(A);encoded:=[];
  for pair in [* <ff,vf>,<gg,vg> *] do
    cs:=pair[1];v:=pair[2];terms:=[A|];
    for iy in [0..#cs-1] do
      if IsZero(cs[iy+1]) then continue;end if;
      zz:=Valuation(cs[iy+1]);xs:=Coefficients(cs[iy+1]);
      for iz in [0..#xs-1] do
        row:=Coefficients(xs[iz+1]);offset:=bx*(zz+iz-v+bz*iy);
        while #terms lt offset+#row do Append(~terms,A!0);end while;
        for ix in [1..#row] do terms[offset+ix]:=row[ix];end for;
      end for;
    end for;
    Append(~encoded,U!terms);
  end for;
  h:=Coefficients(encoded[1]*encoded[2]);answer:=[S|];
  for iy in [0..Degree(f)+Degree(g)] do
    zs:=[Ox|];
    for iz in [0..bz-1] do
      offset:=bx*(iz+bz*iy);
      if offset ge #h then Append(~zs,Ox!0);continue;end if;
      Append(~zs,Ox!h[offset+1..Min(offset+bx,#h)]);
    end for;
    Append(~answer,(S!zs)*S.1^(vf+vg));
  end for;
  return R!answer;
end function;
