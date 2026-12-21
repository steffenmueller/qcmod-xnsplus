// Shared exact encodings for Frobenius contractions.
function V11SharedContraction(Z,PC,eu,ev)
  U:=PC`U;n:=#eu;ZZ:=ChangeRing(Z,PC`A);out:=U!0;
  for i in [1..n] do
    right:=&+[U|ZZ[i,j]*ev[j]:j in [1..n]|ZZ[i,j] ne 0];
    if not IsZero(right) then out+:=eu[i]*right;end if;
  end for;
  return V9Decode(PC,out);
end function;

// Build once per validated ambient record; each correspondence only combines
// the encoded factors. A common Laurent shift makes the encoding linear.
// Do not reuse across another coefficient ring, basis or p-adic precision.
procedure V11PrepareScalarContraction(~Amb)
  if Characteristic(Amb`O) eq 0 then
    // The old finite-ring cache was disabled for rational connections. Clear
    // denominators first and reuse the same certified modular representation.
    try
      if assigned Amb`v14_bounded_contraction then return;end if;
      Amb`v14_bounded_contraction:=0;
    catch legacy_ambient;return;end try;
    if not Amb`v8_fused then return;end if;
    t:=coho_profile_start("v14_bounded_contraction_cache",true);
    Amb`v14_bounded_contraction:=PrepareBoundedContraction(Amb`v8_u,
      Amb`fRlist,Amb`W0invS,Amb`R,Amb`QR,Amb`zR,Amb`p,Amb`Nmax);
    coho_profile_end("v14_bounded_contraction_cache",t,true);
    return;
  end if;
  // A native ambient prepared with v10 lacks this optional cache field.
  // Retain its established scalar path rather than rejecting the record.
  try
    if assigned Amb`v11_scalar_packing then return;end if;
    Amb`v11_scalar_packing:=[* *];
  catch legacy_ambient;return;end try;
  if not Amb`v8_fused then return;end if;
  t:=coho_profile_start("v11_scalar_shared_encoding",true);
  ok,PC:=V9PackingContext(Amb`v8_u,Amb`fRlist:max_slots:=1500000,max_input_slots:=36000000);
  if ok then
    eu:=[V9Encode(PC,a,PC`vleft):a in Amb`v8_u];
    ev:=[V9Encode(PC,a,PC`vright):a in Amb`fRlist];
    Amb`v11_scalar_packing:=<PC,eu,ev>;
  end if;
  printf "EFR11_SCALAR shared=%o exact_finite_support_required=true\n",ok;
  coho_profile_end("v11_scalar_shared_encoding",t,true);
end procedure;
