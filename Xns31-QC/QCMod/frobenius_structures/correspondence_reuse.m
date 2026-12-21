load "frobenius_structures/bounded_family.m";
// Reuse across mixed-extension correspondences. These helpers work in the
// original coefficient ring and never change max_prec or the reduction bounds.
// An exact finite Laurent polynomial has no unknown tail. Reassociation of
// finite-precision series is deliberately left to the established fallback.
function V8ExactLaurentInput(values)
  return &and[&and[AbsolutePrecision(c) eq Infinity():c in Coefficients(v)]
    :v in values];
end function;

procedure V8PrepareFrobeniusReuse(~Amb)
  if assigned Amb`v8_fused then return;end if;
  t:=coho_profile_start("v8_frobenius_shared_contraction_input",true);
  Amb`v8_fused:=false;
  // F must be coercible before distributing it across the two contractions.
  integral_F:=&and[c eq 0 or Valuation(c,Amb`p) ge 0:c in Eltseq(Amb`FH1X)];
  if assigned Amb`stream then
    // The exact-finite and integrality checks ran at row production.
    assert integral_F and #Amb`phiomega eq 0 and #Amb`fRlist eq 0;
    Amb`v8_fused:=true;
  elif integral_F and V8ExactLaurentInput(Amb`phiomega cat Amb`basisR cat Amb`fRlist) then
    R:=Amb`R;n:=2*Amb`g;F:=ChangeRing(Amb`FH1X,R);
    // Memory-cut patch: release each phiomega[i] once it is merged into v8_u.
    // After this point phiomega is read only in the non-fused branches, which
    // cannot run once v8_fused is set; the value 0 makes any such use an error.
    s38_phi:=Amb`phiomega; Amb`phiomega:=0; s38_u:=[R|];
    for i in [1..n] do
      Append(~s38_u,s38_phi[i]+&+[F[i,j]*Amb`basisR[j]:j in [1..n]]);
      s38_phi[i]:=R!0;
    end for;
    Amb`v8_u:=s38_u; delete s38_u; delete s38_phi;
    Amb`v8_fused:=true;
  end if;
  printf "EFR8_FUSED available=%o exact_finite_input_required=true\n",Amb`v8_fused;
  coho_profile_end("v8_frobenius_shared_contraction_input",t,true);

  t:=coho_profile_start("v8_boundary_frobenius_corrections",true);
  Amb`v8_boundary:=[* *];n:=2*Amb`g;S:=Amb`S;Ox:=Amb`Ox;
  // Memory-cut patch: when the first 2g images were released, release each of the
  // others too once its boundary row is built (this is their only later use).
  s38_img:=Amb`frob_basis_images;
  s38_rel:=#s38_img eq #Amb`basis and #s38_img gt 0 and Type(s38_img[1]) eq MonStgElt;
  if s38_rel then Amb`frob_basis_images:=[* "released" : i in [1..#s38_img] *];end if;
  if #s38_img eq #Amb`basis then
    for i in [n+1..#Amb`basis] do
      row:=Vector([S!s38_img[i][j]-Amb`p*(S!Ox!Amb`basis[i][j])
        :j in [1..Amb`d]]);
      Append(~Amb`v8_boundary,row);
      if s38_rel then s38_img[i]:="released";end if;
    end for;
  end if;
  delete s38_img;
  printf "EFR8_BOUNDARY images=%o needed=%o\n",#Amb`v8_boundary,Amb`infpoints-1;
  coho_profile_end("v8_boundary_frobenius_corrections",t,true);
end procedure;

procedure V8AttachFrobeniusFamily(~Amb,C,validate : checkpoint_prefix:="",checkpoint_io:=[* *])
  V8PrepareFrobeniusReuse(~Amb);
  if assigned Amb`stream then
    if not assigned Amb`v8_family_ready then
      Amb`v8_family_ready:=false;
      print "EFR8_FAMILY fallback=streamed_contraction";
    end if;
    return;
  end if;
  if C cmpeq 0 or assigned Amb`v8_family_ready then return;end if;
  Amb`v8_family_ready:=false;
  if not Amb`v8_fused then return;end if;
  if not AlternativeHeightResidueAllowed(C,Amb`p,Amb`Nmax) then
    print "EFR8_FAMILY fallback=insufficient_padic_tensor_certificate";return;
  end if;
  scalars:=Eltseq(C`inverse) cat Coefficients(C`polynomial) cat &cat[Eltseq(w):w in C`weights];
  if exists{c:c in scalars|c ne 0 and Valuation(c,Amb`p) lt 0} then
    print "EFR8_FAMILY fallback=nonunit_algebra_denominator";return;
  end if;
  assert C`certificate;
  t:=coho_profile_start("v8_frobenius_family_universal",true);
  Amb`v8_universal:=V10FrobeniusUniversal(C,Amb`v8_u,Amb`fRlist,Amb`QR,Amb`zR:
    profile:=true,checkpoint_prefix:=checkpoint_prefix,checkpoint_io:=checkpoint_io);
  Amb`v8_algebra:=C;Amb`v8_family_values:=AssociativeArray();
  Amb`v8_family_ready:=true;
  Amb`v8_family_validate:=validate;
  printf "EFR8_FAMILY enabled=true degree=%o candidates=%o projection=lazy product=guarded_packed\n",C`degree,#C`Zs;
  coho_profile_end("v8_frobenius_family_universal",t,true);
end procedure;

// Projection and normalization are delayed until a Z is actually requested.
// The universal product is shared; unused auxiliary correspondences cost no
// projection, reduction, Hodge computation or disk evaluation.
procedure V8ProjectFrobeniusFamily(~Amb,Z,~found,~value)
  found:=false;value:=0;
  if not assigned Amb`v8_family_ready or not Amb`v8_family_ready then return;end if;
  C:=Amb`v8_algebra;hits:=[i:i in [1..#C`Zs]|C`Zs[i] eq Z];
  if #hits eq 0 then return;end if;
  k:=hits[1];found:=true;
  if IsDefined(Amb`v8_family_values,k) then value:=Amb`v8_family_values[k];return;end if;
  t:=coho_profile_start(Sprintf("v8_frobenius_family_projection_%o",k),true);
  R:=Amb`R;
  poly:=&+[(R!C`weights[k][i])*Amb`v8_universal[i]:i in [1..C`degree]];
  poly:=reduce_mod_Q(poly,Amb`QR,Amb`zR);
  row:=Vector([Coefficient(poly,j):j in [0..Amb`d-1]])*Amb`W0invS;
  poly:=radix_reduce(&+[row[i]*R.1^(i-1):i in [1..Amb`d]],Amb`zR);
  value:=Vector([Coefficient(poly,j):j in [0..Amb`d-1]]);
  if Amb`v8_family_validate then
    reference:=frob_Zf_contraction(Amb`v8_u,Amb`fRlist,Z,Amb`W0invS,R,Amb`QR,Amb`zR);
    assert value eq reference;
    assert [AbsolutePrecision(a):a in Eltseq(value)] eq [AbsolutePrecision(a):a in Eltseq(reference)];
  end if;
  Amb`v8_family_values[k]:=value;
  coho_profile_end(Sprintf("v8_frobenius_family_projection_%o",k),t,true);
end procedure;

V8FactoredFrobeniusRF:=recformat<version,Q,p,N,Nmax,bpt,basis,F,f,Z,c,h,radical,stream>;
function V8IsFactoredFrobenius(G)
  if Type(G) ne Rec then return false;end if;
  return assigned G`version and G`version eq "qcmod-v8-factored-G";
end function;

function V8FrobeniusTop(G)
  if not V8IsFactoredFrobenius(G) then return Submatrix(G,1,1,Nrows(G)-1,Ncols(G));end if;
  n:=#G`f;R:=Parent(G`h);top:=ZeroMatrix(R,n+1,n+2);top[1,1]:=1;
  for i in [1..n] do
    top[i+1,1]:=G`f[i];
    for j in [1..n] do top[i+1,j+1]:=G`F[i,j];end for;
  end for;
  return top;
end function;

function V8MaterializeFrobenius(G)
  if not V8IsFactoredFrobenius(G) then return G;end if;
  t:=coho_profile_start("v8_factored_G_materialize",true);
  n:=#G`f;R:=Parent(G`h);A:=ChangeRing(-Transpose(G`F)*G`Z,R);
  bottom:=ZeroMatrix(R,1,n+2);bottom[1,1]:=G`h;bottom[1,n+2]:=G`p;
  for i in [1..n] do bottom[1,i+1]:=R!G`c[i]+&+[A[i,j]*G`f[j]:j in [1..n]];end for;
  out:=VerticalJoin(V8FrobeniusTop(G),bottom);
  coho_profile_end("v8_factored_G_materialize",t,true);
  return out;
end function;

// Evaluate the same top block as V8FrobeniusTop, reading each f_i once
// across all missing points. Only the small residue-ring matrices survive.
function StreamGEvaluation(G,r,old,points)
  R:=Parent(G`h);O:=BaseRing(BaseRing(BaseRing(R)));n:=Nrows(G`F);
  assert n eq G`stream[7] and #G`f eq 0 and r eq G`radical;
  identity:=<G`stream,G`F>;
  cache:=old;
  if old cmpeq 0 or Type(old`block) ne Tup or old`block ne identity or old`radical ne r then
    cache:=rec<V7GEvaluationRF|block:=identity,radical:=r,values:=AssociativeArray(),hits:=0,misses:=0>;
  end if;
  missing:=[];
  for pt in points do
    key:=<pt[1],pt[2]>;
    if not IsDefined(cache`values,key) then
      top:=ZeroMatrix(O,n+1,n+2);top[1,1]:=1;
      InsertBlock(~top,ChangeRing(G`F,O),2,2);
      cache`values[key]:=top;Append(~missing,pt);
    else
      cache`hits+:=1;
    end if;
  end for;
  if #missing gt 0 then
    for i in [1..n] do
      f:=StreamRow(G`stream,"f",i,R);
      for pt in missing do
        key:=<pt[1],pt[2]>;
        cache`values[key][i+1,1]:=eval_R(f,pt,r);
      end for;
      delete f;
    end for;
    cache`misses+:=#missing;
  end if;
  return cache;
end function;

function V8PrepareGEvaluation(G,r,old)
  block:=V8FrobeniusTop(G);
  if not (old cmpeq 0) and Type(old`block) ne Tup then
    if BaseRing(old`block) cmpeq BaseRing(block) and old`block eq block and old`radical eq r then return old;end if;
  end if;
  return rec<V7GEvaluationRF|block:=block,radical:=r,values:=AssociativeArray(),hits:=0,misses:=0>;
end function;

procedure V8EvaluateG(~cache,G,pt,~out)
  if not V8IsFactoredFrobenius(G) then V7EvaluateG(~cache,G,pt,~out);return;end if;
  key:=<pt[1],pt[2]>;
  if assigned G`stream then
    assert IsDefined(cache`values,key);
    top:=cache`values[key];
  elif IsDefined(cache`values,key) then top:=cache`values[key];cache`hits+:=1;
  else top:=eval_mat_R(cache`block,pt,cache`radical);cache`values[key]:=top;cache`misses+:=1;end if;
  n:=Nrows(G`F);O:=BaseRing(top);
  // Form -F^t Z over Q before coercion, exactly as in the old implementation.
  A:=ChangeRing(-Transpose(G`F)*G`Z,O);
  fp:=Matrix(O,n,1,[top[i+1,1]:i in [1..n]]);
  values:=A*fp;
  bottom:=ZeroMatrix(O,1,n+2);
  bottom[1,1]:=eval_R(G`h,pt,cache`radical);bottom[1,n+2]:=G`p;
  for i in [1..n] do bottom[1,i+1]:=values[i,1]+O!G`c[i];end for;
  out:=VerticalJoin(top,bottom);
end procedure;

function V8FrobeniusCompatible(G,data,Z,bpt)
  if not V8IsFactoredFrobenius(G) then return Nrows(G) eq 2*data`g+2 and Ncols(G) eq 2*data`g+2;end if;
  return G`Q eq data`Q and G`p eq data`p and G`Nmax eq data`Nmax and
    G`basis eq data`basis and G`Z eq Z and G`bpt eq bpt and
    G`F eq Submatrix(data`F,1,1,2*data`g,2*data`g) and #G`f eq 2*data`g and
    #G`c eq 2*data`g and G`radical eq data`r;
end function;
