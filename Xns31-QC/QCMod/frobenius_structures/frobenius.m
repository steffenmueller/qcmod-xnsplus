load "height_calculations/hecke_heights.m";
load "frobenius_structures/encoded_contractions.m";

//////////////////////////////////////////////////
// Functions for computing Frobenius structures //
//////////////////////////////////////////////////

// July 21: JSM/JB added precision estimates
// 17/04/20: tried to extend this to allow for slightly worse singularities (in Tuitman's notation e.g. the denominators of the entries of W0 not being divisible by r). Not sure that it's worked.

// 16/04/20: To get this to work when the model is not smooth, we have to change how we compute basisR, phiomega, phiomegaZf and g0omega (which were originally written assuming that b^0 = [1,y,...,y^(d-1)] or equivalently that W0 is the identity. This just involves selectively multiplying by W0 or its inverse. This also means we have to do some additional reductions (i.e. quotient out by z=r/LeadingCoefficient(r). This is done using radix_reduce.


frob_Zf_contraction:=function(phiomega,fRlist,Z,W0invS,R,QR,zR :
    method:="packed",packing:=[* *])
  n:=#phiomega;
  if method eq "packed" and #packing gt 0 then
    out:=reduce_mod_Q(V11SharedContraction(Z,packing[1],packing[2],packing[3]),QR,zR);
    out:=Vector(Coefficients(out))*W0invS;
    out:=radix_reduce(&+[out[i]*R.1^(i-1):i in [1..Ncols(W0invS)]],zR);
    return Vector(Coefficients(out));
  end if;
  ZR:=ChangeRing(Z,R);
  // Memory-cut patch: row i of Z*f is formed inside the loops below, just before
  // its product, by the same sum in the same order, instead of all n rows first.

  out:=R!0;
  if method in {"batched","packed"} then
    // Reduction modulo Q is linear and every product has y-degree at most
    // 2d-2.  Accumulate all native products first and perform the expensive
    // quotient/radix reduction once, rather than once per H1 basis vector.
    for i:=1 to n do
      if IsZero(phiomega[i]) then continue;end if;
      s38_zf:=R!0;
      for j:=1 to n do
        if not IsZero(ZR[i,j]) and not IsZero(fRlist[j]) then s38_zf+:=ZR[i,j]*fRlist[j];end if;
      end for;
      if IsZero(s38_zf) then continue;end if;
      out+:=method eq "packed" select efr_packed_product(phiomega[i],s38_zf)
        else phiomega[i]*s38_zf;
    end for;
    out:=reduce_mod_Q(out,QR,zR);
  elif method eq "legacy" then
    for i:=1 to n do
      s38_zf:=R!0;
      for j:=1 to n do
        if not IsZero(ZR[i,j]) and not IsZero(fRlist[j]) then s38_zf+:=ZR[i,j]*fRlist[j];end if;
      end for;
      out:=reduce_mod_Q(out+phiomega[i]*s38_zf,QR,zR);
    end for;
  else
    error "Zf contraction method must be batched or legacy";
  end if;
  out:=Vector(Coefficients(out))*W0invS;
  out:=radix_reduce(&+[out[i]*(R.1)^(i-1):i in [1..Ncols(W0invS)]],zR);
  return Vector(Coefficients(out));
end function;


frob_struc_ambient_format:=recformat<data,bpt,Q,p,g,W0,Winf,f0list,finflist,fendlist,FH1U,Nmax,basis,G0,Ginf,red_list_fin,red_list_inf,integrals,quo_map,r,Delta,s,frobmatb0r,d,O,Ox,S,R,W0inv,W,W0S,W0invS,QR,zR,reduction_context,fRlist,finfb0list,FH1X,basisR,infpoints,phiomega,frob_basis_images,kappa1,hecke_chi,hecke_Zs,v8_fused,v8_u,v8_boundary,v8_family_ready,v8_universal,v8_algebra,v8_family_values,v8_family_validate,v11_scalar_packing,stream>;

frob_struc_ambient_checkpoint_format:=recformat<
  Q,p,N,Nmax,bpt,fRlist_data,basisR_data,phiomega_data,kappa1>;

// Diagnostic round-trip helpers retained for old test artifacts only.  Do not
// use these modular-ring encodings as production restart checkpoints: exact
// reductions can depend on native lift context even when all encoded values
// and Laurent precision shapes compare equal.  QCModAffine checkpoints the
// raw Frobenius basis images and rebuilds this ambient natively instead.
frob_R_element_checkpoint_data:=function(f)
  ydata:=[* *];
  for sy in Coefficients(f) do
    aprec:=AbsolutePrecision(sy);
    exact:=aprec cmpeq Infinity();
    aprec_int:=exact select 0 else Integers()!aprec;
    if IsZero(sy) then
      Append(~ydata,<0,exact,aprec_int,[* *]>);
    else
      zdata:=[* *];
      for px in Coefficients(sy) do
        if IsZero(px) then
          Append(~zdata,[Integers()|0]);
        else
          Append(~zdata,[Integers() | Integers()!Coefficient(px,k)
            : k in [0..Degree(px)]]);
        end if;
      end for;
      Append(~ydata,<Integers()!Valuation(sy),exact,aprec_int,zdata>);
    end if;
  end for;
  return ydata;
end function;

frob_R_element_from_checkpoint_data:=function(D,R,S,Ox,Ores)
  ycoefs:=[S|];
  for yc in D do
    if #yc[4] eq 0 then
      sy:=S!0;
    else
      zcoefs:=[Ox|];
      for pc in yc[4] do
        Append(~zcoefs,Ox![Ores!a : a in pc]);
      end for;
      sy:=(S!zcoefs)*S.1^yc[1];
    end if;
    if not yc[2] then sy+:=O(S.1^yc[3]); end if;
    Append(~ycoefs,sy);
  end for;
  return R!ycoefs;
end function;

// mixed15 v2: count the places at infinity from the infinite maximal order
// alone, as the rational-point search does (applications.m). Generic
// InfinitePlaces on a freshly built field can start the finite maximal order
// computation; on U35 (degree 16 over Q(x)) that did not finish in useful
// time, while this route gives 16 in 34 CPU s.
function V10InfinityCountInfiniteOrder(data)
  FF:=fun_field(data);
  Kx:=BaseField(FF);
  Oinf:=MaximalOrderInfinite(FF);
  return &+[Degree(Place(I)):I in Decomposition(Oinf,CoefficientRing(Oinf)!(1/Kx.1))];
end function;

// Only use the dimension formula when complete affine-basis metadata is
// certified. Other records count places with the infinite maximal order.
// mixed15 v2: a mixed restart works at data`N below the precision T`N at
// which the cohomology setup was certified (40 -> 15 for U35). The basis,
// Q, g and p checks compare exact objects, and #basis-2g+1 does not depend
// on N, so a setup certified at T`N >= data`N is valid. v1 required equality
// and fell back to InfinitePlaces in every mixed restart.
function V10InfinityCount(data)
  complete_affine:=false;
  try
    T:=data`cohomology_setup;
    complete_affine:=T`useY and not T`useU and T`basis eq data`basis and
      T`Q eq data`Q and T`g eq data`g and T`p eq data`p and T`N ge data`N;
  catch legacy_metadata;
    complete_affine:=false;
  end try;
  if complete_affine then
    count:=#data`basis-2*data`g+1;assert count ge 1;
    return count,"certified_complete_affine_basis";
  end if;
  return V10InfinityCountInfiniteOrder(data),"infinite_maximal_order";
end function;

// ---------------------------------------------------------------------------
// Step-37 patch.
// In the full X_ns^+(31) run, Magma crashed with a segmentation fault in
// radix_reduce(phiomega[37],zR), although the same normalization of the same
// input passes in a fresh process. This patch (1) computes the phi^*omega loop
// before the primitives, a reordering of independent computations; and
// (2) normalizes with s37_radix_reduce_rev below, which avoids polynomial
// division in Ox.
//
// s37_radix_reduce_rev(f,r,step) returns exactly radix_reduce(f,r): zR is
// monic, so f = q*zR + b with deg b < deg zR determines q and b uniquely, and
// every division below checks that identity (b is computed as f - q*zR and its
// degree is tested) before it is used. Carries, the rebuilt Laurent series and
// the final coercion are radix_reduce's own code.
// ---------------------------------------------------------------------------

S37_LOG:="../work/step37_patch_normalization.log";

s37_trunc:=function(f,k)   // f mod x^k, by slicing coefficients
  c:=Eltseq(f);
  if #c le k then return f; end if;
  return Parent(f)!c[1..k];
end function;

s37_rev:=function(f,n)     // x^n f(1/x), for deg f <= n
  c:=Eltseq(f);
  c cat:=[BaseRing(Parent(f))|0 : t in [#c+1..n+1]];
  return Parent(f)!Reverse(c);
end function;

// Inverse of x^m rr(1/x) modulo x^K, by Newton iteration (constant term 1).
s37_rev_inverse:=function(rr,K)
  Ox:=Parent(rr); m:=Degree(rr);
  h:=s37_rev(rr,m);
  error if Coefficient(h,0) ne 1, "s37_rev_inverse: zR is not monic";
  g:=Ox!1; prec:=1;
  while prec lt K do
    prec:=Min(2*prec,K);
    e:=s37_trunc(s37_trunc(h,prec)*g,prec);
    g:=s37_trunc(g*(2-e),prec);
  end while;
  error if s37_trunc(s37_trunc(h,K)*g,K) ne 1, "s37_rev_inverse: Newton check failed";
  return g;
end function;

// Quotient and remainder of f by the monic rr; g inverts rev(rr) mod x^K,
// K >= deg f - deg rr + 1.
s37_quotrem_rev:=function(f,rr,g)
  m:=Degree(rr); n:=Degree(f);
  if n lt m then return Parent(f)!0,f; end if;
  k:=n-m+1;
  c:=Eltseq(f);
  top:=Parent(f)!Reverse(c[m+1..n+1]);       // x^n f(1/x) mod x^k
  q:=s37_rev(s37_trunc(top*s37_trunc(g,k),k),k-1);
  b:=f-q*rr;
  error if b ne 0 and Degree(b) ge m, "s37_quotrem_rev: remainder degree check failed";
  return q,b;
end function;

s37_radix_reduce_rev:=function(f,r,step)
  Sring:=BaseRing(Parent(f)); Ox:=BaseRing(Sring); rr:=Ox!r; m:=Degree(rr);
  C:=Coefficients(f);
  // A carry has degree deg D[j] - m, so no division ever sees a degree above
  // the largest one present now.
  maxdeg:=-1;
  for i in [1..#C] do
    if C[i] ne 0 then
      for t in Coefficients(C[i]) do maxdeg:=Max(maxdeg,Degree(t)); end for;
    end if;
  end for;
  K:=Max(maxdeg-m+1,1);
  g:=s37_rev_inverse(rr,K);
  PrintFile(S37_LOG,Sprintf("step %o start ycoefs=%o deg_zR=%o maxdeg=%o mem_MB=%o",
    step,#C,m,maxdeg,GetMemoryUsage() div 2^20));
  ndiv:=0;
  for i:=1 to #C do
    if C[i] ne 0 then
      v:=Valuation(C[i]);
      D:=Coefficients(C[i]);
      j:=1;
      while j le #D do
        if Degree(D[j]) ge m then
          a,b:=s37_quotrem_rev(D[j],rr,g);
          ndiv+:=1;
          D[j]:=b;
          if #D lt j+1 then D[j+1]:=a; else D[j+1]:=D[j+1]+a; end if;
        end if;
        j:=j+1;
      end while;
      C[i]:=(Sring.1)^v*(Sring!D);
      PrintFile(S37_LOG,Sprintf("step %o y%o done len=%o",step,i,#D));
    end if;
  end for;
  out:=Parent(f)!C;
  PrintFile(S37_LOG,Sprintf("step %o done divisions=%o mem_MB=%o",step,ndiv,GetMemoryUsage() div 2^20));
  return out;
end function;
// ------------------------------ end of patch -------------------------------


load "frobenius_structures/stream_rows.m";

frob_struc_ambient:=function(data,bpt : frob_basis_images:=[* *], image_store:=0, stream_prefix:="", stream_source:="", image_exponent:=0)
  // Precompute the part of frob_struc that is independent of the correspondence
  // Z and the form eta.  This is reusable for every correspondence in QCModAffine
  // with the same base point bpt.

  Q:=data`Q; p:=data`p; g:=data`g; W0:=data`W0; Winf:=data`Winf; f0list:=data`f0list; finflist:=data`finflist; fendlist:=data`fendlist;
  FH1U:=data`F; Nmax:=data`Nmax; basis:=data`basis; G0:=data`G0; Ginf:=data`Ginf; red_list_fin:=data`red_list_fin; red_list_inf:=data`red_list_inf;
  integrals:=data`integrals; quo_map:=data`quo_map; r:=data`r; Delta:=data`Delta; s:=data`s; frobmatb0r := data`frobmatb0r;

  d:=Degree(Q);
  O,Ox,S,R:=getrings(p,Nmax);

  v4_frob_ambient_basis_matrices:=coho_profile_start("v4_frob_ambient_basis_matrices",true);
  W0inv,W:=efr_cached_order_matrices(data);
  W0S:=ZeroMatrix(S,d,d);
  W0invS:=ZeroMatrix(S,d,d);
  for i in [1..d] do
      for j in [1..d] do
          W0n:=Numerator(W0[i,j]);
          W0d:=Denominator(W0[i,j]);
          W0invn:=Numerator(W0inv[i,j]);
          W0invd:=Denominator(W0inv[i,j]);
          if Degree(W0d) ge 1 then
              FW0:=Factorisation(W0d);
              md:=Maximum([FW0[i][2]:i in [1..#FW0]]);
              sS:=ExactQuotient((r/LeadingCoefficient(r))^md,W0d);
              W0S[i,j]:=(S.1)^(-md)*(Ox!(sS*W0n));
          else
              // Explicit polynomial coercion also handles bases with rational constants.
              W0S[i,j]:=ExactQuotient(Ox!W0n,Ox!W0d);
          end if;
          if Degree(W0invd) ge 1 then
              FW0inv:=Factorisation(W0invd);
              md:=Maximum([FW0inv[i][2]:i in [1..#FW0inv]]);
              sS:=ExactQuotient((r/LeadingCoefficient(r))^md,W0invd);
              W0invS[i,j]:=(S.1)^(-md)*(Ox!(sS*W0invn));
          else
             W0invS[i,j]:=ExactQuotient(Ox!W0invn,Ox!W0invd);
          end if;
      end for;
  end for;

  coho_profile_end("v4_frob_ambient_basis_matrices",v4_frob_ambient_basis_matrices,true);
  C:=[];
  for i:=1 to Degree(Q)+1 do
    C[i]:=Ox!(Coefficient(Q,i-1));
  end for;
  QR:=(R!C);
  zR:=(Ox!r)/LeadingCoefficient(r);
  v4_frob_ambient_reduction_context:=coho_profile_start("v4_frob_ambient_reduction_context",true);
  // Reuse a completed context only when its exact defining data agree.
  reuse:=false;
  // Older completed Coleman records do not declare this optional cache field.
  // Treat that as a cache miss and build the ordinary validated context below.
  has_prepared_context:=false;
  try
    has_prepared_context:=assigned data`prepared_reduction_context;
  catch legacy_record_field;
    has_prepared_context:=false;
  end try;
  if has_prepared_context and stream_prefix eq "" then
    cached:=data`prepared_reduction_context;
    if not (cached cmpeq 0) and assigned cached`W0_cache and assigned cached`G0_cache then
      reuse:=cached`Q eq Q and cached`p eq p and cached`N eq data`N and
        cached`Nmax eq Nmax and cached`r_monic eq Numerator((Parent(r)!r)/LeadingCoefficient(r)) and
        cached`W0_cache eq W0 and cached`Winf_cache eq Winf and cached`W_cache eq W and
        cached`basis eq basis and cached`integrals eq integrals and
        cached`G0_cache eq G0 and cached`Ginf_cache eq Ginf and
        cached`red_list_fin eq red_list_fin and cached`red_list_inf eq red_list_inf;
      if reuse then
        selected:=Submatrix(quo_map,1,1,Nrows(quo_map),#basis);
        if #integrals gt 0 then selected:=HorizontalJoin(selected,
          Submatrix(quo_map,1,Ncols(quo_map)-#integrals+1,Nrows(quo_map),#integrals));end if;
        reuse:=cached`quo_selected eq selected;
      end if;
    end if;
  end if;
  if reuse then
    reduction_context:=cached;
    print "EFR6_REDUCTION_CONTEXT reused=true";
  else
    reduction_context:=prepare_reduction_context(Q,p,data`N,Nmax,r,W0,Winf,
      G0,Ginf,red_list_fin,red_list_inf,basis,integrals,quo_map :
      prepare_finite_quotient_operator:=true,transition_matrix:=W);
  end if;

  coho_profile_end("v4_frob_ambient_reduction_context",v4_frob_ambient_reduction_context,true);
  FH1X:=ZeroMatrix(RationalField(),2*g,2*g);
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      FH1X[i,j]:=FH1U[i,j];
    end for;
  end for;

  v4_frob_ambient_basis_forms:=coho_profile_start("v4_frob_ambient_basis_forms",true);
  basisR:=[];
  for i:=1 to 2*g do
    // Radix normalization is linear. Accumulate the whole basis row first,
    // then normalize once; all coefficients stay in the original residue ring.
    basisR[i]:=R!0;
    for k in [1..d] do
      for j in [1..d] do
        basisR[i]+:=Ox!basis[i][j]*W0S[j,k]*(R.1)^(k-1);
      end for;
    end for;
    basisR[i]:=radix_reduce(basisR[i],zR);
  end for;

  coho_profile_end("v4_frob_ambient_basis_forms",v4_frob_ambient_basis_forms,true);
  // Form u_i = phi^*omega_i + (F*basis)_i while row i is in hand.
  // On resume only fully validated, native rows from this input are eligible.
  streaming:=stream_prefix ne "";
  if streaming then
    assert image_exponent ge Nmax and not reuse;
    stream:=StreamContext(stream_prefix,data,bpt,stream_source);
    error if not &and[a eq 0 or Valuation(a,p) ge 0:a in Eltseq(FH1X)]
      or not &and[StreamExact(a):a in basisR],"STREAM: fused input guard failed";
    stream_F:=ChangeRing(FH1X,R);
    printf "STREAM_CONTEXT p=%o Nmax=%o dimension=%o sha256=%o\n",p,Nmax,2*g,stream[3];
  end if;
  v4_frob_ambient_phiomega:=coho_profile_start("v4_frob_ambient_phiomega",true);
  phiomega:=[];
  used_frob_basis_images:=[* *];
  // Memory-cut patch: with image_store the caller has put the images in a store
  // and kept no reference, so they can be freed below once the loop has used them.
  s38_images:=(image_store cmpeq 0) select frob_basis_images else StoreGet(image_store,"images");
  s38_release:=not (image_store cmpeq 0) and #s38_images eq #basis and #s38_images gt 2*g;
  if streaming then
    error if not s38_release,"STREAM: a complete set of checkpointed images is required";
    StoreRemove(image_store,"images");
  end if;
  for i:=1 to 2*g do
    if #s38_images ge 2*g then
      if streaming then
        phiomegai:=[S | MixedImage(s38_images[i][j],S,p,image_exponent):j in [1..d]];
      else
        phiomegai:=[S | S!s38_images[i][j] : j in [1..d]];
      end if;
    else
      phiomegai:=frobenius(basis[i],Q,p,Nmax,r,frobmatb0r);
    end if;
    // Assumption of Lemma 4.2 (corrected Section 4): phi^*omega is p-integral.
    if QC_min_coeff_valuation(phiomegai,p) lt 0 then
      error Sprintf("NOT_CERTIFIED: phi^*omega_%o has a coefficient of negative valuation (%o)",i,QC_min_coeff_valuation(phiomegai,p));
    end if;
    if streaming then
      s38_images[i]:="released";
      if StreamHasRow(stream,"u",i,R) then continue;end if;
    end if;
    if not s38_release then
      Append(~used_frob_basis_images,
        [S | S!phiomegai[j] : j in [1..d]]);
    end if;
    tt:=coho_profile_start(Sprintf("v10_phiomega_assembly_%o",i),true);
    row:=[S!0:k in [1..d]];
    for k in [1..d],j in [1..d] do
      if not IsZero(W0S[j,k]) then row[k]+:=phiomegai[j]*W0S[j,k];end if;
    end for;
    phi_i:=R!row;
    coho_profile_end(Sprintf("v10_phiomega_assembly_%o",i),tt,true);
    tt:=coho_profile_start(Sprintf("v10_phiomega_normalization_%o",i),true);
    // Step-37 patch: exact, self-checking normalization without division in Ox.
    phi_i:=s37_radix_reduce_rev(phi_i,zR,i);
    if streaming then
      error if not StreamExact(phi_i),"STREAM: non-exact phiomega row";
      u_i:=phi_i+&+[stream_F[i,j]*basisR[j]:j in [1..2*g]];
      StreamCommitRow(stream,"u",i,u_i);
      delete u_i;delete phi_i;delete row;delete phiomegai;
    else
      Append(~phiomega,phi_i);
    end if;
    coho_profile_end(Sprintf("v10_phiomega_normalization_%o",i),tt,true);
  end for;

  coho_profile_end("v4_frob_ambient_phiomega",v4_frob_ambient_phiomega,true);
  if s38_release then
    // Keep the images beyond 2g for the boundary corrections; the first 2g have
    // been used and remain in the checkpoint they were read from.
    s38_kept:=[* *];
    for i in [1..#s38_images] do
      if i le 2*g then Append(~s38_kept,"released");
      elif streaming then
        Append(~s38_kept,[S | MixedImage(a,S,p,image_exponent):a in s38_images[i]]);
        s38_images[i]:="released";
      else Append(~s38_kept,[S | S!a : a in s38_images[i]]); end if;
    end for;
    PrintFile(S37_LOG,Sprintf("memcut images before release mem_MB=%o",GetMemoryUsage() div 2^20));
    s38_images:=s38_kept; delete s38_kept; phiomegai:=0; row:=0;
    if not streaming then StoreRemove(image_store,"images");end if;
    PrintFile(S37_LOG,Sprintf("memcut images released first=%o kept=%o mem_MB=%o",2*g,#s38_images-2*g,GetMemoryUsage() div 2^20));
  end if;
  v4_frob_ambient_primitives:=coho_profile_start("v4_frob_ambient_primitives",true);
  fRlist:=[];
  finfb0list:=[];
  v10_b0R:=V10BasisInR(Q,r,R,W0);
  for i:=1 to 2*g do
    if streaming and StreamHasRow(stream,"f",i,R) then continue;end if;
    v4_primitive:=coho_profile_start(Sprintf("v4_frob_primitive_%o",i),true);
    tt:=coho_profile_start(Sprintf("v10_primitive_transition_%o",i),true);
    fRlisti, finf_i:=compute_F(Q,W0,Winf,f0list[i],finflist[i],fendlist[i]:transition_matrix:=W);
    if not streaming then Append(~finfb0list,finf_i);end if;
    coho_profile_end(Sprintf("v10_primitive_transition_%o",i),tt,true);
    tt:=coho_profile_start(Sprintf("v10_primitive_conversion_%o",i),true);
    f_i:=Qxzzinvd_to_R(fRlisti,Q,p,r,R,W0:cached_basis:=v10_b0R);
    coho_profile_end(Sprintf("v10_primitive_conversion_%o",i),tt,true);
    tt:=coho_profile_start(Sprintf("v10_primitive_normalization_%o",i),true);
    f_i:=reduce_mod_Q(f_i,QR,zR);
    coho_profile_end(Sprintf("v10_primitive_normalization_%o",i),tt,true);
    tt:=coho_profile_start(Sprintf("v10_primitive_base_evaluation_%o",i),true);
    f_i:=f_i-eval_R(f_i,bpt,r);
    coho_profile_end(Sprintf("v10_primitive_base_evaluation_%o",i),tt,true);
    if streaming then
      StreamCommitRow(stream,"f",i,f_i);
      delete f_i;delete fRlisti;delete finf_i;
    else
      Append(~fRlist,f_i);
    end if;
    coho_profile_end(Sprintf("v4_frob_primitive_%o",i),v4_primitive,true);
  end for;

  coho_profile_end("v4_frob_ambient_primitives",v4_frob_ambient_primitives,true);
  v4_frob_ambient_infinity_places:=coho_profile_start("v4_frob_ambient_infinity_places",true);
  // H1(X minus infinity) has dimension 2g + (#geometric infinity points)-1.
  // The complete ordered affine basis is already certified by Coleman setup;
  // this is also the formula used by the established ambient checkpoint reader.
  infpoints,inf_source:=V10InfinityCount(data);
  printf "EFR10_INFINITY source=%o count=%o\n",inf_source,infpoints;

  coho_profile_end("v4_frob_ambient_infinity_places",v4_frob_ambient_infinity_places,true);
  // An identically zero correction has no coefficients and causes no loss.
  // Use the conservative lower bound 0 for an empty list. The final bound is
  // min(kappa1,kappa2,0), so this agrees with treating v_p(0) as infinity.
  end_values := &cat[&cat[[Valuation(c, p) : c in Coefficients(Eltseq(t)[i])] : i in [1..#Eltseq(t)]] : t in fendlist];
  inf_values := &cat[&cat[[Valuation(c, p) : c in Coefficients(Eltseq(t)[i])] : i in [1..#Eltseq(t)]] : t in finflist];
  kappa_end := IsEmpty(end_values) select 0 else Min(end_values);
  kappa_inf := IsEmpty(inf_values) select 0 else Min(inf_values);
  kappa1 := Min([kappa_inf, kappa_end]);

  out:=rec<frob_struc_ambient_format|>;
  out`data:=data; out`bpt:=bpt; out`Q:=Q; out`p:=p; out`g:=g; out`W0:=W0; out`Winf:=Winf; out`f0list:=f0list; out`finflist:=finflist; out`fendlist:=fendlist;
  out`FH1U:=FH1U; out`Nmax:=Nmax; out`basis:=basis; out`G0:=G0; out`Ginf:=Ginf; out`red_list_fin:=red_list_fin; out`red_list_inf:=red_list_inf;
  out`integrals:=integrals; out`quo_map:=quo_map; out`r:=r; out`Delta:=Delta; out`s:=s; out`frobmatb0r:=frobmatb0r; out`d:=d;
  out`O:=O; out`Ox:=Ox; out`S:=S; out`R:=R; out`W0inv:=W0inv; out`W:=W; out`W0S:=W0S; out`W0invS:=W0invS; out`QR:=QR; out`zR:=zR;
  out`reduction_context:=reduction_context;
  out`fRlist:=fRlist; out`finfb0list:=finfb0list; out`FH1X:=FH1X; out`basisR:=basisR; out`infpoints:=infpoints; out`phiomega:=phiomega;
  // Preserve all compatible raw images. The extra affine-basis images are
  // needed for eta_Z, even though only the first 2g enter phiomega above.
  if s38_release then
    used_frob_basis_images:=s38_images;
  elif #s38_images eq #basis then
    used_frob_basis_images:=[*[S!a:a in row]:row in s38_images*];
  end if;
  PrintFile(S37_LOG,Sprintf("memcut ambient complete mem_MB=%o",GetMemoryUsage() div 2^20));
  out`frob_basis_images:=used_frob_basis_images; out`kappa1:=kappa1;
  if streaming then out`stream:=stream;end if;
  return out;
end function;


frob_struc_ambient_checkpoint:=function(Amb)
  C:=rec<frob_struc_ambient_checkpoint_format | >;
  C`Q:=Amb`Q; C`p:=Amb`p; C`N:=Amb`data`N;
  C`Nmax:=Amb`Nmax; C`bpt:=Amb`bpt;
  C`fRlist_data:=[* frob_R_element_checkpoint_data(f)
    : f in Amb`fRlist *];
  C`basisR_data:=[* frob_R_element_checkpoint_data(f)
    : f in Amb`basisR *];
  C`phiomega_data:=[* frob_R_element_checkpoint_data(f)
    : f in Amb`phiomega *];
  C`kappa1:=Amb`kappa1;
  return C;
end function;


frob_struc_ambient_write_checkpoint:=procedure(prefix,Amb,printlevel)
  // Large nested R-elements exceed WriteObject's reliable object-graph size
  // on the X_ns(19) ambient.  Stream each canonical element separately and
  // write the small manifest last, so a partial checkpoint is never loaded.
  try
    for i:=1 to #Amb`fRlist do
      F:=Open(Sprintf("%o_fR_%o.bin",prefix,i),"w");
      WriteObject(F,frob_R_element_checkpoint_data(Amb`fRlist[i]));
      delete F;
    end for;
    for i:=1 to #Amb`basisR do
      F:=Open(Sprintf("%o_basisR_%o.bin",prefix,i),"w");
      WriteObject(F,frob_R_element_checkpoint_data(Amb`basisR[i]));
      delete F;
    end for;
    for i:=1 to #Amb`phiomega do
      F:=Open(Sprintf("%o_phiomega_%o.bin",prefix,i),"w");
      WriteObject(F,frob_R_element_checkpoint_data(Amb`phiomega[i]));
      delete F;
    end for;
    metadata:=[* Amb`Q,Amb`p,Amb`data`N,Amb`Nmax,Amb`bpt,
      Integers()!Amb`kappa1,
      #Amb`fRlist,#Amb`basisR,#Amb`phiomega *];
    for i:=1 to #metadata do
      F:=Open(Sprintf("%o_meta_%o.bin",prefix,i),"w");
      WriteObject(F,metadata[i]); delete F;
    end for;
    F:=Open(prefix cat "_complete.bin","w"); WriteObject(F,1); delete F;
    if printlevel gt 0 then
      printf " Wrote multipart checkpoint %o_complete.bin.\n",prefix;
    end if;
  catch checkpoint_error
    if assigned F then delete F; end if;
    if printlevel gt 0 then
      printf " WARNING: unable to serialize multipart checkpoint %o: %o\n",
        prefix,checkpoint_error`Object;
    end if;
  end try;
end procedure;


frob_struc_ambient_read_checkpoint:=function(prefix,printlevel)
  try
    F:=Open(prefix cat "_complete.bin","r"); complete:=ReadObject(F); delete F;
    if complete ne 1 then return false,0; end if;
    meta:=[* *];
    for i:=1 to 9 do
      F:=Open(Sprintf("%o_meta_%o.bin",prefix,i),"r");
      Append(~meta,ReadObject(F)); delete F;
    end for;
    C:=rec<frob_struc_ambient_checkpoint_format | >;
    C`Q:=meta[1]; C`p:=meta[2]; C`N:=meta[3]; C`Nmax:=meta[4];
    C`bpt:=meta[5]; C`kappa1:=meta[6];
    fRlist_data:=[* *]; basisR_data:=[* *]; phiomega_data:=[* *];
    for i:=1 to meta[7] do
      F:=Open(Sprintf("%o_fR_%o.bin",prefix,i),"r");
      Append(~fRlist_data,ReadObject(F)); delete F;
    end for;
    for i:=1 to meta[8] do
      F:=Open(Sprintf("%o_basisR_%o.bin",prefix,i),"r");
      Append(~basisR_data,ReadObject(F)); delete F;
    end for;
    for i:=1 to meta[9] do
      F:=Open(Sprintf("%o_phiomega_%o.bin",prefix,i),"r");
      Append(~phiomega_data,ReadObject(F)); delete F;
    end for;
    C`fRlist_data:=fRlist_data; C`basisR_data:=basisR_data;
    C`phiomega_data:=phiomega_data;
    if printlevel gt 0 then
      printf " Restored multipart checkpoint %o_complete.bin.\n",prefix;
    end if;
    return true,C;
  catch checkpoint_error
    if assigned F then delete F; end if;
    return false,0;
  end try;
end function;


frob_struc_ambient_from_checkpoint:=function(C,data,bpt)
  if C`Q ne data`Q or C`p ne data`p or C`N ne data`N or C`bpt ne bpt then
    error "Frobenius ambient checkpoint does not match the current data";
  end if;
  Q:=data`Q; p:=data`p; g:=data`g; W0:=data`W0; Winf:=data`Winf;
  f0list:=data`f0list; finflist:=data`finflist; fendlist:=data`fendlist;
  FH1U:=data`F; Nmax:=data`Nmax; basis:=data`basis;
  G0:=data`G0; Ginf:=data`Ginf;
  red_list_fin:=data`red_list_fin; red_list_inf:=data`red_list_inf;
  integrals:=data`integrals; quo_map:=data`quo_map; r:=data`r;
  Delta:=data`Delta; s:=data`s; frobmatb0r:=data`frobmatb0r;
  d:=Degree(Q);

  Ores,Ox,S,R:=getrings(p,C`Nmax);
  fRlist:=[R | frob_R_element_from_checkpoint_data(
    C`fRlist_data[i],R,S,Ox,Ores) : i in [1..#C`fRlist_data]];
  basisR:=[R | frob_R_element_from_checkpoint_data(
    C`basisR_data[i],R,S,Ox,Ores) : i in [1..#C`basisR_data]];
  phiomega:=[R | frob_R_element_from_checkpoint_data(
    C`phiomega_data[i],R,S,Ox,Ores) : i in [1..#C`phiomega_data]];
  W0inv,W:=efr_cached_order_matrices(data);
  W0S:=ZeroMatrix(S,d,d); W0invS:=ZeroMatrix(S,d,d);
  for i in [1..d] do
    for j in [1..d] do
      W0n:=Numerator(W0[i,j]); W0d:=Denominator(W0[i,j]);
      W0invn:=Numerator(W0inv[i,j]); W0invd:=Denominator(W0inv[i,j]);
      if Degree(W0d) ge 1 then
        FW0:=Factorisation(W0d); md:=Maximum([FW0[k][2]:k in [1..#FW0]]);
        sS:=ExactQuotient((r/LeadingCoefficient(r))^md,W0d);
        W0S[i,j]:=(S.1)^(-md)*(Ox!(sS*W0n));
      else
        // Explicit polynomial coercion also handles bases with rational constants.
              W0S[i,j]:=ExactQuotient(Ox!W0n,Ox!W0d);
      end if;
      if Degree(W0invd) ge 1 then
        FW0inv:=Factorisation(W0invd);
        md:=Maximum([FW0inv[k][2]:k in [1..#FW0inv]]);
        sS:=ExactQuotient((r/LeadingCoefficient(r))^md,W0invd);
        W0invS[i,j]:=(S.1)^(-md)*(Ox!(sS*W0invn));
      else
        W0invS[i,j]:=ExactQuotient(Ox!W0invn,Ox!W0invd);
      end if;
    end for;
  end for;

  qcoefs:=[Ox | Ox!Coefficient(Q,i-1) : i in [1..Degree(Q)+1]];
  QR:=R!qcoefs; zR:=(Ox!r)/LeadingCoefficient(r);
  // Reuse a completed context only when its exact defining data agree.
  reuse:=false;
  // Older completed Coleman records do not declare this optional cache field.
  // Treat that as a cache miss and build the ordinary validated context below.
  has_prepared_context:=false;
  try
    has_prepared_context:=assigned data`prepared_reduction_context;
  catch legacy_record_field;
    has_prepared_context:=false;
  end try;
  if has_prepared_context then
    cached:=data`prepared_reduction_context;
    if not (cached cmpeq 0) and assigned cached`W0_cache and assigned cached`G0_cache then
      reuse:=cached`Q eq Q and cached`p eq p and cached`N eq data`N and
        cached`Nmax eq Nmax and cached`r_monic eq Numerator((Parent(r)!r)/LeadingCoefficient(r)) and
        cached`W0_cache eq W0 and cached`Winf_cache eq Winf and cached`W_cache eq W and
        cached`basis eq basis and cached`integrals eq integrals and
        cached`G0_cache eq G0 and cached`Ginf_cache eq Ginf and
        cached`red_list_fin eq red_list_fin and cached`red_list_inf eq red_list_inf;
      if reuse then
        selected:=Submatrix(quo_map,1,1,Nrows(quo_map),#basis);
        if #integrals gt 0 then selected:=HorizontalJoin(selected,
          Submatrix(quo_map,1,Ncols(quo_map)-#integrals+1,Nrows(quo_map),#integrals));end if;
        reuse:=cached`quo_selected eq selected;
      end if;
    end if;
  end if;
  if reuse then
    reduction_context:=cached;
    print "EFR6_REDUCTION_CONTEXT reused=true";
  else
    reduction_context:=prepare_reduction_context(Q,p,data`N,Nmax,r,W0,Winf,
      G0,Ginf,red_list_fin,red_list_inf,basis,integrals,quo_map :
      prepare_finite_quotient_operator:=true,transition_matrix:=W);
  end if;
  FH1X:=Matrix(RationalField(),2*g,2*g,
    [FH1U[i,j] : i in [1..2*g], j in [1..2*g]]);
  infpoints:=#basis-2*g+1;

  out:=rec<frob_struc_ambient_format|>;
  out`data:=data; out`bpt:=bpt; out`Q:=Q; out`p:=p; out`g:=g;
  out`W0:=W0; out`Winf:=Winf; out`f0list:=f0list;
  out`finflist:=finflist; out`fendlist:=fendlist; out`FH1U:=FH1U;
  out`Nmax:=Nmax; out`basis:=basis; out`G0:=G0; out`Ginf:=Ginf;
  out`red_list_fin:=red_list_fin; out`red_list_inf:=red_list_inf;
  out`integrals:=integrals; out`quo_map:=quo_map; out`r:=r;
  out`Delta:=Delta; out`s:=s; out`frobmatb0r:=frobmatb0r; out`d:=d;
  out`O:=Ores; out`Ox:=Ox; out`S:=S; out`R:=R;
  out`W0inv:=W0inv; out`W:=W; out`W0S:=W0S; out`W0invS:=W0invS;
  out`QR:=QR; out`zR:=zR; out`reduction_context:=reduction_context;
  out`fRlist:=fRlist; out`finfb0list:=[]; out`FH1X:=FH1X;
  out`basisR:=basisR; out`infpoints:=infpoints;
  out`phiomega:=phiomega; out`frob_basis_images:=[* *];
  out`kappa1:=C`kappa1;
  return out;
end function;

load "frobenius_structures/correspondence_reuse.m";

// The entire Z-dependent bilinear input to the central Frobenius equation
// is (phiomega + F*basis)^t Z f. Computing it over the Hecke algebra shares
// products across Z and combines two linear quotient/radix reductions.
// This path uses only exact finite Laurent polynomials modulo the SAME
// coefficient modulus. A denominator or series-tail guard keeps the old path.
procedure AlternativeAttachFrobeniusHeights(~Amb,C,validate)
  if C cmpeq 0 or assigned Amb`hecke_chi then return;end if;
  t:=coho_profile_start("alt2_height_frobenius_family",true);
  if not AlternativeHeightResidueAllowed(C,Amb`p,Amb`Nmax) then
    Amb`hecke_chi:=[* *];Amb`hecke_Zs:=C`Zs;
    print "ALT2_FROB_FAMILY fallback=insufficient_padic_tensor_certificate";
    coho_profile_end("alt2_height_frobenius_family",t,true);return;
  end if;
  scalars:=Eltseq(C`inverse) cat Coefficients(C`polynomial) cat &cat[Eltseq(w):w in C`weights];
  if exists{q:q in scalars|Valuation(Denominator(q),Amb`p) gt 0} then
    Amb`hecke_chi:=[* *];Amb`hecke_Zs:=C`Zs;
    print "ALT2_FROB_FAMILY fallback=nonunit_algebra_denominator";
    coho_profile_end("alt2_height_frobenius_family",t,true);return;
  end if;
  n:=2*Amb`g;R:=Amb`R;
  F:=ChangeRing(Amb`FH1X,R);
  u:=[Amb`phiomega[i]+&+[F[i,j]*Amb`basisR[j]:j in [1..n]]:i in [1..n]];
  inputs:=u cat Amb`fRlist;
  if exists{q:q in inputs|exists{c:c in Coefficients(q)|AbsolutePrecision(c) ne Infinity()}} then
    Amb`hecke_chi:=[* *];Amb`hecke_Zs:=C`Zs;
    print "ALT2_FROB_FAMILY fallback=finite_series_tail";
    coho_profile_end("alt2_height_frobenius_family",t,true);return;
  end if;
  universal:=AlternativeHeightUniversal(C,u,Amb`fRlist);values:=[* *];
  for k in [1..#C`Zs] do
    value:=&+[(R!C`weights[k][i])*universal[i]:i in [1..C`degree]];
    value:=reduce_mod_Q(value,Amb`QR,Amb`zR);
    row:=Vector([Coefficient(value,j):j in [0..Amb`d-1]])*Amb`W0invS;
    value:=radix_reduce(&+[row[i]*R.1^(i-1):i in [1..Amb`d]],Amb`zR);
    result:=Vector([Coefficient(value,j):j in [0..Amb`d-1]]);
    if validate then
      reference:=frob_Zf_contraction(u,Amb`fRlist,C`Zs[k],Amb`W0invS,R,Amb`QR,Amb`zR);
      assert result eq reference;
    end if;
    Append(~values,result);
  end for;
  Amb`hecke_chi:=values;Amb`hecke_Zs:=C`Zs;
  printf "ALT2_FROB_FAMILY enabled=true degree=%o correspondences=%o\n",C`degree,#values;
  coho_profile_end("alt2_height_frobenius_family",t,true);
end procedure;

frob_struc_from_ambient:=function(Amb,Z,eta : N:=0,timing_file:="",
    timing_label:="",timing_index:=0,printlevel:=0,
    zf_method:="packed",reduction_method:="prepared",
    fused_method:="auto",factored:=false,reuse_boundary:=true)
  // Compute the matrix G of the inverse Frobenius structure on A_Z from
  // cached Z-independent Frobenius ambient data.

  data:=Amb`data; bpt:=Amb`bpt; Q:=Amb`Q; p:=Amb`p; g:=Amb`g; W0:=Amb`W0; Winf:=Amb`Winf;
  f0list:=Amb`f0list; finflist:=Amb`finflist; fendlist:=Amb`fendlist; Nmax:=Amb`Nmax; basis:=Amb`basis;
  G0:=Amb`G0; Ginf:=Amb`Ginf; red_list_fin:=Amb`red_list_fin; red_list_inf:=Amb`red_list_inf; integrals:=Amb`integrals; quo_map:=Amb`quo_map;
  r:=Amb`r; frobmatb0r:=Amb`frobmatb0r; d:=Amb`d; O:=Amb`O; Ox:=Amb`Ox; S:=Amb`S; R:=Amb`R;
  W0S:=Amb`W0S; W0invS:=Amb`W0invS; W:=Amb`W; QR:=Amb`QR; zR:=Amb`zR; fRlist:=Amb`fRlist;
  FH1X:=Amb`FH1X; basisR:=Amb`basisR; infpoints:=Amb`infpoints; phiomega:=Amb`phiomega; kappa1:=Amb`kappa1;

  if IsZero(N) then N:=data`N; end if;
  ttotal:=Cputime();
  assert fused_method in {"auto","reference"};
  V8PrepareFrobeniusReuse(~Amb);
  use_fused:=fused_method eq "auto" and Amb`v8_fused;
  V8ProjectFrobeniusFamily(~Amb,Z,~v8_family_found,~v8_family_value);
  if fused_method eq "reference" then v8_family_found:=false;end if;

  family_index:=0;
  if assigned Amb`hecke_chi and #Amb`hecke_chi gt 0 then
    hits:=[i:i in [1..#Amb`hecke_Zs]|Amb`hecke_Zs[i] eq Z];
    if #hits gt 0 then family_index:=hits[1];end if;
  end if;

  // Compute g0:
  tstage:=Cputime();
  need_g0:=not factored or (not use_fused and not v8_family_found);
  if need_g0 then
  A:=-Transpose(FH1X)*Z;
  A:=ChangeRing(A,R);
  ZR:=ChangeRing(Z,R);
  g0:=[];
  for i:=1 to 2*g do
    g0[i]:=R!0;
    for j:=1 to 2*g do
      g0[i]:=g0[i]+A[i,j]*fRlist[j];
    end for;
  end for;
  end if;
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_g0",timing_index,Cputime()-tstage,p,N,g,"");

  tstage:=Cputime();
  if family_index eq 0 and not use_fused and not v8_family_found then
  g0omega:=R!0;
  for i:=1 to 2*g do
    g0omega:=g0omega+g0[i]*basisR[i];
  end for;
  g0omega:=reduce_mod_Q(g0omega,QR,zR);
  g0omega:=radix_reduce(g0omega,zR);
  g0omega:=Vector(Coefficients(g0omega))*W0invS;
  g0omega:=radix_reduce(&+[g0omega[i]*(R.1)^(i-1):i in [1..d]],zR);
  g0omega:=Vector(Coefficients(g0omega));
  end if;
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_g0omega",timing_index,Cputime()-tstage,p,N,g,"");

  tstage:=Cputime();
  kappa2 := Min([0] cat [Valuation(c, p) : c in Eltseq(eta)]);
  eta_old:=eta;
  eta_new:=[];
  Qxloc:=PolynomialRing(RationalField());
  for i:=1 to d do
    sum:=Qxloc!0;
    for j:=1 to infpoints-1 do
      sum:=sum+Qxloc!(eta_old[j]*(Qxloc!basis[2*g+j][i]));
    end for;
    eta_new[i]:=sum;
  end for;
  eta:=eta_new;

  cached_eta:=reuse_boundary and #Amb`v8_boundary eq infpoints-1 and
    &and[c eq 0 or Valuation(c,p) ge 0:c in Eltseq(eta_old)];
  if cached_eta then
    phi_eta:=Vector([S!0:i in [1..d]]);
    for j in [1..infpoints-1] do
      if eta_old[j] ne 0 then phi_eta+:=(S!eta_old[j])*Amb`v8_boundary[j];end if;
    end for;
  else
    error if assigned Amb`stream,"MIXED15: eta requires a separately certified nonintegral Frobenius lift";
    // Nonunit coefficients require the original precision-aware action.
    phi_eta:=frobenius(eta,Q,p,Nmax,r,frobmatb0r);
    for i:=1 to d do phi_eta[i]:=phi_eta[i]-p*(S!Ox!eta[i]);end for;
  end if;
  printf "EFR8_ETA cached=%o correspondence=%o\n",cached_eta,timing_index;
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_eta",timing_index,Cputime()-tstage,p,N,g,"");

  tstage:=Cputime();
  if v8_family_found then
    phiomegaZf:=v8_family_value;
  elif use_fused and assigned Amb`stream then
    error if not factored or zf_method ne "packed","STREAM: unsupported contraction policy";
    phiomegaZf:=StreamObtain(Amb,Z,timing_index);
  elif use_fused then
    packing:=[* *];
    try
      if assigned Amb`v11_scalar_packing then packing:=Amb`v11_scalar_packing;end if;
    catch legacy_ambient;end try;
    phiomegaZf:=frob_Zf_contraction(Amb`v8_u,fRlist,Z,W0invS,R,QR,zR:method:=zf_method,packing:=packing);
  elif family_index eq 0 then
    phiomegaZf:=frob_Zf_contraction(phiomega,fRlist,Z,W0invS,R,QR,zR:method:=zf_method);
  end if;
  printf "EFR8_CONTRACTION fused=%o family=%o correspondence=%o\n",use_fused,v8_family_found,timing_index;
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_Zf",timing_index,Cputime()-tstage,p,N,g,"");

  tstage:=Cputime();
  if v8_family_found or use_fused then
    chi:=convert_to_Qxzzinvd(phiomegaZf+phi_eta,Q);
  elif family_index eq 0 then
    chi:=convert_to_Qxzzinvd(phiomegaZf+phi_eta-g0omega,Q);
  else
    chi:=convert_to_Qxzzinvd(Amb`hecke_chi[family_index]+phi_eta,Q);
  end if;
  if reduction_method eq "prepared" then
    c,h0,hinf,hend,minf:=reduce_with_fs_prepared(
      chi,Amb`reduction_context:profile:=printlevel gt 0);
  elif reduction_method eq "legacy" then
    c,h0,hinf,hend,minf:=reduce_with_fs(chi,Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
      red_list_fin,red_list_inf,basis,integrals,quo_map);
  else
    error "reduction_method must be prepared or legacy";
  end if;
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_reduction",timing_index,Cputime()-tstage,p,N,g,"");
  tstage:=Cputime();
  hR:=Qxzzinvd_to_R(compute_F(Q,W0,Winf,h0,hinf,hend),Q,p,r,R,W0);
  hR:=reduce_mod_Q(hR,QR,zR);
  hR:=hR-eval_R(hR,bpt,r);
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_h",timing_index,Cputime()-tstage,p,N,g,"");

  tstage:=Cputime();
  if factored then
    G:=rec<V8FactoredFrobeniusRF|version:="qcmod-v8-factored-G",
      Q:=Q,p:=p,N:=N,Nmax:=Nmax,bpt:=bpt,basis:=basis,F:=FH1X,
      f:=fRlist,Z:=Z,c:=[c[i]:i in [1..2*g]],h:=hR,radical:=r>;
    if assigned Amb`stream then G`stream:=Amb`stream;end if;
  else
  g1:=[];
  for i:=1 to 2*g do
    g1[i]:=g0[i]+(O!c[i]);
  end for;

  G:=ZeroMatrix(R,2*g+2,2*g+2);
  G[1,1]:=1;
  for i:=1 to 2*g do
    G[i+1,1]:=fRlist[i];
  end for;
  G[2*g+2,1]:=hR;
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      G[i+1,j+1]:=FH1X[i,j];
    end for;
  end for;
  for i:=1 to 2*g do
    G[2*g+2,i+1]:=g1[i];
  end for;
  G[2*g+2,2*g+2]:=p;
  end if;

  // Lemma 4.2 of the corrected Section 4 (minimal version): kappa = min{kappa1, kappa2, -1}.
  // (The corrected Section 4 proves the sharper -delta, delta = 0 when e0 is a power of p.)
  kappa := Min([kappa1, kappa2, -1]);
  // V19 (Lemma 4.3 of the corrected Section 4, 23 Oct 2026): j_max(m) is the largest j
  // with j - p*log_p(j*e0) <= p*m - p*kappa, and
  //   g_1(n) = max_{m >= n} { floor(log_p(j_max(m) e0)) - (m - n) } + floor(log_p((-ord_inf W^-1 + 1) e_inf)).
  // n = Nmax here: xi is computed and reduced in rings of precision Nmax, so the terms of
  // valuation between N and Nmax are kept and reduced (the old code used the m = n term only).
  jmax_fn := function(m)
    jj := m div 2;
    rhs := p*m - p*kappa + p*log(p, data`e0);
    repeat jj +:= 1; until jj - p*log(p, jj) gt rhs;
    return jj - 1;
  end function;
  j := jmax_fn(Nmax) + 1;
  g1_inf := flog(p, (-ord_inf_mat(W^-1)+1)*data`einf);
  f1_old := flog(p, (j-1)*data`e0) + g1_inf;
  // Stopping at the first negative term is safe: for m >= 2, j_max(m+1)/j_max(m) < p,
  // so floor(log_p(j_max(m) e0)) grows by at most one per step while (m - n) grows by
  // exactly one; the term floor(log_p(j_max(m) e0)) - (m - n) is therefore
  // non-increasing from one step to the next and never increases again once negative.
  g1_max := -1; g1_arg := Nmax; m_v19 := Nmax;
  repeat
    term := flog(p, jmax_fn(m_v19)*data`e0) - (m_v19 - Nmax);
    if term gt g1_max then g1_max := term; g1_arg := m_v19; end if;
    m_v19 +:= 1;
  until term lt 0;
  f1 := g1_max + g1_inf;
  printf "LEMMA43_G1 n=%o jmax=%o g1_old=%o g1_new=%o argmax_m=%o kappa=%o e0=%o\n", Nmax, j-1, f1_old, f1, g1_arg, kappa, data`e0;
  chiinf := change_basis_b0binf(chi,p,Nmax,r,W0,Winf);
  prec_loss_bd := flog(p, -Min([Valuation(s): s in chi])*data`e0);
  m_inf := -Min([Valuation(d) : d in Eltseq(chiinf)]) - Degree(data`r) + 1;
  f2 := flog(p, minf*data`einf);

  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_assembly",timing_index,Cputime()-tstage,p,N,g,
    Sprintf("output_precision=%o",N-Max(f1,f2)));
  QCInternalRecordTiming(timing_file,timing_label,
    "frobenius_structure_detailed_total",timing_index,Cputime()-ttotal,p,N,g,
    Sprintf("output_precision=%o",N-Max(f1,f2)));
  if printlevel gt 1 then
    printf " Detailed Frobenius structure %o completed in %o seconds.\n",
      timing_index,Cputime()-ttotal;
  end if;

  return G, N - Max(f1, f2);
end function;

frob_struc:=function(data,Z,eta,bpt : N:=0,timing_file:="",
    timing_label:="",timing_index:=0,printlevel:=0,
    zf_method:="packed",reduction_method:="prepared")
  Amb:=frob_struc_ambient(data,bpt);
  return frob_struc_from_ambient(Amb,Z,eta : N:=N,
    timing_file:=timing_file,timing_label:=timing_label,
    timing_index:=timing_index,printlevel:=printlevel,
    zf_method:=zf_method,reduction_method:=reduction_method);
end function;
