load "frobenius_structures/transport_denominator.m";
/////////////////////////////////////
// functions for computing heights //
/////////////////////////////////////

// July 21: JSM/JB added precision estimates



function QC_equivariant_iso_caps(n0,nF,Linv,Rinv,fx,gx,left_col)
  // Inversion bound (I'): if A' approximates A to nA digits, v is the minimum
  // valuation of A'^-1 and b' approximates b to nb digits, then A^-1*b is
  // correct to min(nb+v, nA+2v+ord(b')) digits. Here A = I-F and F-p are
  // known to nF digits and f(x0), g(x0), H(x0) to n0 digits.
  v1:=minval(Linv); v2:=minval(Rinv);
  if nF+v1 le 0 or nF+v2 le 0 then
    error "FROB_EQUIV_ISO_PRECISION: (I-F)^-1 or (F-p)^-1 is not certified";
  end if;
  of:=minval(fx); og:=minval(gx); oa:=minval(left_col);
  na:=Min(n0+v1,nF+2*v1+of);
  nb:=Min(n0+v2,nF+2*v2+og);
  ng:=Min([n0,na+og,n0+oa]);
  return Integers()!na,Integers()!nb,Integers()!ng;
end function;

function frob_equiv_iso_legacy(G,data,N)

  // Given a matrix G defining Frob^-1 on a mixed extension this returns s^phi.

  p:=data`p; g:=data`g; F:=data`F; //N:=data`N; 

  Qp:=pAdicField(p,N);  
  FQp:=ZeroMatrix(Qp,2*g,2*g);
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      FQp[i,j]:=abs_coerce(Qp,F[i,j],data`N);
    end for;
  end for;

  fx:=Matrix(Qp,2*g,1,[abs_coerce(Qp,G[i+1,1],N):i in [1..2*g]]);
  gx:=Matrix(Qp,1,2*g,[abs_coerce(Qp,G[2*g+2,i+1],N):i in [1..2*g]]);
  hx:=Matrix(Qp,1,1,[abs_coerce(Qp,G[2*g+2,1],N)]);
  I := IdentityMatrix(Qp,2*g);
  
  hxprime := 1/(1-p)*(gx*((I-FQp)^-1)*fx+hx);
  
  s_phi := IdentityMatrix(Qp,2*g+2);
  for i in [1..2*g] do
    s_phi[i+1,1] := ((I-FQp)^(-1)*fx)[i,1];
    s_phi[2*g+2,i+1] := (gx*(FQp-p*I)^-1)[1,i];
  end for;
  s_phi[2*g+2,1] := hxprime[1,1];
  na,nb,ng := QC_equivariant_iso_caps(N,data`N,(I-FQp)^-1,(FQp-p*I)^-1,fx,gx,(I-FQp)^(-1)*fx);
  for i in [1..2*g] do
    s_phi[i+1,1] := s_phi[i+1,1]+O((Qp!p)^na);
    s_phi[2*g+2,i+1] := s_phi[2*g+2,i+1]+O((Qp!p)^nb);
  end for;
  s_phi[2*g+2,1] := s_phi[2*g+2,1]+O((Qp!p)^ng);

  return s_phi, Min(N, minprec(s_phi));

end function;

function frob_equiv_iso(G,data,N)
  // Hoist the two correspondence/point-local linear solves.  The legacy
  // implementation recomputed each inverse product once for every row even
  // though F, fx, and gx are fixed throughout the call.

  p:=data`p; g:=data`g; F:=data`F;
  Qp:=pAdicField(p,N);
  FQp:=ZeroMatrix(Qp,2*g,2*g);
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      FQp[i,j]:=abs_coerce(Qp,F[i,j],data`N);
    end for;
  end for;

  fx:=Matrix(Qp,2*g,1,[abs_coerce(Qp,G[i+1,1],N) : i in [1..2*g]]);
  gx:=Matrix(Qp,1,2*g,[abs_coerce(Qp,G[2*g+2,i+1],N) : i in [1..2*g]]);
  hx:=Matrix(Qp,1,1,[abs_coerce(Qp,G[2*g+2,1],N)]);
  I:=IdentityMatrix(Qp,2*g);
  Linv:=(I-FQp)^-1; Rinv:=(FQp-p*I)^-1;
  left_col:=Linv*fx;
  right_row:=gx*Rinv;
  hxprime:=1/(1-p)*(gx*left_col+hx);

  s_phi:=IdentityMatrix(Qp,2*g+2);
  for i in [1..2*g] do
    s_phi[i+1,1]:=left_col[i,1];
    s_phi[2*g+2,i+1]:=right_row[1,i];
  end for;
  s_phi[2*g+2,1]:=hxprime[1,1];
  na,nb,ng:=QC_equivariant_iso_caps(N,data`N,Linv,Rinv,fx,gx,left_col);
  for i in [1..2*g] do
    s_phi[i+1,1]:=s_phi[i+1,1]+O((Qp!p)^na);
    s_phi[2*g+2,i+1]:=s_phi[2*g+2,i+1]+O((Qp!p)^nb);
  end for;
  s_phi[2*g+2,1]:=s_phi[2*g+2,1]+O((Qp!p)^ng);
  return s_phi,Min(N,minprec(s_phi));
end function;


transport_bilinear_contraction:=function(omegax,Omegax,ZK :
    method:="batched")
  // Compute omega^t Z Omega.  Series multiplication is the expensive
  // operation here: associating the product as
  //   sum_i omega_i * (sum_j Z_ij Omega_j)
  // uses 2g series products instead of (2g)^2, without changing the exact
  // expression.
  n:=#Omegax;
  out:=Parent(omegax[1])!0;
  if method eq "batched" then
    for i:=1 to n do
      right:=Parent(Omegax[1])!0;
      for j:=1 to n do
        if not IsZero(ZK[i,j]) then
          right+:=ZK[i,j]*Omegax[j];
        end if;
      end for;
      if not IsZero(right) then
        out+:=omegax[i]*right;
      end if;
    end for;
  elif method eq "legacy" then
    for i:=1 to n do
      for j:=1 to n do
        out+:=omegax[i]*ZK[i,j]*Omegax[j];
      end for;
    end for;
  else
    error "transport contraction method must be batched or legacy";
  end if;
  return out;
end function;


function parallel_transport(P1,P2,Z,eta,data:prec:=0,N:=0,
    contraction_method:="batched",infpoints:=0)

  // Computes the parallel transport map of the unipotent 
  // connection Lambda defined by Z,eta from P1 to P2.

  // TODO: on a finite bad disk, make sure to take local parameters centered at the (very) bad point.

  x1:=P1`x; x2:=P2`x; b1:=P1`b; b2:=P2`b; Q:=data`Q; p:=data`p; W0:=data`W0; Winf:=data`Winf; r:=data`r; basis:=data`basis; g:=data`g;
  d:=Degree(Q); lc_r:=LeadingCoefficient(r); K:=Parent(x1);

  if IsZero(N) then N:=data`N; end if;

  C:=IdentityMatrix(K,2*g+2);
  if are_equal_records(P1, P2) then
    return C,data`N;
  end if;
    
  if not lie_in_same_disk(P1,P2,data) then
    error "the points do not lie in the same residue disk";
  end if;

  xt,bt,index:=local_coord(P1,prec,data); 

  if index eq 0 then // x-x(P1) is the local coordinate
    val:=Valuation(x2-x1);
  else // b[index]-b[index](P1) is the local coordinate
    val:=Valuation(b2[index]-b1[index]);
  end if;

  Qt<t>:=LaurentSeriesRing(RationalField(),prec);
  xt:=Qt!xt;
  btnew:=[Qt|];
  for i:=1 to d do
    btnew[i]:=Qt!bt[i];
  end for;
  bt:=Vector(btnew);

  Kt:=LaurentSeriesRing(K,prec);
  OK:=RingOfIntegers(K);
  OKt:=LaurentSeriesRing(OK,prec);

  if P1`inf then
    xt:=1/xt;
    xt:=Qt!Kt!xt; 
    Winv:=W0*Winf^(-1);          
    bt:=bt*Transpose(Evaluate(Winv,xt));
    for i:=1 to d do
      bt[i]:=Qt!(Kt!bt[i]);
    end for; 
  end if;

  if P1`inf or not is_bad(P1,data) then 
    denom:=Qt!Kt!(1/Evaluate(r,xt));
  else
    Qp:=pAdicField(p,N);
    Qpx:=PolynomialRing(Qp);
    rQp:=Qpx!r;
    zero:=HenselLift(rQp,x1);
    sQp:=rQp div (Qpx.1-zero);
    denom:=Qt!Kt!((Qt!OKt!(xt-Coefficient(xt,0)))^(-1)*(Qt!Kt!(1/Evaluate(sQp,xt))));
  end if;

  // determine the number of points at infinity
  // v15: unless the caller passes this curve invariant in.

  if infpoints eq 0 then
    FF:=fun_field(data);
    infplaces:=InfinitePlaces(FF);
    infpoints:=0;
    for i:=1 to #infplaces do
      infpoints:=infpoints+Degree(infplaces[i]);
    end for;
  end if;

  // compute the powerseries expansions of the basis elements of H^1(Y)

  derxt:=Qt!Kt!Derivative(xt); 
  omegax:=[];
  for i:=1 to 2*g+infpoints-1 do
    basisxt:=Evaluate(basis[i],xt);
    for j:=1 to d do
      basisxt[1][j]:=Qt!Kt!basisxt[1][j];
    end for;
    omegax[i]:=InnerProduct(Vector(basisxt*derxt*lc_r*denom),bt);
    omegax[i]:=Qt!Kt!omegax[i];
    // Section 4.2.2 assumes p-integral t-expansions of every basis form on
    // the disks used (good affine or infinite disks).
    if (P1`inf or not is_bad(P1,data)) and QC_min_coeff_valuation(omegax[i],p) lt 0 then
      error Sprintf("NOT_CERTIFIED: the expansion of basis form %o at a good point is not p-integral (minimum valuation %o)",i,QC_min_coeff_valuation(omegax[i],p));
    end if;
    assert IsZero(Coefficient(omegax[i],-1)); // second kind
  end for;

  // tiny single integrals
  //
  // compute p-adic precision
  e:=Degree(Parent(x2)); // e=1 in our applications
  maxpoleorder:=-(Minimum([Valuation(omegax[i]): i in [1..2*g]])); 
  maxdegree:=Maximum([Degree(omegax[i]): i in [1..2*g]]);
  mindegree:=Minimum([Degree(omegax[i]): i in [1..2*g]]);
  Nsingle := tiny_integral_prec(prec,1,maxpoleorder,maxdegree,mindegree,val,data);

  Omegax:=[];
  for i:=1 to 2*g do
    Omegax[i]:=-Integral(omegax[i]);
  end for;

  singleintegrals:=[];
  for i:=1 to 2*g do
    if index eq 0 then // x-x(P1) is the local coordinate
      singleintegrals[i]:=Evaluate(Omegax[i],x2-x1);
    else // b[index]-b[index](P1) is the local coordinate
      singleintegrals[i]:=Evaluate(Omegax[i],b2[index]-b1[index]);
    end if;
  end for;
 
  // tiny double integral

  dgx:=transport_bilinear_contraction(omegax,Omegax,ChangeRing(Z,K) :
    method:=contraction_method);
  for i:=1 to infpoints-1 do
    dgx:=dgx-eta[i]*omegax[2*g+i];
  end for;  

  val_eta := Min([0] cat [Valuation(c, p) : c in Eltseq(eta)]);
  maxpoleorder:=-Valuation(dgx);
  maxdegree:=Degree(dgx);
  mindegree:=maxdegree;
  Ndouble := Integers()!tiny_integral_prec(prec,1,maxpoleorder,maxdegree,mindegree,val,data : N := N+Min(val_eta, -flog(p,N)), log_factor := 2, tail_val := val_eta);

  gx:=Integral(dgx);

  if index eq 0 then // x-x(P1) is the local coordinate
    doubleintegral:=Evaluate(gx,x2-x1);
  else // b[index]-b[index](P1) is the local coordinate
    doubleintegral:=Evaluate(gx,b2[index]-b1[index]);
  end if;

  //print "Ndouble here: ", Ndouble;
  C:=IdentityMatrix(pAdicField(p,Ndouble), 2*g+2);
  // entries in first column (except last one) 
  for i:=1 to 2*g do
    C[i+1,1]:=-singleintegrals[i];
  end for;
  // entries in the last row (except first one)
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      C[2*g+2,i+1]:=C[2*g+2,i+1]-singleintegrals[j]*(K!Z[j,i]);
    end for;
  end for;
  // bottom left entry
  C[2*g+2,1]:=-doubleintegral;

  return C, Ndouble;

end function;


function parallel_transport_to_z(P,Z,eta,data:prec:=0,N:=0,
    contraction_method:="batched",infpoints:=0)

  // Computes the parallel transport map of the unipotent 
  // connection Lambda defined by Z,eta from P to to an
  // arbitrary point in its residue disk as a power series
  // in the local parameter there. The series expansions xt
  // and bt of the coordinates on the curve in terms of this 
  // local parameter are also returned.

  x0:=P`x; b:=P`b; Q:=data`Q; p:=data`p; basis:=data`basis; g:=data`g; r:=data`r; W0:=data`W0; Winf:=data`Winf;
  d:=Degree(Q); lc_r:=LeadingCoefficient(r); W:=Winf*W0^(-1); K:=Parent(x0);
  if IsZero(N) then N:=data`N; end if;

  P1:=P; // TODO: on a finite bad disk, make sure to take local parameters centered at the (very) bad point.
  x1:=P1`x;

  xt,bt,index:=local_coord(P1,prec,data); 

  xtold:=xt;
  btold:=bt;

  Qt<t>:=LaurentSeriesRing(RationalField(),prec);
  xt:=Qt!xt;
  btnew:=[Qt|];
  for i:=1 to d do
    btnew[i]:=Qt!bt[i];
  end for;
  bt:=Vector(btnew);

  Kt:=LaurentSeriesRing(K,prec);
  OK:=RingOfIntegers(K);
  OKt:=LaurentSeriesRing(OK,prec);

  if P1`inf then
    xt:=1/xt;
    xt:=Qt!Kt!xt; 
    Winv:=W0*Winf^(-1);          
    bt:=bt*Transpose(Evaluate(Winv,xt));
    for i:=1 to d do
      bt[i]:=Qt!(Kt!bt[i]);
    end for; 
  end if;

  if P1`inf or not is_bad(P1,data) then 
    denom:=Qt!Kt!(1/Evaluate(r,xt));
  else
    Qp:=pAdicField(p,N);
    Qpx:=PolynomialRing(Qp);
    rQp:=Qpx!r;
    zero:=HenselLift(rQp,x1);
    sQp:=rQp div (Qpx.1-zero);
    denom:=Qt!Kt!((Qt!OKt!(xt-Coefficient(xt,0)))^(-1)*(Qt!Kt!(1/Evaluate(sQp,xt))));
  end if;

  // determine the number of points at infinity
  // v15: unless the caller passes this curve invariant in.

  if infpoints eq 0 then
    FF:=fun_field(data);
    infplaces:=InfinitePlaces(FF);
    infpoints:=0;
    for i:=1 to #infplaces do
      infpoints:=infpoints+Degree(infplaces[i]);
    end for;
  end if;

  // compute the powerseries expansions of the basis elements of H^1(Y)
  // TODO: These get recomputed a lot. Maybe store them and update if we need them to
  // larger precision?

  derxt:=Qt!Kt!Derivative(xt); 
  omegax:=[];
  for i:=1 to 2*g+infpoints-1 do
    basisxt:=Evaluate(basis[i],xt);
    for j:=1 to d do
      basisxt[1][j]:=Qt!Kt!basisxt[1][j];
    end for;
    omegax[i]:=InnerProduct(Vector(basisxt*derxt*lc_r*denom),bt);
    omegax[i]:=Qt!Kt!omegax[i];
    // Section 4.2.2 assumes p-integral t-expansions of every basis form on
    // the disks used (good affine or infinite disks).
    if (P`inf or not is_bad(P,data)) and QC_min_coeff_valuation(omegax[i],p) lt 0 then
      error Sprintf("NOT_CERTIFIED: the expansion of basis form %o at a good point is not p-integral (minimum valuation %o)",i,QC_min_coeff_valuation(omegax[i],p));
    end if;
    assert IsZero(Coefficient(omegax[i],-1)); // second kind
  end for;

  // tiny single integrals
  Omegax:=[];
  for i:=1 to 2*g do
    Omegax[i]:=-Integral(omegax[i]);
  end for;

  // tiny double integral
  dgx:=transport_bilinear_contraction(omegax,Omegax,ChangeRing(Z,K) :
    method:=contraction_method);
  for i:=1 to infpoints-1 do
    dgx:=dgx-eta[i]*omegax[2*g+i];
  end for;  
  gx:=Integral(dgx);

  C:=IdentityMatrix(Parent(gx),2*g+2);
  // entries in first column (except last one) 
  for i:=1 to 2*g do
    C[i+1,1]:=-Omegax[i];
  end for;
  // entries in the last row (except first one)
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      C[2*g+2,i+1]:=C[2*g+2,i+1]-Omegax[j]*(K!Z[j,i]);
    end for;
  end for;
  // bottom left entry
  C[2*g+2,1]:=-gx;

  xt:=xtold;
  bt:=Vector(btold);

  return C,xt,bt;

end function;


//////////////////////////////////////////////////////////////
// Cached correspondence-independent local transport series //
//////////////////////////////////////////////////////////////

transport_series_ambient_format:=recformat<
  P,data,prec,N,p,g,d,K,index,xtold,btold,infpoints,omegax,Omegax,
  hecke_values,hecke_Zs,hecke_universal>;

parallel_transport_pair_ambient_format:=recformat<
  trivial,P1,P2,data,series,val,singleintegrals>;

transport_series_checkpoint:=function(A)
  C:=rec<transport_series_ambient_format | >;
  C`P:=A`P; C`prec:=A`prec; C`N:=A`N; C`p:=A`p;
  C`g:=A`g; C`d:=A`d; C`K:=A`K; C`index:=A`index;
  C`xtold:=A`xtold; C`btold:=A`btold; C`infpoints:=A`infpoints;
  C`omegax:=A`omegax; C`Omegax:=A`Omegax;
  return C;
end function;

// Recheck the audited local-expansion hypotheses on every consumer, so
// restored lean records cannot skip checks that were added after creation.
// This is a coefficient scan of already cached series; no local-coordinate or
// rational basis evaluation is repeated.
procedure QC_precision_check_transport_ambient(A)
  data:=A`data; p:=data`p; g:=data`g;
  assert A`p eq p and A`g eq g and A`N le data`N;
  assert #A`omegax eq 2*g+A`infpoints-1 and #A`Omegax eq 2*g;
  if A`P`inf or not is_bad(A`P,data) then
    v:=QC_min_coeff_valuation(A`omegax,p);
    if v lt 0 then
      error Sprintf("NOT_CERTIFIED: restored/active transport basis expansions are not p-integral (minimum valuation %o)",v);
    end if;
  end if;
  for i in [1..2*g] do
    assert IsWeaklyZero(Derivative(A`Omegax[i])+A`omegax[i]);
    assert IsZero(Coefficient(A`Omegax[i],0));
  end for;
end procedure;

transport_series_from_checkpoint:=function(C,data)
  C`data:=data;
  QC_precision_check_transport_ambient(C);
  return C;
end function;

parallel_transport_pair_checkpoint:=function(A)
  C:=rec<parallel_transport_pair_ambient_format | >;
  C`trivial:=A`trivial; C`P1:=A`P1; C`P2:=A`P2;
  if not A`trivial then
    C`series:=transport_series_checkpoint(A`series);
    C`val:=A`val; C`singleintegrals:=A`singleintegrals;
  end if;
  return C;
end function;

parallel_transport_pair_from_checkpoint:=function(C,data)
  C`data:=data;
  if not C`trivial then
    C`series:=transport_series_from_checkpoint(C`series,data);
  end if;
  return C;
end function;

transport_ambient_write_checkpoint:=procedure(prefix,base_cache,point_cache,
    to_z_cache,printlevel)
  // Stream one data-free ambient per file.  The 164 MB Coleman record must
  // not be duplicated inside every point cache.
  try
    F:=Open(prefix cat "_base.bin","w");
    WriteObject(F,parallel_transport_pair_checkpoint(base_cache)); delete F;
    for i:=1 to #point_cache do
      F:=Open(Sprintf("%o_point_%o.bin",prefix,i),"w");
      WriteObject(F,point_cache[i] cmpeq 0 select 0 else
        parallel_transport_pair_checkpoint(point_cache[i])); delete F;
    end for;
    for i:=1 to #to_z_cache do
      F:=Open(Sprintf("%o_to_z_%o.bin",prefix,i),"w");
      WriteObject(F,to_z_cache[i] cmpeq 0 select 0 else
        transport_series_checkpoint(to_z_cache[i])); delete F;
    end for;
    F:=Open(prefix cat "_point_count.bin","w");
    WriteObject(F,#point_cache); delete F;
    F:=Open(prefix cat "_to_z_count.bin","w");
    WriteObject(F,#to_z_cache); delete F;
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

transport_ambient_read_checkpoint:=function(prefix,data,printlevel)
  try
    F:=Open(prefix cat "_complete.bin","r"); complete:=ReadObject(F); delete F;
    if complete ne 1 then return false,0,[* *],[* *]; end if;
    F:=Open(prefix cat "_point_count.bin","r");
    point_count:=ReadObject(F); delete F;
    F:=Open(prefix cat "_to_z_count.bin","r");
    to_z_count:=ReadObject(F); delete F;
    F:=Open(prefix cat "_base.bin","r"); base_cache:=ReadObject(F); delete F;
    base_cache:=parallel_transport_pair_from_checkpoint(base_cache,data);
    point_cache:=[* *]; to_z_cache:=[* *];
    for i:=1 to point_count do
      F:=Open(Sprintf("%o_point_%o.bin",prefix,i),"r");
      A:=ReadObject(F); delete F;
      Append(~point_cache,A cmpeq 0 select 0 else
        parallel_transport_pair_from_checkpoint(A,data));
    end for;
    for i:=1 to to_z_count do
      F:=Open(Sprintf("%o_to_z_%o.bin",prefix,i),"r");
      A:=ReadObject(F); delete F;
      Append(~to_z_cache,A cmpeq 0 select 0 else
        transport_series_from_checkpoint(A,data));
    end for;
    if printlevel gt 0 then
      printf " Restored multipart checkpoint %o_complete.bin.\n",prefix;
    end if;
    return true,base_cache,point_cache,to_z_cache;
  catch checkpoint_error
    if assigned F then delete F; end if;
    return false,0,[* *],[* *];
  end try;
end function;

//////////////////////////////////////////////////////////////
// v15: certified modular evaluation of the basis forms      //
//////////////////////////////////////////////////////////////
//
// At a finite good point local_coord gives xt = x0+t+O(t^A).  Evaluate(f,xt)
// is then the Taylor shift f(x0+t) truncated to t^(A-1), plus O(t^A), whose
// coefficients are b_k = sum_m a_m binomial(m,k) x0^(m-k); b_k = 0 for
// k > deg f.  The transport keeps only Qt!Kt!b_k, i.e. K!b_k.  On X_ns^+(23)
// chart B the exact rational evaluation and the conversion of its
// ~10^4-digit coefficients were ~90% of the transport ambient.
//
// v15: here p^s*f (s = the p-denominator exponent of f) is reduced modulo
// p^M once per run, the Taylor shift is one matrix product modulo p^M
// against shared binomial powers of x0, and each coefficient is certified as
// in efr_transport_denominator.  If L = p^s*b_k mod p^M is nonzero and
// M-v_p(L) >= Precision(K), then v_p(b_k) = v_p(L)-s and
// b_k = L/p^s mod p^(v_p(b_k)+Precision(K)), so K!(L/p^s) is the same
// relative-precision element as K!b_k.  A coefficient that fails the test
// is computed exactly from the Taylor formula.  Output representatives are
// therefore identical to the exact path; points at infinity, bad points and
// non-polynomial entries keep the exact path.
// v15: the context keeps the basis it was reduced from (a shared reference,
// not a copy); V15TransportBasisSeries refuses it for any other basis.
V15_transport_basis_format:=recformat<p,M,required,smax,degree,d,count,rows,
  scales,degrees,basis>;

function V15TransportBasisContext(data,required : guard:=16)
  // Reduce data`basis modulo p^M once per run, M = required+smax+guard.
  // The guard digits are a starting modulus, never a precision claim.
  // Returns 0 if some entry is not a polynomial over Q.
  p:=data`p; basis:=data`basis; d:=Degree(data`Q);
  degrees:=[]; scales:=[]; coefficient_lists:=[];
  for i in [1..#basis] do
    entries:=Eltseq(basis[i]);
    if #entries ne d then return 0; end if;
    for f in entries do
      if Type(f) ne RngUPolElt or Type(BaseRing(Parent(f))) ne FldRat then
        return 0;
      end if;
      cs:=Coefficients(f);
      nonzero:=[c : c in cs | not IsZero(c)];
      Append(~degrees,Degree(f));
      Append(~scales,IsEmpty(nonzero) select 0 else
        Maximum(0,-Minimum([Valuation(c,p) : c in nonzero])));
      Append(~coefficient_lists,cs);
    end for;
  end for;
  smax:=IsEmpty(scales) select 0 else Maximum(scales);
  D:=Maximum([0] cat degrees);
  M:=required+smax+guard;
  R:=Integers(p^M);
  rows:=ZeroMatrix(R,#degrees,D+1);
  for r in [1..#degrees] do
    s:=scales[r]; scale:=R!(p^s);
    for m in [1..#coefficient_lists[r]] do
      c:=coefficient_lists[r][m];
      if IsZero(c) then continue; end if;
      // p^s*c is p-integral; reduce without forming the scaled rational.
      if Valuation(Denominator(c),p) eq 0 then
        rows[r,m]:=scale*(R!Numerator(c))/(R!Denominator(c));
      else
        rows[r,m]:=R!(p^s*c);
      end if;
    end for;
  end for;
  out:=rec<V15_transport_basis_format | p:=p, M:=M, required:=required,
    smax:=smax, degree:=D, d:=d, count:=#basis, rows:=rows, scales:=scales,
    degrees:=degrees, basis:=basis>;
  return out;
end function;

function V15SeriesIdentical(a,b)
  // Same valuation, absolute precision and coefficients: this is the whole
  // representation of a Laurent series, so later arithmetic is identical.
  if Valuation(a) ne Valuation(b) or
      AbsolutePrecision(a) ne AbsolutePrecision(b) then
    return false;
  end if;
  return &and[Coefficient(a,k) eq Coefficient(b,k) :
    k in [Valuation(a)..AbsolutePrecision(a)-1]];
end function;

function V15TransportBasisSeries(ctx,data,xt,Qt,Kt,prec,nforms)
  // Returns [Qt!Kt!Evaluate(basis[i],xt) : i in [1..nforms]] as 1 x d
  // matrices, computed modulo p^M, together with the number of
  // coefficients that needed the exact formula, or [] and a reason.
  K:=BaseRing(Kt); p:=ctx`p; d:=ctx`d; M:=ctx`M;
  if Type(K) ne FldPad or Degree(K) ne 1 or Prime(K) ne p or
      data`p ne p or Degree(data`Q) ne d then
    return [],"padic_field",0;
  end if;
  required:=Precision(K);
  // The context must come from this basis.
  // v15: compare the basis itself, not only its shape (count and degrees).
  if nforms gt ctx`count or #data`basis ne ctx`count or M-ctx`smax lt required or
      not (data`basis cmpeq ctx`basis) then
    return [],"context",0;
  end if;
  // Only xt = x0+t+O(t^prec), as local_coord returns at finite good points.
  // v15: any other absolute precision A (A < prec as well) is refused.
  A:=AbsolutePrecision(xt);
  if A lt 2 or A ne prec or Valuation(xt) lt 0 then
    return [],"local_coordinate",0;
  end if;
  x0:=Coefficient(xt,0);
  if not &and[Coefficient(xt,k) eq (k eq 1 select 1 else 0) : k in [1..A-1]] or
      (not IsZero(x0) and Valuation(x0,p) lt 0) then
    return [],"local_coordinate",0;
  end if;
  // Cheap probe of the Evaluate semantics used above: a unit series and a
  // cancelling one (valuation 2) must be the truncated Taylor shift.
  Qx:=PolynomialRing(Rationals());
  for f in [Qx.1^2+Qx.1+1,(Qx.1-x0)^2] do
    shift:=Evaluate(f,Qx.1+x0);
    expected:=Qt!(Qx![Coefficient(shift,k) : k in [0..A-1]])+O(Qt.1^A);
    if not V15SeriesIdentical(Evaluate(f,xt),expected) then
      return [],"evaluate_semantics",0;
    end if;
  end for;

  R:=Integers(p^M); D:=ctx`degree; kmax:=Minimum(D,A-1);
  // Shared powers: row m+1 holds the coefficients of (x0+t)^m below t^A.
  x0R:=R!x0;
  powers:=ZeroMatrix(R,D+1,kmax+1); powers[1,1]:=1;
  for m in [1..D] do
    for k in [0..Minimum(m,kmax)] do
      powers[m+1,k+1]:=x0R*powers[m,k+1]+(k gt 0 select powers[m,k] else 0);
    end for;
  end for;
  values:=RowSubmatrix(ctx`rows,1,nforms*d)*powers;

  basis:=data`basis; exact_coefficients:=0;
  out:=[];
  for i in [1..nforms] do
    entries:=[Qt|];
    for j in [1..d] do
      r:=(i-1)*d+j; deg:=ctx`degrees[r]; s:=ctx`scales[r];
      cs:=[Rationals()|];
      for k in [0..Minimum(deg,kmax)] do
        L:=Integers()!values[r,k+1];
        if not IsZero(L) and M-Valuation(L,p) ge required then
          Append(~cs,L/p^s);
        else
          // Not certified modulo p^M (possibly an exact zero): exact b_k.
          a:=Coefficients(basis[i][j]);
          Append(~cs,&+[Rationals()|a[m+1]*Binomial(m,k)*x0^(m-k) :
            m in [k..deg]]);
          exact_coefficients+:=1;
        end if;
      end for;
      Append(~entries,Qt!Kt!(Qt!(Qx!cs)+O(Qt.1^A)));
    end for;
    Append(~out,Matrix(Qt,1,d,entries));
  end for;
  return out,"modular",exact_coefficients;
end function;

function transport_series_ambient(P,data : prec:=0,N:=0,infpoints:=0,
    basis_context:=0)
  // Compute the local coordinate and all differential/tiny-integral series
  // that are independent of the correspondence matrix Z and residue
  // correction eta.  This is the dominant repeated work in the legacy
  // transport functions.
  // v15: infpoints (a curve invariant) and basis_context
  // (V15TransportBasisContext) are computed once per run by QCModAffine.
  // With the defaults 0 the v14 code path is used.

  x0:=P`x; Q:=data`Q; p:=data`p; basis:=data`basis; g:=data`g;
  r:=data`r; W0:=data`W0; Winf:=data`Winf;
  d:=Degree(Q); lc_r:=LeadingCoefficient(r); K:=Parent(x0);
  if IsZero(N) then N:=data`N; end if;

  v4_transport_local_coordinates:=coho_profile_start("v4_transport_local_coordinates",true);
  xt,bt,index:=local_coord(P,prec,data);
  coho_profile_end("v4_transport_local_coordinates",v4_transport_local_coordinates,true);
  xtold:=xt;
  btold:=bt;

  Qt<t>:=LaurentSeriesRing(RationalField(),prec);
  xt:=Qt!xt;
  btnew:=[Qt|];
  for i:=1 to d do
    btnew[i]:=Qt!bt[i];
  end for;
  bt:=Vector(btnew);

  Kt:=LaurentSeriesRing(K,prec);
  OK:=RingOfIntegers(K);
  OKt:=LaurentSeriesRing(OK,prec);

  if P`inf then
    xt:=1/xt;
    xt:=Qt!Kt!xt;
    Winv:=W0*Winf^(-1);
    bt:=bt*Transpose(Evaluate(Winv,xt));
    for i:=1 to d do
      bt[i]:=Qt!(Kt!bt[i]);
    end for;
  end if;

  v4_transport_denominator:=coho_profile_start("v4_transport_denominator",true);
  if P`inf or not is_bad(P,data) then
    denominator_evaluation:=coho_profile_start("transport_denominator_evaluate",true);
    denominator_input:=Evaluate(r,xt);
    coho_profile_end("transport_denominator_evaluate",denominator_evaluation,true);
    denominator_inverse:=coho_profile_start("transport_denominator_inverse",true);
    denom,denominator_fast:=efr_transport_denominator(denominator_input,Kt,Qt,p);
    coho_profile_end("transport_denominator_inverse",denominator_inverse,true);
    printf "EFR_DENOMINATOR certified_modular=%o series_precision=%o\n",
      denominator_fast,AbsolutePrecision(denominator_input);
  else
    Qp:=pAdicField(p,N);
    Qpx:=PolynomialRing(Qp);
    rQp:=Qpx!r;
    zero:=HenselLift(rQp,x0);
    sQp:=rQp div (Qpx.1-zero);
    denom:=Qt!Kt!((Qt!OKt!(xt-Coefficient(xt,0)))^(-1)*
      (Qt!Kt!(1/Evaluate(sQp,xt))));
  end if;

  coho_profile_end("v4_transport_denominator",v4_transport_denominator,true);
  v4_transport_infinity_places:=coho_profile_start("v4_transport_infinity_places",true);
  // v15: the count is a curve invariant, so a value passed in replaces the
  // per-ambient InfinitePlaces call (~59 s on rational-infinity charts).
  if infpoints eq 0 then
    FF:=fun_field(data);
    infpoints:=&+[Degree(Pinf) : Pinf in InfinitePlaces(FF)];
  end if;

  coho_profile_end("v4_transport_infinity_places",v4_transport_infinity_places,true);
  v4_transport_differential_series:=coho_profile_start("v4_transport_differential_series",true);
  derxt:=Qt!Kt!Derivative(xt);
  // v15: identical Qt!Kt!Evaluate(basis[i],xt), computed modulo p^M (see
  // V15TransportBasisSeries); anything unsupported keeps the exact path.
  modular_basis:=[];
  if not (basis_context cmpeq 0) then
    tbasis:=Cputime();
    if P`inf or is_bad(P,data) then
      modular_reason:="not_finite_good"; exact_coefficients:=0;
    else
      modular_basis,modular_reason,exact_coefficients:=
        V15TransportBasisSeries(basis_context,data,xt,Qt,Kt,prec,
          2*g+infpoints-1);
    end if;
    printf "V15_TRANSPORT_BASIS modular=%o reason=%o forms=%o exact_coefficients=%o cpu=%o\n",
      #modular_basis gt 0,modular_reason,#modular_basis,exact_coefficients,
      Cputime(tbasis);
  end if;
  omegax:=[];
  for i:=1 to 2*g+infpoints-1 do
    if i le #modular_basis then
      basisxt:=modular_basis[i];
    else
      basisxt:=Evaluate(basis[i],xt);
      for j:=1 to d do
        basisxt[1][j]:=Qt!Kt!basisxt[1][j];
      end for;
    end if;
    omegax[i]:=InnerProduct(Vector(basisxt*derxt*lc_r*denom),bt);
    omegax[i]:=Qt!Kt!omegax[i];
    // Section 4.2.2 assumes p-integral t-expansions of every basis form on
    // the disks used (good affine or infinite disks).
    if (P`inf or not is_bad(P,data)) and QC_min_coeff_valuation(omegax[i],p) lt 0 then
      error Sprintf("NOT_CERTIFIED: the expansion of basis form %o at a good point is not p-integral (minimum valuation %o)",i,QC_min_coeff_valuation(omegax[i],p));
    end if;
    assert IsZero(Coefficient(omegax[i],-1));
  end for;

  Omegax:=[-Integral(omegax[i]) : i in [1..2*g]];

  coho_profile_end("v4_transport_differential_series",v4_transport_differential_series,true);
  out:=rec<transport_series_ambient_format | >;
  out`P:=P; out`data:=data; out`prec:=prec; out`N:=N;
  out`p:=p; out`g:=g; out`d:=d; out`K:=K; out`index:=index;
  out`xtold:=xtold; out`btold:=btold; out`infpoints:=infpoints;
  out`omegax:=omegax; out`Omegax:=Omegax;
  return out;
end function;

function parallel_transport_pair_from_series(A,P2,data)
  out:=rec<parallel_transport_pair_ambient_format | >;
  P1:=A`P;
  out`trivial:=are_equal_records(P1,P2);
  out`P1:=P1; out`P2:=P2; out`data:=data;
  if out`trivial then
    return out;
  end if;
  if not lie_in_same_disk(P1,P2,data) then
    error "the points do not lie in the same residue disk";
  end if;

  out`series:=A;
  if A`index eq 0 then
    out`val:=Valuation(P2`x-P1`x);
    delta:=P2`x-P1`x;
  else
    out`val:=Valuation(P2`b[A`index]-P1`b[A`index]);
    delta:=P2`b[A`index]-P1`b[A`index];
  end if;
  out`singleintegrals:=[Evaluate(A`Omegax[i],delta) : i in [1..2*A`g]];
  return out;
end function;

function parallel_transport_pair_ambient(P1,P2,data : prec:=0,N:=0,
    infpoints:=0,basis_context:=0)
  A:=transport_series_ambient(P1,data:prec:=prec,N:=N,infpoints:=infpoints,
    basis_context:=basis_context);
  return parallel_transport_pair_from_series(A,P2,data);
end function;

// Derived algebra-valued data are not serialized with the legacy ambient
// checkpoints: they are rebuilt and certified against the current Z family.
procedure AlternativeAttachHeightSeries(~A,C,validate)
  if C cmpeq 0 then return;end if;
  if assigned A`hecke_values then
    assert A`hecke_Zs eq C`Zs;return;
  end if;
  t:=coho_profile_start("alt2_height_algebra_family",true);
  values,universal:=AlternativeHeightFamily(C,A`omegax,A`Omegax,A`K:validate:=validate);
  A`hecke_values:=values;A`hecke_Zs:=C`Zs;
  // Projected values are the cache; the universal series have no consumer.
  delete universal;
  coho_profile_end("alt2_height_algebra_family",t,true);
end procedure;

procedure AlternativeAttachHeightPair(~A,C,validate)
  if C cmpeq 0 or A`trivial then return;end if;
  series:=A`series;
  AlternativeAttachHeightSeries(~series,C,validate);A`series:=series;
end procedure;

function AlternativeTransportContraction(A,Z,method)
  if assigned A`hecke_values then
    matches:=[i:i in [1..#A`hecke_Zs]|A`hecke_Zs[i] eq Z];
    if #matches gt 0 then return A`hecke_values[matches[1]];end if;
  end if;
  return transport_bilinear_contraction(A`omegax,A`Omegax,ChangeRing(Z,A`K):method:=method);
end function;

// A cache is created inside the correspondence loop. Only this record owns
// the exact Z used for conversion. It never outlives that loop iteration.
// Retain the native parent: different local fields can occur on different disks.
V3TransportRF:=recformat<source,index,matrices,hits,uses,seconds>;
function V3TransportNew(Z,index)
  assert BaseRing(Z) cmpeq Rationals() or BaseRing(Z) cmpeq Integers();
  return rec<V3TransportRF|source:=Z,index:=index,matrices:=[* *],hits:=0,uses:=0,seconds:=0.0>;
end function;

procedure V3TransportMatrix(~cache,ambient,pair,~out)
  if pair and ambient`trivial then
    // The ordinary trivial-pair branch returns the identity before using Z.
    out:=0; return;
  end if;
  A:=pair select ambient`series else ambient;
  K:=A`K;
  error if Type(K) ne FldPad or Prime(K) ne A`p or
    Nrows(cache`source) ne 2*A`g or Ncols(cache`source) ne 2*A`g,
    "V3_TRANSPORT: field or correspondence mismatch";
  cache`uses+:=1;
  for item in cache`matrices do
    if item[1] cmpeq K and item[2] eq Precision(K) then
      out:=item[3]; cache`hits+:=1; return;
    end if;
  end for;
  tm:=Cputime();
  out:=ChangeRing(cache`source,K);
  assert BaseRing(out) cmpeq K;
  elapsed:=Cputime(tm); cache`seconds+:=elapsed;
  Append(~cache`matrices,<K,Precision(K),out>);
  printf "V3_TRANSPORT_CONVERT correspondence=%o p=%o field_precision=%o fields=%o cpu=%o\n",
    cache`index,A`p,Precision(K),#cache`matrices,elapsed;
end procedure;

function V3DirectContraction(A,ZK)
  // Same scalar reference as AlternativeHeightPadicFamily's fallback.
  // Use the actual K with its native coefficients and t-adic support.
  assert BaseRing(ZK) cmpeq A`K and Ncols(ZK) eq #A`Omegax;
  return AlternativeHeightScalar(A`omegax,A`Omegax,ZK);
end function;

function parallel_transport_from_ambient(Amb,Z,eta : N:=0,
    contraction_method:="batched",v3_direct:=false)
  data:=Amb`data;
  if IsZero(N) then N:=data`N; end if;
  g:=data`g;
  if Amb`trivial then
    return IdentityMatrix(Parent(Amb`P1`x),2*g+2),data`N;
  end if;

  A:=Amb`series;
  QC_precision_check_transport_ambient(A);
  p:=A`p; K:=A`K; prec:=A`prec;
  omegax:=A`omegax; Omegax:=A`Omegax; infpoints:=A`infpoints;
  ZK:=v3_direct select Z else ChangeRing(Z,K);
  v4_transport_contraction:=coho_profile_start("v4_transport_contraction",true);
  dgx:=v3_direct select V3DirectContraction(A,ZK) else AlternativeTransportContraction(A,Z,contraction_method);
  for i:=1 to infpoints-1 do
    dgx:=dgx-eta[i]*omegax[2*g+i];
  end for;

  coho_profile_end("v4_transport_contraction",v4_transport_contraction,true);
  v4_transport_precision_bound:=coho_profile_start("v4_transport_precision_bound",true);
  val_eta:=Min([0] cat [Valuation(c,p) : c in Eltseq(eta)]);
  maxpoleorder:=-Valuation(dgx);
  maxdegree:=Degree(dgx);
  Ndouble:=Integers()!tiny_integral_prec(
    prec,1,maxpoleorder,maxdegree,maxdegree,Amb`val,data:
    N:=N+Min(val_eta,-flog(p,N)),log_factor:=2,tail_val:=val_eta);
  Ndouble:=Integers()!Minimum([Ndouble,QC_point_precision(Amb`P1,p),QC_point_precision(Amb`P2,p)]);

  coho_profile_end("v4_transport_precision_bound",v4_transport_precision_bound,true);
  v4_transport_integrate_evaluate_assemble:=coho_profile_start("v4_transport_integrate_evaluate_assemble",true);
  gx:=Integral(dgx);
  if A`index eq 0 then
    delta:=Amb`P2`x-Amb`P1`x;
  else
    delta:=Amb`P2`b[A`index]-Amb`P1`b[A`index];
  end if;
  doubleintegral:=Evaluate(gx,delta);

  C:=IdentityMatrix(pAdicField(p,Ndouble),2*g+2);
  for i:=1 to 2*g do
    C[i+1,1]:=-Amb`singleintegrals[i];
  end for;
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      C[2*g+2,i+1]:=C[2*g+2,i+1]-
        Amb`singleintegrals[j]*ZK[j,i];
    end for;
  end for;
  C[2*g+2,1]:=-doubleintegral;
  coho_profile_end("v4_transport_integrate_evaluate_assemble",v4_transport_integrate_evaluate_assemble,true);
  return C,Ndouble;
end function;

function parallel_transport_to_z_from_ambient(A,Z,eta :
    contraction_method:="batched",v3_direct:=false)
  QC_precision_check_transport_ambient(A);
  g:=A`g; K:=A`K; omegax:=A`omegax; Omegax:=A`Omegax;
  ZK:=v3_direct select Z else ChangeRing(Z,K);
  v4_transport_contraction:=coho_profile_start("v4_transport_contraction",true);
  dgx:=v3_direct select V3DirectContraction(A,ZK) else AlternativeTransportContraction(A,Z,contraction_method);
  for i:=1 to A`infpoints-1 do
    dgx:=dgx-eta[i]*omegax[2*g+i];
  end for;
  coho_profile_end("v4_transport_contraction",v4_transport_contraction,true);
  v4_transport_integrate_assemble_series:=coho_profile_start("v4_transport_integrate_assemble_series",true);
  gx:=Integral(dgx);

  C:=IdentityMatrix(Parent(gx),2*g+2);
  for i:=1 to 2*g do
    C[i+1,1]:=-Omegax[i];
  end for;
  for i:=1 to 2*g do
    for j:=1 to 2*g do
      C[2*g+2,i+1]:=C[2*g+2,i+1]-Omegax[j]*ZK[j,i];
    end for;
  end for;
  C[2*g+2,1]:=-gx;
  coho_profile_end("v4_transport_integrate_assemble_series",v4_transport_integrate_assemble_series,true);
  return C,A`xtold,Vector(A`btold);
end function;


height:=function(Phi,betafil,gammafil,splitting,data)

  // This function computes the local p-adic height at p of a 
  // filtered phi-module given its Frobenius 
  // matrix Phi and splitting of the Hodge filtration determined by gamma_fil, beta_fil.


  p:=data`p; g:=data`g;

  S:=BaseRing(Phi);
  splitting:=ChangeRing(splitting,S);

  betafil    := Vector(S,[0 : i in [1..g]] cat Eltseq(betafil));
  gammafil   := S!gammafil;
  alpha1g    := Vector(S,g,[Phi[i+1,1]:i in [1..g]]);
  alpha      := Vector(S,2*g,[Phi[i+1,1]:i in [1..2*g]]);
  split_alpha := alpha1g*Transpose(splitting);
  s1alphaphi := ChangeRing(split_alpha,S);
  s2alphaphi := alpha-split_alpha;
  gammaphi   := Phi[2*g+2,1];
  betaphi    := Vector(S,2*g,[Phi[2*g+2,i+1]:i in [1..2*g]]);
  //print "betaphi = ", betaphi;
  return gammaphi-gammafil-DotProduct(s1alphaphi,betaphi)-DotProduct(s2alphaphi,betafil);

end function;


E1_tensor_E2:=function(Phi,betafil,changebasis,data,Salpha)

  changebasis:=ChangeRing(changebasis,Salpha);
  g:=data`g;
  E1 := Vector(Salpha,[Phi[i,1] : i in [2..g+1]])*changebasis; 
  E2 := Vector(Salpha,[Phi[2*g+2,g+1+j] - betafil[j] : j in [1..g]])*changebasis;

  return &+[E1[i]*Salpha.1^(i-1) : i in [1..g]] * &+[E2[i]*Salpha.1^(i-1) : i in [1..g]], E1, E2;

end function;


expand_algebraic_function:=function(P,g,data,N,prec)

  // expands the algebraic function g with respect to the chosen parameter at P.
  // the parameter is the same as in parallel_transport_to_z.

  p:=data`p;
  xt,bt,index:=local_coord(P,prec,data); 

  Qt<t>:=LaurentSeriesRing(pAdicField(p,N),prec);
  xt:=Qt!xt;
  bt:=[Qt!bt[i]:i in [1..#bt]];
  return &+[Evaluate(g[i],xt)*bt[i]:i in [1..NumberOfColumns(g)]];
end function;



function height_coefficients(divisors, intersections, local_CG_heights_p, data)
  // TODO: arbitrary g

  local_CG_heights_away := [ ];
  p := data`p;
  g := data`g;
  if g ne 2 then
    error "Only genus 2 currently implemented";
  end if;
  Qp := pAdicField(p, data`N);

  for i := 1 to #intersections do
   local_CG_heights_away[i] := IsEmpty(intersections[i]) select 0
           else &+[Log(Qp!t[1])*t[2] : t in intersections[i] | t[1] ne p];
  end for;

  heights_basis := [local_CG_heights_p[i] + local_CG_heights_away[i] : i in [1..#local_CG_heights_p]];

  n := g*(g+1) div 2;
  M := ZeroMatrix(Parent(divisors[1,1,1,1]), n, n);

  integrals := [coleman_integrals_on_basis_divisors(t[2], t[1], data) : t in divisors];
  M[1,1] := integrals[1,1]*integrals[1,1];
  M[1,2] := 1/2*(integrals[1,1]*integrals[1,2]+integrals[1,1]*integrals[1,2]);
  M[1,3] := integrals[1,2]*integrals[1,2];
  M[2,1] := integrals[1,1]*integrals[2,1];
  M[2,2] := 1/2*(integrals[1,1]*integrals[2,2]+integrals[2,1]*integrals[1,2]);
  M[2,3] := integrals[1,2]*integrals[2,2];
  M[3,1] := integrals[2,1]*integrals[2,1];
  M[3,2] := 1/2*(integrals[2,1]*integrals[2,2]+integrals[2,1]*integrals[2,2]);
  M[3,3] := integrals[2,2]*integrals[2,2];

  assert Determinant(M) ne 0;
  heights_vector := Matrix(BaseRing(M),n, 1, heights_basis);

  alphas := Eltseq(M^-1*heights_vector);
  return [[alphas[1], alphas[2]], [0, alphas[3]]];
end function;



function new_height_coefficients(divisors, intersections, factors, local_CG_heights_p, data)
  // TODO: arbitrary g
  // Same as height_coefficients, but allow more general divisors.


  g := data`g;
  if g ne 2 then
    error "Only genus 2 currently implemented";
  end if;

  p := data`p;
  Qp := pAdicField(p, data`N);

  local_CG_heights_away := [ ];
  for i := 1 to #intersections do
   local_CG_heights_away[i] := IsEmpty(intersections[i]) select 0
           else &+[Log(Qp!t[1])*t[2] : t in intersections[i] | t[1] ne p];
  end for;

  factors1, factors2 := Explode(factors);
  heights_basis := [local_CG_heights_p[i] - local_CG_heights_away[i] : i in [1..#local_CG_heights_p]];
  h1 := heights_basis[1]/(factors1[1,1]*factors2[1,1]);
  h2 := heights_basis[2]/(factors1[1,2]*factors2[1,2]);
  h3 := heights_basis[3]/(factors1[2,2]*factors2[2,2]);
  regulator := h1*h3-h2^2;

  n := g*(g+1) div 2;
  M := ZeroMatrix(Parent(divisors[1,1,1,1]), n, n);

  
  integrals := [coleman_integrals_on_basis_divisors(t[2], t[1], data) : t in divisors];
  integrals[1,1] /:= factors1[1,1];
  integrals[1,2] /:= factors1[1,1];
  integrals[2,1] /:= factors2[2,2];
  integrals[2,2] /:= factors2[2,2];

  M[1,1] := integrals[1,1]*integrals[1,1];
  M[1,2] := 1/2*(integrals[1,1]*integrals[1,2]+integrals[1,1]*integrals[1,2]);
  M[1,3] := integrals[1,2]*integrals[1,2];
  M[2,1] := integrals[1,1]*integrals[2,1];
  M[2,2] := 1/2*(integrals[1,1]*integrals[2,2]+integrals[2,1]*integrals[1,2]);
  M[2,3] := integrals[1,2]*integrals[2,2];
  M[3,1] := integrals[2,1]*integrals[2,1];
  M[3,2] := 1/2*(integrals[2,1]*integrals[2,2]+integrals[2,1]*integrals[2,2]);
  M[3,3] := integrals[2,2]*integrals[2,2];

  assert Determinant(M) ne 0;  // Points should be independent
  heights_vector := Matrix(BaseRing(M),n, 1, [h1,h2,h3]);

  alphas := Eltseq(M^-1*heights_vector);
  return [[alphas[1], alphas[2]], [0, alphas[3]]], regulator;
end function;

load "height_calculations/shared_coordinates.m";
