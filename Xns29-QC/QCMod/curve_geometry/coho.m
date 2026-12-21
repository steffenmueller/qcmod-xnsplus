load "curve_geometry/exact_linear_algebra.m";

mat_W0:=function(Q)

  // Compute the matrix W0 using MaximalOrderFinite

  Qt:=RationalFunctionField(RationalField());
  K:=ext<Qt|Q>;
  b0:=Basis(MaximalOrderFinite(K));
  d:=Degree(Q);
  mat:=ZeroMatrix(Qt,d,d);
  for i:=1 to d do
    for j:=1 to d do
      mat[i,j]:=Eltseq(K!b0[i])[j];
    end for;
  end for;
  return mat;

end function;


mat_Winf:=function(Q);

  // Compute the matrix Winf using MaximalOrderFinite

  Qt:=RationalFunctionField(RationalField());
  Qty:=PolynomialRing(Qt);
  Qnew:=Qty!0;
  C:=Coefficients(Q);
  for i:=1 to #C do
    Qnew:=Qnew+Evaluate(C[i],1/Qt.1)*Qty.1^(i-1);
  end for;
  Q:=Qnew;
  K:=ext<Qt|Q>;
  binf:=Basis(MaximalOrderFinite(K));
  d:=Degree(Q);
  mat:=ZeroMatrix(Qt,d,d);
  for i:=1 to d do
    for j:=1 to d do
      mat[i,j]:=Eltseq(K!binf[i])[j];
    end for;
  end for;
  return Evaluate(mat,1/Qt.1);

end function;


ddx:=function(f)

  // Differentiate polynomial f(x)(y) with respect to x.

  C:=Coefficients(f);
  for i:=1 to #C do
    C[i]:=Derivative(C[i]);
  end for;
  return Parent(f)!C;
end function;


ddx_mat:=function(A)

  // Differentiate matrix of rational functions.

  for i:=1 to NumberOfRows(A) do
    for j:=1 to NumberOfColumns(A) do
      A[i,j]:=Derivative(A[i,j]);
    end for;
  end for;
  return A;
end function;


ddx_vec:=function(v)

  // Differentiate vector of rational functions.

  for i:=1 to #Eltseq(v) do
    v[i]:=Derivative(v[i]);
  end for;
  return v;
end function;


reduce_mod_Q_exact:=function(f,Q)

  // Eliminate powers of y >= d_x.

  while Degree(f) gt Degree(Q)-1 do
    f:=f-LeadingCoefficient(f)*(Parent(f).1)^(Degree(f)-Degree(Q))*Q;
  end while;
  return f;
end function;


polys_to_vec:=function(polys,degx);

  // Converts a sequence of polynomials to a vector  

  dim:=#polys*(degx+1);
  v:=[];
  cnt:=1;
  for i:=1 to #polys do
    for j:=0 to degx do
      v[cnt]:=Coefficient(polys[i],j);
      cnt:=cnt+1;
    end for;
  end for;

  V:=VectorSpace(RationalField(),dim);

  return V!v;
end function;



ram:=function(J0,Jinf)

  // Return the maximum finite and infinite ramification
  // indices, given the matrices J0, Jinf.

  d:=NumberOfRows(Jinf);
  
  e_list:=[];
  for i:=1 to #J0 do
    for j:=1 to d do
      e_list:=Append(e_list,Denominator(RationalField()!J0[i][j,j]));
    end for;
  end for;
  if #e_list gt 0 then
    e_0:=Maximum(e_list);
  else
    e_0:=0;
  end if;
  
  e_list:=[];
  for i:=1 to d do
    e_list:=Append(e_list,Denominator(RationalField()!Jinf[i,i]));
  end for;
  e_inf:=Maximum(e_list);

  return e_0,e_inf;
end function;


con_mat:=function(Q,Delta,s)

  // Compute the matrix G.

  d:=Degree(Q);
  Qx<x>:=RationalFunctionField(RationalField());
  Qxy<y>:=PolynomialRing(Qx);
  
  Delta:=Qx!Delta;
  Q:=Qxy!Q;
  s:=Qxy!s;

  list:=[];
  list[1]:=Qxy!0;
  for i:=2 to d do
    list[i]:=-(i-1)*y^(i-2)*(s/Delta)*ddx(Q);
  end for;
  for i:=1 to #list do
    list[i]:=reduce_mod_Q_exact(list[i],Q);
  end for;
  G:=ZeroMatrix(Qx,d,d);
  for i:=1 to d do
    for j:=1 to d do
      G[i,j]:=Coefficient(list[i],j-1); // G acts on the right on row vectors
    end for;
  end for;
  return(G);

end function;


jordan_inf:=function(Ginf)

  // Compute Jordan form of residue matrix at infinity

  res_Ginf:=-Evaluate((1/Parent(Ginf[1,1]).1)*Evaluate(Ginf,1/Parent(Ginf[1,1]).1),0);
  Jinf,Tinf:=JordanForm(res_Ginf);
  return Jinf,Tinf,Tinf^(-1);  
end function;


jordan_0:=function(r,G0)

  // Compute Jordan forms of residue matrices at finite points

  Qx<x>:=PolynomialRing(RationalField());
  r:=Qx!r;
  fac:=Factorization(r);
  J0:=[**];
  T0:=[**];
  T0inv:=[**];
  for i:=1 to #fac do
    if Degree(fac[i][1]) eq 1 then
      K:=RationalField();
      s:=-Evaluate(fac[i][1],0);
    else
      K<s>:=NumberField(fac[i][1]); 
    end if;
    res_G0:=Evaluate(G0*r/Derivative(r),s);
    J,T:=JordanForm(res_G0);
    J0:=Append(J0,J);
    T0:=Append(T0,T);
    T0inv:=Append(T0inv,T^(-1));
  end for;
  return J0,T0,T0inv;
end function;


ord_0:=function(f)

  // Compute ord_0(f), where f is a rational function.

  return Valuation(Numerator(f))-Valuation(Denominator(f));
end function;


ord_0_mat:=function(A)

  // Compute ord_0(A), where A is a matrix of rational functions.

  v:=ord_0(A[1,1]);
  for i:=1 to NumberOfRows(A) do
    for j:=1 to NumberOfColumns(A) do
      if ord_0(A[i,j]) lt v then
        v:=ord_0(A[i,j]);
      end if;
    end for;
  end for;
  return v;
end function;


ord_r:=function(f,r)

  // Compute ord_r(f), where f is a rational function

  if f eq 0 then
    return Infinity();
  end if;
  Qx<x>:=PolynomialRing(RationalField());
  r:=Qx!r;
  fac:=Factorization(r);
  vlist:=[];
  for i:=1 to #fac do
    v:=0;
    while (Numerator(f) mod fac[i][1] eq 0) do
      f:=f/fac[i][1];
      v:=v+1;
    end while;
    while (Denominator(f) mod fac[i][1] eq 0) do
      f:=f*fac[i][1];
      v:=v-1;
    end while;
    vlist:=Append(vlist,v);
  end for; 
  min:=Minimum(vlist);
  return min;
end function;


ord_r_mat:=function(A,r)

  // Compute ord_r(A), where A is matrix of rational functions

  v:=ord_r(A[1,1],r);
  for i:=1 to NumberOfRows(A) do
    for j:=1 to NumberOfColumns(A) do
      if ord_r(A[i,j],r) lt v then
        v:=ord_r(A[i,j],r);
      end if;
    end for;
  end for;
  return v;
end function;


ord_inf:=function(f)

  // Compute ord_inf(f), where f is a rational function.

  return -Degree(Numerator(f))+Degree(Denominator(f));
end function;


ord_inf_mat:=function(A);

  // Compute ord_inf(A), where A is a matrix of rational functions.

  v:=ord_inf(A[1,1]);
  for i:=1 to NumberOfRows(A) do
    for j:=1 to NumberOfColumns(A) do
      if ord_inf(A[i,j]) lt v then
        v:=ord_inf(A[i,j]);
      end if;
    end for;
  end for;
  return v;
end function;


res_0:=function(w,Q,r,J0,T0inv)

  // Compute res_0(\sum w_i b^0_i dx/r).

  d:=Degree(Q);
  Qx<x>:=PolynomialRing(RationalField());
  r:=Qx!r;
  fac:=Factorization(r);
  res_list:=[];
  for i:=1 to #fac do
    if Degree(fac[i][1]) eq 1 then
      s:=Parent(T0inv[i][1,1])!(-Coefficient(fac[i][1],0));
    else
      s:=Parent(T0inv[i][1,1]).1;
    end if;
    v:=Vector(Evaluate(w,s));
    v:=v*T0inv[i];
    for j:=1 to d do
      if J0[i][j,j] eq 0 then
        res_list:=res_list cat Eltseq(v[j]);
      end if;
    end for; 
  end for;  

  return Vector(res_list);

end function;


val_Qttinv_d:=function(v)

  // Compute the valuation of an element of Q[t,1/t]^d.  

  val:=Valuation(v[1]);
  for i:=2 to #Eltseq(v) do
    if Valuation(v[i]) lt val then
      val:=Valuation(v[i]);
    end if;
  end for;
  return val;
end function;


res_inf:=function(w,Q,r,W0,Winf,Ginf,Jinf,Tinfinv)

  // Compute res_inf(\sum w_i b^0_i dx/r).

  d:=Degree(Q);
  degr:=Degree(r);
  Qd:=RSpace(RationalField(),d);
  Qttinv<t>:=LaurentSeriesRing(RationalField());
  Qttinvd:=RSpace(Qttinv,d);
  
  W:=Winf*W0^(-1);
  Winv:=W^(-1);
  w:=Qttinvd!Evaluate(w,t^(-1));
  w:=w*Evaluate(Winv,t^(-1));

  res_Ginf:=-Evaluate((1/Parent(Winf[1,1]).1)*Evaluate(Ginf,1/Parent(Winf[1,1]).1),0);

  // reduce to a cohomologous 1-form that is logarithmic at all points lying over x=inf:

  while val_Qttinv_d(w) lt -degr+1 do
    m:=-val_Qttinv_d(w)-degr+1;
    mat:=res_Ginf-m*IdentityMatrix(RationalField(),d);
    rhs:=Qd!0;
    for i:=1 to d do
      rhs[i]:=rhs[i]+Coefficient(-w[i],-m-degr+1)/LeadingCoefficient(r);
    end for;
    vbar:=rhs*mat^(-1);
    w:=w-ChangeRing(vbar,Qttinv)*t^(-m)*Evaluate(r*Ginf,t^(-1))-Evaluate(r,1/t)*m*t^(1-m)*ChangeRing(vbar,Qttinv);  
  end while;

  // now sum w_i b^{inf}_i dx/r is logarithmic at all points lying over x=inf

  w:=w*t^(degr-1);
  v:=Qd!0;
  for i:=1 to d do
    v[i]:=Coefficient(w[i],0);
  end for;

  // project v onto the eigenspace of res_Ginf of eigenvalue 0 

  v:=v*Tinfinv;
  res_list:=[];
  for i:=1 to d do
    if Jinf[i,i] eq 0 then
      res_list:=Append(res_list,v[i]);
    end if;
  end for;

  return Vector(res_list);
end function;


cohomology_pivot_index:=function(v)
  for i:=1 to #Eltseq(v) do
    if not IsZero(v[i]) then return i; end if;
  end for;
  return 0;
end function;


cohomology_echelon_complement:=function(V,U : validate:=false,ambient:=false)
  // Basis(V) and Basis(U) are canonical echelon bases.  For U <= V, the
  // pivot columns of U are a subset of those of V.  The rows of Basis(V)
  // whose pivots are not used by U therefore give a direct complement.
  // This avoids the additional rational coordinate solve performed by the
  // generic Complement intrinsic; on the large X_ns(23) E0 spaces that
  // solve dominates basis construction.
  pivots_U:={Integers() | cohomology_pivot_index(u) : u in Basis(U)};
  A:=ambient select Generic(V) else V;
  complement_basis:=[A | v : v in Basis(V) |
    not (cohomology_pivot_index(v) in pivots_U)];
  C:=sub<A | complement_basis>;
  if validate then
    if not (U subset V) then
      error "Fast complement requires its second space to be a subspace of the first";
    end if;
    if Dimension(U)+Dimension(C) ne Dimension(V) or
        Dimension(U meet C) ne 0 then
      error "Echelon-pivot complement validation failed";
    end if;
  end if;
  return C;
end function;

cohomology_kernel_on_subspace:=function(U,M : validate:=false)
  // u=a*B lies in ker(M) exactly when a*(B*M)=0.
  // Work in dim(U) coordinates and then recover the canonical ambient basis.
  assert Degree(U) eq Nrows(M);
  if Dimension(U) eq 0 or Ncols(M) eq 0 then return U; end if;
  B:=BasisMatrix(U);
  K:=Kernel(B*M);
  out:=RowSpace(BasisMatrix(K)*B);
  if validate then
    assert out eq (U meet Kernel(M));
  end if;
  return out;
end function;

cohomology_pivot_complement_rows:=function(V,U)
  A:=Generic(V);
  pivots_U:={Integers() | cohomology_pivot_index(v) : v in Basis(U)};
  return [A | v : v in Basis(V) | cohomology_pivot_index(v) notin pivots_U];
end function;

cohomology_complement_from_rows:=function(V,rows : validate:=false)
  // For an echelon basis B, coefficients of v in V are v at B's pivots.
  // Only the pivot set of the smaller coordinate span is needed.
  vb:=Basis(V);
  pivots:=[cohomology_pivot_index(v) : v in vb];
  coords:=ZeroMatrix(BaseRing(V),#rows,#vb);
  for i:=1 to #rows do
    for j:=1 to #vb do coords[i,j]:=rows[i][pivots[j]]; end for;
  end for;
  Uc:=RowSpace(coords);
  used:={Integers() | cohomology_pivot_index(v) : v in Basis(Uc)};
  A:=Generic(V);
  out:=[A | vb[i] : i in [1..#vb] | i notin used];
  if validate then
    U:=sub<A | rows>;
    assert U subset V;
    assert out eq Basis(cohomology_echelon_complement(V,U : validate:=true,ambient:=true));
  end if;
  return out;
end function;

cohomology_sum_complement_rows:=function(V,U,extra : validate:=false)
  // U is already echelon. Reduce only the new rows modulo U, retaining only
  // free pivot coordinates of V; the old pivots survive in the sum.
  vb:=Basis(V); ub:=Basis(U); K:=BaseRing(V);
  vp:=[cohomology_pivot_index(v) : v in vb];
  up:=[cohomology_pivot_index(u) : u in ub];
  free:=[i : i in [1..#vb] | vp[i] notin up];
  left:=ZeroMatrix(K,#extra,#up);
  right:=ZeroMatrix(K,#up,#free);
  residual:=ZeroMatrix(K,#extra,#free);
  for i:=1 to #extra do
    for j:=1 to #up do left[i,j]:=extra[i][up[j]]; end for;
    for j:=1 to #free do residual[i,j]:=extra[i][vp[free[j]]]; end for;
  end for;
  for i:=1 to #up do
    for j:=1 to #free do right[i,j]:=ub[i][vp[free[j]]]; end for;
  end for;
  residual-:=left*right;
  used:={Integers() | cohomology_pivot_index(v) : v in Basis(RowSpace(residual))};
  A:=Generic(V);
  out:=[A | vb[free[j]] : j in [1..#free] | j notin used];
  if validate then
    assert U subset V;
    total:=sub<A | ub cat extra>;
    assert total subset V;
    assert out eq Basis(cohomology_echelon_complement(V,total : validate:=true,ambient:=true));
  end if;
  return out;
end function;


cohomology_horizontal_join:=function(mats)
  if #mats eq 0 then error "Cannot join an empty sequence of matrices"; end if;
  joined:=mats[1];
  for i:=2 to #mats do
    joined:=HorizontalJoin(joined,mats[i]);
  end for;
  return joined;
end function;


coho_profile_start:=function(stage,enabled)
  if enabled then printf "EF_PROFILE stage=%o event=start\n",stage; end if;
  return <Cputime(),Realtime()>;
end function;

coho_profile_end:=procedure(stage,started,enabled)
  if enabled then
    printf "EF_PROFILE stage=%o event=end cpu=%o wall=%o\n",
      stage,Cputime()-started[1],Realtime()-started[2];
  end if;
end procedure;

coho_profiled_kernel_from_rows:=function(B,M,label,profile)
  timer:=coho_profile_start(label cat "_multiply",profile);
  C:=B*M;
  coho_profile_end(label cat "_multiply",timer,profile);
  timer:=coho_profile_start(label cat "_kernel",profile);
  K:=BasisMatrix(Kernel(C));
  coho_profile_end(label cat "_kernel",timer,profile);
  timer:=coho_profile_start(label cat "_lift",profile);
  lifted:=K*B;
  coho_profile_end(label cat "_lift",timer,profile);
  timer:=coho_profile_start(label cat "_echelon",profile);
  out:=RowSpace(lifted);
  coho_profile_end(label cat "_echelon",timer,profile);
  return out;
end function;

coho_primitive_constraint_columns:=function(M)
  // Nonzero column scalings and removal of zero columns preserve the row kernel.
  if BaseRing(M) cmpne Rationals() or Nrows(M) eq 0 then return M; end if;
  columns:=[RSpace(Integers(),Nrows(M))|];
  for j:=1 to Ncols(M) do
    den:=Lcm([Denominator(M[i,j]) : i in [1..Nrows(M)]]);
    values:=[Integers()|den*M[i,j] : i in [1..Nrows(M)]];
    content:=Gcd(values);
    if content ne 0 then
      Append(~columns,Vector(Integers(),[v div content : v in values]));
    end if;
  end for;
  if #columns eq 0 then return ZeroMatrix(Rationals(),Nrows(M),0); end if;
  return ChangeRing(Transpose(Matrix(columns)),Rationals());
end function;

coho_primitive_row_kernel:=function(M)
  if BaseRing(M) cmpne Rationals() or Nrows(M) eq 0 or Ncols(M) eq 0 then
    return BasisMatrix(Kernel(M));
  end if;
  scales:=[Rationals()|];
  A:=ZeroMatrix(Rationals(),Nrows(M),Ncols(M));
  for i:=1 to Nrows(M) do
    den:=Lcm([Denominator(M[i,j]) : j in [1..Ncols(M)]]);
    values:=[Integers()|den*M[i,j] : j in [1..Ncols(M)]];
    content:=Gcd(values);
    scale:=content eq 0 select Rationals()!1 else den/content;
    Append(~scales,scale);
    for j:=1 to Ncols(M) do A[i,j]:=scale*M[i,j]; end for;
  end for;
  out:=BasisMatrix(Kernel(A));
  // ker(D*M)*D = ker(M); diagonal scaling preserves reduced pivot zeros.
  for i:=1 to Nrows(out) do
    pivot:=cohomology_pivot_index(out[i]);
    for j:=1 to Ncols(out) do
      if not IsZero(out[i,j]) then out[i,j]*:=scales[j]/scales[pivot]; end if;
    end for;
  end for;
  return out;
end function;

coho_restricted_kernel:=function(U,M : primitive_columns:=false,primitive_rows:=false,
    validate:=false,profile:=false,label:="h1_constraint")
  assert Degree(U) eq Nrows(M);
  if Dimension(U) eq 0 or Ncols(M) eq 0 then return U; end if;
  B:=BasisMatrix(U);
  timer:=coho_profile_start(label cat "_multiply",profile);
  C:=B*M;
  coho_profile_end(label cat "_multiply",timer,profile);
  if primitive_columns then
    timer:=coho_profile_start(label cat "_primitive_columns",profile);
    C:=coho_primitive_constraint_columns(C);
    coho_profile_end(label cat "_primitive_columns",timer,profile);
  end if;
  timer:=coho_profile_start(label cat "_kernel",profile);
  K:=primitive_rows select coho_primitive_row_kernel(C) else BasisMatrix(Kernel(C));
  coho_profile_end(label cat "_kernel",timer,profile);
  timer:=coho_profile_start(label cat "_lift",profile);
  lifted:=K*B;
  coho_profile_end(label cat "_lift",timer,profile);
  timer:=coho_profile_start(label cat "_space",profile);
  out:=RowSpace(lifted);
  coho_profile_end(label cat "_space",timer,profile);
  if validate then
    assert BasisMatrix(out) eq BasisMatrix(U meet Kernel(M));
    assert BasisMatrix(out) eq lifted;
  end if;
  return out;
end function;

coho_shared_constraints:=function(U,A,L,I : primitive_columns:=false,
    primitive_rows:=false,validate:=false,profile:=false,lift:=true,
    native_logarithmic:=false)
  B:=BasisMatrix(U);
  timer:=coho_profile_start("h1_shared_constraint_maps",profile);
  BA:=B*A; BL:=B*L; BI:=B*I;
  coho_profile_end("h1_shared_constraint_maps",timer,profile);
  timer:=coho_profile_start("h1_shared_constraint_regular",profile);
  if primitive_columns then BA:=coho_primitive_constraint_columns(BA); end if;
  regular:=primitive_rows select RowSpace(coho_primitive_row_kernel(BA)) else Kernel(BA);
  coho_profile_end("h1_shared_constraint_regular",timer,profile);
  c:=coho_restricted_kernel(regular,BI : primitive_columns:=primitive_columns,
    primitive_rows:=primitive_rows,validate:=validate,profile:=profile,label:="h1_shared_cocycles");
  l:=coho_restricted_kernel(regular,BL : primitive_columns:=primitive_columns,
    primitive_rows:=primitive_rows and not native_logarithmic,
    validate:=validate,profile:=profile,label:="h1_shared_logarithmic");
  f:=coho_restricted_kernel(l,BI : primitive_columns:=primitive_columns,
    primitive_rows:=primitive_rows,validate:=validate,profile:=profile,label:="h1_shared_firstkind");
  if not lift and not validate then return c,l,f; end if;
  timer:=coho_profile_start("h1_shared_constraint_lift",profile);
  // Solve every constraint in the same coordinates; lift only the final spaces.
  cocyc:=RowSpace(BasisMatrix(c)*B);
  logarithmic:=RowSpace(BasisMatrix(l)*B);
  firstkind:=RowSpace(BasisMatrix(f)*B);
  coho_profile_end("h1_shared_constraint_lift",timer,profile);
  if validate then
    assert BasisMatrix(cocyc) eq BasisMatrix(U meet Kernel(HorizontalJoin(A,I)));
    assert BasisMatrix(logarithmic) eq BasisMatrix(U meet Kernel(HorizontalJoin(A,L)));
    assert BasisMatrix(firstkind) eq BasisMatrix(logarithmic meet Kernel(I));
  end if;
  if not lift then return c,l,f; end if;
  return cocyc,logarithmic,firstkind;
end function;

coho_lift_selected_rows:=function(rows,B)
  A:=RSpace(BaseRing(B),Ncols(B));
  if #rows eq 0 then return [A|]; end if;
  return [A|v : v in RowSequence(Matrix(rows)*B)];
end function;

coho_lifted_sum_complement_rows:=function(V,U,extra,B : validate:=false)
  // Canonical pivot order is preserved under the coordinate embedding a -> a*B.
  pivots:=[cohomology_pivot_index(v) : v in RowSequence(B)];
  free:=cohomology_sum_complement_rows(VectorSpace(BaseRing(B),Nrows(B)),U,extra :
    validate:=validate);
  unused:={cohomology_pivot_index(v) : v in free};
  used:={pivots[i] : i in [1..Nrows(B)] | i notin unused};
  out:=[Generic(V)|v : v in Basis(V) | cohomology_pivot_index(v) notin used];
  if validate then
    ambientU:=RowSpace(BasisMatrix(U)*B);
    ambientExtra:=coho_lift_selected_rows(extra,B);
    assert out eq cohomology_sum_complement_rows(V,ambientU,ambientExtra : validate:=true);
  end if;
  return out;
end function;

// Optional experiment callbacks keep recovery I/O outside the arithmetic.
coho_checkpoint_read:=function(checkpoint,stage)
  if #checkpoint eq 0 then return false,0; end if;
  reader:=checkpoint[1];
  value:=reader(stage);
  return value[1],value[2];
end function;

coho_checkpoint_write:=procedure(checkpoint,stage,value)
  if #checkpoint eq 0 then return; end if;
  writer:=checkpoint[2];
  ignored:=writer(stage,value);
end procedure;

coho_complement_block_inverse:=function(M,nfirst,nmiddle,nunit :
    modular:=false,validate:=false,profile:=false,checkpoint:=[* *],selected_only:=false)
  K:=BaseRing(M); n:=Nrows(M);
  assert n eq Ncols(M) and Minimum([nfirst,nmiddle,nunit]) ge 0;
  assert nfirst+nmiddle+nunit le n;
  if n eq 0 then return M; end if;
  restored,result:=coho_checkpoint_read(checkpoint,selected_only select "inverse_selected" else "inverse");
  if restored then
    expected:=selected_only select n-nmiddle-nunit else n;
    assert BaseRing(result) eq K and Nrows(result) eq n and Ncols(result) eq expected;
    if validate then
      columns:=selected_only select ([1..nfirst] cat [nfirst+nmiddle+nunit+1..n]) else [1..n];
      assert M*result eq ColumnSubmatrix(IdentityMatrix(K,n),columns);
    end if;
    return result;
  end if;
  timer:=coho_profile_start("h1_inverse_blocks",profile);
  middle:=[Integers()|nfirst+1..nfirst+nmiddle];
  units:=[Integers()|nfirst+nmiddle+1..nfirst+nmiddle+nunit];
  active:=[Integers()|1..nfirst] cat [nfirst+nmiddle+nunit+1..n];
  mp:=[Integers()|cohomology_pivot_index(M[i]) : i in middle];
  up:=[Integers()|cohomology_pivot_index(M[i]) : i in units];
  assert 0 notin mp and 0 notin up and #Seqset(mp cat up) eq nmiddle+nunit;
  ap:=[Integers()|i : i in [1..n] | i notin mp and i notin up];
  q:=#active;
  assert q eq #ap;
  D:=Submatrix(M,middle,mp);
  diagonal:=[K|D[i,i] : i in [1..nmiddle]];
  assert D eq DiagonalMatrix(diagonal);
  assert IsZero(Submatrix(M,middle,ap));
  assert Submatrix(M,units,up) eq IdentityMatrix(K,nunit);
  assert IsZero(Submatrix(M,units,ap cat mp));
  H:=Submatrix(M,active,ap);
  if not selected_only then
    U:=Submatrix(M,active,mp);C:=Submatrix(M,middle,up);V:=Submatrix(M,active,up);
    for j:=1 to nmiddle do
      for i:=1 to q do U[i,j]/:=diagonal[j]; end for;
    end for;
  end if;
  coho_profile_end("h1_inverse_blocks",timer,profile);
  if profile then
    printf "EF_INVERSE_DIMENSIONS ambient=%o core=%o echelon_rows=%o unit_rows=%o\n",
      n,q,nmiddle,nunit;
  end if;
  timer:=coho_profile_start("h1_inverse_core",profile);
  restored,Hinv:=coho_checkpoint_read(checkpoint,"inverse_core");
  if restored then
    assert Nrows(Hinv) eq q and Ncols(Hinv) eq q;
  else
    Hinv:=q eq 0 select ZeroMatrix(K,0,0) else
      (modular select efr_crt_solve(H,IdentityMatrix(K,q):profile:=profile) else H^(-1));
    coho_checkpoint_write(checkpoint,"inverse_core",Hinv);
  end if;
  coho_profile_end("h1_inverse_core",timer,profile);
  if selected_only then
    // In pivot order M=[[H,U,V],[0,D,C],[0,0,I]]. The columns
    // for cohomology and primitives are exactly [H^-1;0;0].
    timer:=coho_profile_start("h1_inverse_selected",profile);
    assert H*Hinv eq IdentityMatrix(K,q);
    result:=ZeroMatrix(K,n,q);
    for i in [1..q],j in [1..q] do result[ap[i],j]:=Hinv[i,j];end for;
    if validate then
      assert M*result eq ColumnSubmatrix(IdentityMatrix(K,n),active);
      assert result eq ColumnSubmatrix(M^-1,active);
    end if;
    coho_profile_end("h1_inverse_selected",timer,profile);
    coho_checkpoint_write(checkpoint,"inverse_selected",result);
    return result;
  end if;
  timer:=coho_profile_start("h1_inverse_reconstruct",profile);
  detail_timer:=coho_profile_start("h1_inverse_topmiddle",profile);
  restored,topmiddle:=coho_checkpoint_read(checkpoint,"inverse_topmiddle");
  if restored then
    assert Nrows(topmiddle) eq q and Ncols(topmiddle) eq nmiddle;
  else
    topmiddle:=-Hinv*U;
    coho_checkpoint_write(checkpoint,"inverse_topmiddle",topmiddle);
  end if;
  coho_profile_end("h1_inverse_topmiddle",detail_timer,profile);
  detail_timer:=coho_profile_start("h1_inverse_unit_block",profile);
  restored,topunits:=coho_checkpoint_read(checkpoint,"inverse_topunits");
  if restored then
    assert Nrows(topunits) eq q and Ncols(topunits) eq nunit;
  else
    topunits:=-Hinv*(V-U*C);
    coho_checkpoint_write(checkpoint,"inverse_topunits",topunits);
  end if;
  for i:=1 to nmiddle do
    for j:=1 to nunit do C[i,j]/:=diagonal[i]; end for;
  end for;
  coho_profile_end("h1_inverse_unit_block",detail_timer,profile);
  // In row/column pivot order, M is [[H,U,V],[0,D,C],[0,0,I]].
  result:=ZeroMatrix(K,n,n);
  if q gt 0 then
    InsertBlock(~result,Hinv,1,1);
    if nmiddle gt 0 then InsertBlock(~result,topmiddle,1,q+1); end if;
    if nunit gt 0 then InsertBlock(~result,topunits,1,q+nmiddle+1); end if;
  end if;
  for i:=1 to nmiddle do result[q+i,q+i]:=1/diagonal[i]; end for;
  if nmiddle gt 0 and nunit gt 0 then
    InsertBlock(~result,-C,q+1,q+nmiddle+1);
  end if;
  for i:=1 to nunit do result[q+nmiddle+i,q+nmiddle+i]:=1; end for;
  row_order:=active cat middle cat units;
  col_order:=ap cat mp cat up;
  result:=Submatrix(result,[Index(col_order,i) : i in [1..n]],
    [Index(row_order,i) : i in [1..n]]);
  coho_profile_end("h1_inverse_reconstruct",timer,profile);
  if validate then
    assert result eq M^(-1);
    assert M*result eq IdentityMatrix(K,n) and result*M eq IdentityMatrix(K,n);
  end if;
  coho_checkpoint_write(checkpoint,"inverse",result);
  return result;
end function;

coho_finite_residue_matrix:=function(Q,r,J0,T0inv,degree_bound)
  // Evaluate only the nonzero monomial coordinate of each ambient row.
  d:=Degree(Q);
  fac:=Factorization(r);
  widths:=[&+[Integers() | Degree(fac[i][1]) : j in [1..d] |
    J0[i][j,j] eq 0] : i in [1..#fac]];
  M:=ZeroMatrix(Rationals(),d*(degree_bound+1),&+widths);
  offset:=0;
  for i:=1 to #fac do
    K:=BaseRing(T0inv[i]);
    s:=Degree(fac[i][1]) eq 1 select
      K!(-Coefficient(fac[i][1],0)) else K.1;
    spower:=K!1;
    for k:=0 to degree_bound do
      for a:=1 to d do
        col:=offset;
        row:=(a-1)*(degree_bound+1)+k+1;
        for j:=1 to d do
          if J0[i][j,j] eq 0 then
            cs:=Eltseq(spower*T0inv[i][a,j]);
            for c in cs do
              col+:=1;
              M[row,col]:=c;
            end for;
          end if;
        end for;
        assert col eq offset+widths[i];
      end for;
      spower*:=s;
    end for;
    offset+:=widths[i];
  end for;
  return M;
end function;

coho_finite_kernel_crt_rows:=function(Q,r,J0,T0inv,degree_bound :
    jordan_bases:=[* *],batch_lifts:=false)
  // CRT separates finite residue constraints into small number-field kernels.
  // Return a row basis, not necessarily echelon, and postpone ambient reduction.
  P:=Parent(r); x:=P.1; d:=Degree(Q);
  assert degree_bound ge 0 and Degree(r) ge 1;
  fac:=Factorization(r);
  assert #fac eq #J0 and #fac eq #T0inv;
  assert #jordan_bases eq 0 or #jordan_bases eq #fac;
  assert forall{f : f in fac | f[2] eq 1};
  R:=(1/LeadingCoefficient(r))*r;
  full_bound:=Maximum(degree_bound,Degree(R)-1);
  A:=RSpace(Rationals(),d*(full_bound+1));
  rows:=[A |];
  for i:=1 to #fac do
    f:=fac[i][1]; m:=Degree(f); K:=BaseRing(T0inv[i]);
    cofactor:=R div f;
    // cofactor is a unit modulo f. Scaling the entire local K-row space
    // by this unit preserves that space, so no normalized CRT idempotent
    // or polynomial extended gcd is needed for a kernel spanning set.
    idempotent:=cofactor;
    zero_columns:=[j : j in [1..d] | J0[i][j,j] eq 0];
    if #jordan_bases eq 0 then
      local_matrix:=ZeroMatrix(K,d,#zero_columns);
      for j:=1 to d do
        for k:=1 to #zero_columns do local_matrix[j,k]:=T0inv[i][j,zero_columns[k]]; end for;
      end for;
      local_kernel:=Kernel(local_matrix);
      assert Dimension(local_kernel) eq d-#zero_columns;
      local_rows:=Basis(local_kernel);
    else
      // T*Tinv=I: rows of T outside the zero-eigenvalue indices span this kernel.
      local_rows:=RowSequence(Submatrix(jordan_bases[i],
        [Integers()|j:j in [1..d] | j notin zero_columns],[Integers()|1..d]));
    end if;
    if #local_rows eq 0 then continue; end if;
    print "FINITE_LOCAL_GENERATORS_BEGIN",m,Cputime();
    s:=m eq 1 select K!(-Coefficient(f,0)) else K.1;
    if batch_lifts then
      lift:=Matrix(Rationals(),m,full_bound+1,
        &cat[[Coefficient((idempotent*x^k) mod R,l):l in [0..full_bound]]:k in [0..m-1]]);
    end if;
    for v in local_rows do
      spower:=K!1;
      if batch_lifts then
        coeffs:=ZeroMatrix(Rationals(),m*d,m);
        for k:=0 to m-1 do
          for j:=1 to d do
            seq:=Eltseq(spower*v[j]);
            for l:=1 to #seq do coeffs[k*d+j,l]:=seq[l]; end for;
          end for;
          spower*:=s;
        end for;
        // Each eventual generator can be rescaled by a nonzero rational.
        // Clear denominators per d-row block before the large product.
        for kk in [0..m-1] do
          denblock:=LCM([Denominator(c):c in Eltseq(RowSubmatrix(coeffs,kk*d+1,d))]);
          for jj in [1..d],ll in [1..m] do coeffs[kk*d+jj,ll]*:=denblock;end for;
          cont:=GCD([Integers()!c:c in Eltseq(RowSubmatrix(coeffs,kk*d+1,d))]);
          if cont ne 0 then
            for jj in [1..d],ll in [1..m] do coeffs[kk*d+jj,ll]/:=cont;end for;
          end if;
        end for;
        denlift:=LCM([Denominator(c):c in Eltseq(lift)]);
        lifted:=ChangeRing(coeffs,Integers())*ChangeRing(denlift*lift,Integers());
        for k:=0 to m-1 do
          Append(~rows,A!Eltseq(RowSubmatrix(lifted,k*d+1,d)));
        end for;
      else
        for k:=0 to m-1 do
          polys:=[P | (idempotent*(P!Eltseq(spower*v[j]))) mod R : j in [1..d]];
          Append(~rows,A!polys_to_vec(polys,full_bound));
          spower*:=s;
        end for;
      end if;
    end for;
  end for;
  print "FINITE_LOCAL_GENERATORS_COMPLETE",Cputime();
  // The remaining kernel consists of polynomial multiples of the support.
  for j:=1 to d do
    for k:=0 to degree_bound-Degree(R) do
      polys:=[P | 0 : a in [1..d]];
      polys[j]:=R*x^k;
      Append(~rows,A!polys_to_vec(polys,full_bound));
    end for;
  end for;
  G:=#rows eq 0 select ZeroMatrix(Rationals(),0,Degree(A)) else Matrix(rows);
  if degree_bound lt full_bound then
    low:=[Integers()|]; high:=[Integers()|];
    for j:=1 to d do
      for k:=0 to full_bound do
        index:=(j-1)*(full_bound+1)+k+1;
        if k le degree_bound then Append(~low,index); else Append(~high,index); end if;
      end for;
    end for;
    tail:=ZeroMatrix(Rationals(),Nrows(G),#high);
    truncated:=ZeroMatrix(Rationals(),Nrows(G),#low);
    for i:=1 to Nrows(G) do
      for j:=1 to #high do tail[i,j]:=G[i,high[j]]; end for;
      for j:=1 to #low do truncated[i,j]:=G[i,low[j]]; end for;
    end for;
    G:=BasisMatrix(Kernel(tail))*truncated;
  end if;
  return G;
end function;

coho_certify_local_column_rank:=procedure(f,A : profile:=false)
  // A full-column-rank image in any good finite residue field proves the
  // same rank in Q[t]/f. This is an exact nonzero-minor certificate, not a
  // probabilistic rank assertion. Bad denominator primes are discarded.
  m:=Degree(f);k:=Ncols(A);q:=1000003;
  for trial in [1..8] do
    try
      F:=GF(q);Fx:=PolynomialRing(F);
      if m eq 1 then
        image:=ChangeRing(A,F);
      else
        fq:=Fx!f;assert Degree(fq) eq m;
        h:=Sort(Factorization(fq),func<a,b|Degree(a[1])-Degree(b[1])>)[1][1];
        if Degree(h) eq 1 then E:=F;alpha:=-Coefficient(h,0)/LeadingCoefficient(h);
        else E:=ext<F|h>;alpha:=E.1;end if;
        image:=Matrix(E,Nrows(A),k,
          [Evaluate(Fx![F!c:c in Eltseq(a)],alpha):a in Eltseq(A)]);
      end if;
      if Rank(image) eq k then
        if profile then printf "EFR_FINITE_LOCAL_RANK method=modular prime=%o certified=true\n",q;end if;
        return;
      end if;
    catch bad_prime
      // Rational coefficient denominators or leading coefficients can vanish.
      image:=0;
    end try;
    q:=NextPrime(q);
  end for;
  // Retain a deterministic exact fallback if these auxiliary images lose rank.
  if profile then print "EFR_FINITE_LOCAL_RANK fallback=native";end if;
  assert Rank(A) eq k;
end procedure;

coho_certify_local_zero:=procedure(values,A,f)
  // Clear denominators by row/column before multiplying. Native integer
  // polynomial multiplication avoids repeated fraction normalization inside
  // number-field arithmetic. Divisibility by f is the exact zero certificate.
  if IsZero(values) then return;end if;
  P:=Parent(f);Zx:=PolynomialRing(Integers());
  if Degree(f) eq 1 then
    V:=ChangeRing(values,P);B:=ChangeRing(A,P);
  else
    V:=Matrix(P,Nrows(values),Ncols(values),[P!Eltseq(v):v in Eltseq(values)]);
    B:=Matrix(P,Nrows(A),Ncols(A),[P!Eltseq(a):a in Eltseq(A)]);
  end if;
  dv:=[LCM([Integers()|1] cat [Denominator(c):c in &cat[Coefficients(v):v in Eltseq(V[i])]]):i in [1..Nrows(V)]];
  db:=[LCM([Integers()|1] cat [Denominator(c):c in &cat[Coefficients(B[i,j]):i in [1..Nrows(B)]]]):j in [1..Ncols(B)]];
  VZ:=Matrix(Zx,Nrows(V),Ncols(V),[Zx!(dv[i]*V[i,j]):j in [1..Ncols(V)],i in [1..Nrows(V)]]);
  BZ:=Matrix(Zx,Nrows(B),Ncols(B),[Zx!(db[j]*B[i,j]):j in [1..Ncols(B)],i in [1..Nrows(B)]]);
  product:=VZ*BZ;
  assert &and[IsZero((P!c) mod f):c in Eltseq(product)];
end procedure;

coho_certify_finite_kernel_local:=procedure(Q,r,J0,T0inv,G,degree_bound :
    profile:=false)
  // Exact CRT certificate, valid only when the polynomial evaluation map is
  // onto the product of residue fields. Every local map is checked at full
  // rank; each proposed generator is annihilated exactly in every factor.
  // A nonzero modular minor proves independence over Q. Dimension then proves
  // that these rows are the WHOLE kernel, without a large ambient rational rank.
  P:=Parent(r);d:=Degree(Q);width:=degree_bound+1;fac:=Factorization(r);
  assert degree_bound ge Degree(r)-1;
  assert forall{f:f in fac|f[2] eq 1};
  assert #fac eq #J0 and #fac eq #T0inv and Ncols(G) eq d*width;
  expected_rank:=0;
  timer:=coho_profile_start("finite_certificate_local_maps",profile);
  for i in [1..#fac] do
    f:=fac[i][1];m:=Degree(f);K:=BaseRing(T0inv[i]);
    assert Nrows(T0inv[i]) eq d and Ncols(T0inv[i]) eq d;
    inds:=[j:j in [1..d]|IsZero(J0[i][j,j])];
    if #inds eq 0 then continue;end if;
    local_map:=Submatrix(T0inv[i],[Integers()|1..d],inds);
    if m gt 1 then assert Degree(K) eq m and Evaluate(f,K.1) eq 0;end if;
    detail:=coho_profile_start(Sprintf("finite_certificate_rank_%o",i),profile);
    coho_certify_local_column_rank(f,local_map:profile:=profile);
    coho_profile_end(Sprintf("finite_certificate_rank_%o",i),detail,profile);
    expected_rank+:=m*#inds;
    values:=ZeroMatrix(K,Nrows(G),d);
    for a in [1..Nrows(G)],j in [0..d-1] do
      polynomial:=P![G[a,j*width+k]:k in [1..width]];
      remainder:=polynomial mod f;
      values[a,j+1]:=m eq 1 select K!Coefficient(remainder,0)
        else K![Coefficient(remainder,k):k in [0..m-1]];
    end for;
    detail:=coho_profile_start(Sprintf("finite_certificate_zero_%o",i),profile);
    coho_certify_local_zero(values,local_map,f);
    coho_profile_end(Sprintf("finite_certificate_zero_%o",i),detail,profile);
  end for;
  coho_profile_end("finite_certificate_local_maps",timer,profile);
  assert Nrows(G) eq Ncols(G)-expected_rank;
  timer:=coho_profile_start("finite_certificate_independence",profile);
  columns:=efr_modular_minor(G);
  assert #columns eq Nrows(G);
  coho_profile_end("finite_certificate_independence",timer,profile);
  if profile then printf "EFR_FINITE_CERTIFICATE method=local exact=true generators=%o rank=%o\n",Nrows(G),expected_rank;end if;
end procedure;

coho_infinite_residue_context_format:=recformat<
  d,degr,lc,rseries,rGseries,Winvseries,inverses,Jinf,Tinfinv>;

coho_infinite_residue_context:=function(r,Winv,Ginf,Jinf,Tinfinv,degree_bound)
  d:=Nrows(Winv);
  S<t>:=LaurentSeriesRing(Rationals());
  u:=Parent(Ginf[1,1]).1;
  resG:=-Evaluate((1/u)*Evaluate(Ginf,1/u),0);
  max_m:=Maximum(0,degree_bound-ord_inf_mat(Winv)-Degree(r)+1);
  return rec<coho_infinite_residue_context_format |
    d:=d,degr:=Degree(r),lc:=LeadingCoefficient(r),
    rseries:=Evaluate(r,1/t),rGseries:=Evaluate(r*Ginf,1/t),
    Winvseries:=Evaluate(Winv,1/t),
    inverses:=[(resG-m*IdentityMatrix(Rationals(),d))^(-1) : m in [1..max_m]],
    Jinf:=Jinf,Tinfinv:=Tinfinv>;
end function;

coho_infinite_residue_prepared:=function(w,C)
  S:=Parent(C`rseries); t:=S.1;
  w:=RSpace(S,C`d)!Evaluate(w,1/t);
  w:=w*C`Winvseries;
  while val_Qttinv_d(w) lt -C`degr+1 do
    m:=-val_Qttinv_d(w)-C`degr+1;
    assert m le #C`inverses;
    rhs:=Vector(Rationals(),[
      Coefficient(-w[i],-m-C`degr+1)/C`lc : i in [1..C`d]]);
    vbar:=ChangeRing(rhs*C`inverses[m],S);
    w:=w-vbar*t^(-m)*C`rGseries-C`rseries*m*t^(1-m)*vbar;
  end while;
  w*:=t^(C`degr-1);
  v:=Vector(Rationals(),[Coefficient(w[i],0) : i in [1..C`d]])*C`Tinfinv;
  return Vector([v[i] : i in [1..C`d] | C`Jinf[i,i] eq 0]);
end function;

basis_coho:=function(Q,p,r,W0,Winf,G0,Ginf,J0,Jinf,T0inv,Tinfinv,useU,useY,basis0,basis1,basis2 :
    linear_algebra_method:="deferred",validate_linear_algebra:=false,
    prepared_residues:=true,profile:=false,jordan_bases:=[* *],checkpoint:=[* *],transition_matrix:=0,
    finite_validation_method:="local",lattice_saturation:="p_local",
    differential_shortening_digits:=192)
  // Compute a basis for H^1(X).

  deferred:=linear_algebra_method eq "deferred";
  canonical_crt:=linear_algebra_method in
    {"crt_canonical","crt_constraints","crt_inverse","crt_fast","crt_lifts","crt_tuned","deferred"};
  fast_constraints:=linear_algebra_method in
    {"crt_constraints","crt_fast","crt_lifts","crt_tuned","deferred"};
  fast_inverse:=linear_algebra_method in
    {"crt_inverse","crt_fast","crt_lifts","crt_tuned","deferred"};
  delayed_lifts:=linear_algebra_method in {"crt_lifts","crt_tuned","deferred"};
  tuned:=linear_algebra_method in {"crt_tuned","deferred"};
  if not linear_algebra_method in {"legacy","joined","incremental","ambient","restricted","coordinates","infinity_first","crt"} and not canonical_crt then
    error "Unknown cohomology linear_algebra_method";
  end if;
  ambient_complements:=linear_algebra_method in {"ambient","restricted","coordinates","infinity_first","crt"} or canonical_crt;
  coordinate_complements:=linear_algebra_method in {"coordinates","infinity_first","crt"} or canonical_crt;
  assert finite_validation_method in {"local","direct","both"};
  assert lattice_saturation in {"p_local","global"};
  assert differential_shortening_digits ge 0;
  checkpoint_context:=<"qcmod-v12-selected-h1-v1",Q,p,r,W0,Winf,useU,useY,basis0,basis1,basis2,
    linear_algebra_method,prepared_residues,finite_validation_method,lattice_saturation,
    differential_shortening_digits>;
  if #checkpoint ne 0 then
    assert fast_inverse;
    restored,saved:=coho_checkpoint_read(checkpoint,"preinverse");
    // v15: a record saved for another context (e.g. a v14 prefix reused on a
    // chart whose bases v15 now balances) stops the run with an explicit
    // error, as v14's assertion did. Continuing would be unsafe: the inverse
    // records beside it are checked only by size, and later lean transport
    // records on the same prefix are restored without a basis check.
    if restored then
      same:=false;
      try same:=saved[1] eq checkpoint_context; catch context_error same:=false; end try;
      if not same then
        error "V15_CHECKPOINT_CONTEXT: the H1 checkpoint on this prefix was saved for other bases or options (e.g. a v14 prefix on a chart whose bases v15 now balances); use a fresh checkpoint_prefix, or balance_repair:=false to reproduce the v14 bases";
      end if;
    end if;
    if restored then
      assert saved[1] eq checkpoint_context;
      timer:=coho_profile_start("h1_quotient_inverse",profile);
      quo_map:=coho_complement_block_inverse(saved[5],saved[6],saved[7],saved[8] :
        selected_only:=not useU,modular:=deferred,validate:=validate_linear_algebra,profile:=profile,checkpoint:=checkpoint);
      coho_profile_end("h1_quotient_inverse",timer,profile);
      return saved[2],saved[3],quo_map,saved[4],saved[5];
    end if;
  end if;

  Qx<x>:=PolynomialRing(RationalField());
  Qxy<y>:=PolynomialRing(Qx);
  d:=Degree(Q);
  Qxd:=RSpace(Qx,d);
  degr:=Degree(r);
 
  timer:=coho_profile_start("h1_transition",profile);
  if Type(transition_matrix) eq RngIntElt then
    W:=Winf*W0^(-1);
  else
    W:=transition_matrix;
  end if;

  Winv:=W^(-1);
  ord0W:=ord_0_mat(W);
  ordinfW:=ord_inf_mat(W);
  ord0Winv:=ord_0_mat(Winv);
  ordinfWinv:=ord_inf_mat(Winv);
  coho_profile_end("h1_transition",timer,profile);
  timer:=coho_profile_start("h1_infinity_constraints",profile);

  // Compute a basis for E0

  deg_bound_E0:=degr-ord0W-ordinfW-2; 
  local_finite_certificate:=validate_linear_algebra and deferred and
    finite_validation_method in {"local","both"} and deg_bound_E0 ge degr-1;
  direct_finite_certificate:=validate_linear_algebra and
    (not local_finite_certificate or finite_validation_method eq "both");
  basisE0:=[];
  for i:=0 to d-1  do 
    for j:=0 to deg_bound_E0 do
      basisE0:=Append(basisE0,[i,j]);
    end for;
  end for;
  dimE0:=#basisE0;
  E0:=VectorSpace(RationalField(),dimE0);

  // Compute a matrix with kernel (E0 intersect Einf).

  // Transition matrices are Laurent polynomial matrices on the overlap.
  // Form these 144 polynomials once, then shift coefficient indices.
  shiftedWinv:=Parent(W[1,1]).1^(-ord0Winv)*Winv;
  assert &and[Denominator(c) eq 1:c in Eltseq(shiftedWinv)];
  shiftedWinv:=Matrix(Qx,shiftedWinv);
  matE0nEinf:=ZeroMatrix(RationalField(),dimE0,d*(-ordinfW-ordinfWinv));
  for i:=1 to dimE0 do
    temp:=RowSequence(shiftedWinv)[basisE0[i][1]+1];
    for j:=0 to d-1 do
      for k:=0 to (-ordinfW-ordinfWinv-1) do
        matE0nEinf[i,j*(-ordinfW-ordinfWinv)+k+1]:=((k-ord0W-ord0Winv+degr-1-basisE0[i][2]) lt 0 select 0 else Coefficient(temp[j+1],k-ord0W-ord0Winv+degr-1-basisE0[i][2]));
      end for;
    end for;
  end for;  

  if profile then print "INFINITY_MATRIX_READY",Nrows(matE0nEinf),Ncols(matE0nEinf);end if;
  // Check representative rows against the former exact formula.
  for i in Seqset([1,2,dimE0 div 2,dimE0-1,dimE0]) do
   oldrow:=RowSequence(x^(basisE0[i][2])*Winv)[basisE0[i][1]+1];
   for j in [0..d-1],k in [0..-ordinfW-ordinfWinv-1] do
    oldentry:=Coefficient(Numerator(Parent(W[1,1]).1^(-ord0Winv)*oldrow[j+1]),k-ord0W-ord0Winv+degr-1);
    assert matE0nEinf[i,j*(-ordinfW-ordinfWinv)+k+1] eq oldentry;
   end for;
  end for;
  E0nEinf:=Kernel(matE0nEinf);
  if profile then print "INFINITY_KERNEL_READY",Dimension(E0nEinf);end if;

  // Compute a matrix with kernel the elements of E0 logarithmic at infinity.

  matlogforms:=ZeroMatrix(RationalField(),dimE0,d*(-ord0W-ordinfW-ordinfWinv-1));
  for i:=1 to dimE0 do
    temp:=RowSequence(shiftedWinv)[basisE0[i][1]+1];
    for j:=0 to d-1 do
      for k:=0 to (-ord0W-ordinfW-ordinfWinv-2) do
        matlogforms[i,j*(-ord0W-ordinfW-ordinfWinv-1)+k+1]:=((k-ord0Winv+degr-basisE0[i][2]) lt 0 select 0 else Coefficient(temp[j+1],k-ord0Winv+degr-basisE0[i][2]));
      end for;
    end for;
  end for;

  if not linear_algebra_method in {"joined","restricted","coordinates","infinity_first","crt"} and not canonical_crt then
    logforms:=E0nEinf meet Kernel(matlogforms);
  end if;
  coho_profile_end("h1_infinity_constraints",timer,profile);
  timer:=coho_profile_start("h1_finite_residues",profile);

  // CRT uses the local data directly; materialize the ambient map only for validation.
  
  if tuned and not direct_finite_certificate then
    factors:=Factorization(r);
    res0dim:=&+[Degree(factors[i][1])*#[j:j in [1..d] | J0[i][j,j] eq 0]
      : i in [1..#factors]];
    if profile then printf "EF_FINITE_RESIDUE_MATRIX skipped=true reason=CRT local_certificate=%o\n",local_finite_certificate;end if;
  elif prepared_residues then
    matres0:=coho_finite_residue_matrix(Q,r,J0,T0inv,deg_bound_E0);
    res0dim:=Ncols(matres0);
  else
    w:=Qxd!0;
    w[1]:=1;
    res0dim:=Dimension(Parent(res_0(w,Q,r,J0,T0inv)));
    matres0:=ZeroMatrix(RationalField(),dimE0,res0dim);
    for i:=1 to dimE0 do
      w:=Qxd!0;
      w[basisE0[i][1]+1]:=x^(basisE0[i][2]);
      coefs:=res_0(w,Q,r,J0,T0inv);
      for j:=1 to res0dim do
        matres0[i,j]:=coefs[j];
      end for;
    end for;
  end if;
  coho_profile_end("h1_finite_residues",timer,profile);
  timer:=coho_profile_start("h1_infinite_residues",profile);

  // Compute the infinite residues. 

  w:=Qxd!0;
  w[1]:=1;
  if prepared_residues then
    residue_context:=coho_infinite_residue_context(
      r,Winv,Ginf,Jinf,Tinfinv,deg_bound_E0);
    resinfdim:=#[i : i in [1..d] | Jinf[i,i] eq 0];
  else
    resinfdim:=Dimension(Parent(res_inf(w,Q,r,W0,Winf,Ginf,Jinf,Tinfinv)));
  end if;
  matresinf:=ZeroMatrix(RationalField(),dimE0,resinfdim); 
  for i:=1 to dimE0 do
    w:=Qxd!0;
    w[basisE0[i][1]+1]:=x^(basisE0[i][2]);
    if prepared_residues then
      coefs:=coho_infinite_residue_prepared(w,residue_context);
    else
      coefs:=res_inf(w,Q,r,W0,Winf,Ginf,Jinf,Tinfinv);
    end if;
    for j:=1 to resinfdim do
        matresinf[i,j]:=coefs[j];
    end for;
  end for;

  coho_profile_end("h1_infinite_residues",timer,profile);
  timer:=coho_profile_start("h1_residue_kernels",profile);
  if profile then
    printf "EF_KERNEL_DIMENSIONS ambient=%o infinity_regular=%o finite_constraints=%o infinite_constraints=%o logarithmic_constraints=%o\n",
      dimE0,Dimension(E0nEinf),res0dim,Ncols(matresinf),Ncols(matlogforms);
  end if;
  if linear_algebra_method eq "joined" then
    cocyc:=Kernel(cohomology_horizontal_join(
      [* matE0nEinf,matres0,matresinf *]));
    forms1stkind:=Kernel(cohomology_horizontal_join(
      [* matE0nEinf,matlogforms,matres0,matresinf *]));
  elif linear_algebra_method in {"incremental","ambient"} then
    detail_timer:=coho_profile_start("h1_kernel_finite",profile);
    finite_residue_kernel:=Kernel(matres0);
    coho_profile_end("h1_kernel_finite",detail_timer,profile);
    detail_timer:=coho_profile_start("h1_kernel_infinite",profile);
    infinite_residue_kernel:=Kernel(matresinf);
    coho_profile_end("h1_kernel_infinite",detail_timer,profile);
    detail_timer:=coho_profile_start("h1_kernel_intersections",profile);
    forms2ndkind:=finite_residue_kernel meet infinite_residue_kernel;
    cocyc:=E0nEinf meet forms2ndkind;
    forms1stkind:=logforms meet forms2ndkind;
    coho_profile_end("h1_kernel_intersections",detail_timer,profile);
  elif linear_algebra_method in {"infinity_first","crt"} then
    // Every required residue kernel is used only inside E0 intersect Einf.
    finite_label:="h1_kernel_finite_" cat linear_algebra_method;
    detail_timer:=coho_profile_start(finite_label,profile);
    if linear_algebra_method eq "crt" then
      crt_timer:=coho_profile_start("h1_crt_generators",profile);
      finite_rows:=coho_finite_kernel_crt_rows(Q,r,J0,T0inv,deg_bound_E0);
      coho_profile_end("h1_crt_generators",crt_timer,profile);
      if profile then
        printf "EF_CRT_DIMENSIONS generators=%o ambient=%o\n",Nrows(finite_rows),Ncols(finite_rows);
      end if;
      crt_timer:=coho_profile_start("h1_crt_restrict_infinity",profile);
      finite_regular:=coho_profiled_kernel_from_rows(finite_rows,matE0nEinf,
        "h1_crt_infinity",profile);
      coho_profile_end("h1_crt_restrict_infinity",crt_timer,profile);
      if validate_linear_algebra then
        assert finite_regular eq (E0nEinf meet Kernel(matres0));
      end if;
    else
      finite_regular:=cohomology_kernel_on_subspace(E0nEinf,matres0 :
        validate:=validate_linear_algebra);
    end if;
    coho_profile_end(finite_label,detail_timer,profile);
    if profile then printf "EF_KERNEL_FINITE_REGULAR dimension=%o\n",Dimension(finite_regular); end if;
    detail_timer:=coho_profile_start("h1_kernel_cocycles_infinity_first",profile);
    cocyc:=cohomology_kernel_on_subspace(finite_regular,matresinf :
      validate:=validate_linear_algebra);
    coho_profile_end("h1_kernel_cocycles_infinity_first",detail_timer,profile);
    detail_timer:=coho_profile_start("h1_kernel_logarithmic_infinity_first",profile);
    finiteregularlogarithmic:=cohomology_kernel_on_subspace(finite_regular,matlogforms :
      validate:=validate_linear_algebra);
    forms1stkind:=cohomology_kernel_on_subspace(finiteregularlogarithmic,matresinf :
      validate:=validate_linear_algebra);
    coho_profile_end("h1_kernel_logarithmic_infinity_first",detail_timer,profile);
  elif linear_algebra_method in {"restricted","coordinates"} or canonical_crt then
    detail_timer:=coho_profile_start("h1_kernel_finite",profile);
    if canonical_crt then
      crt_timer:=coho_profile_start("h1_crt_generators",profile);
      finite_rows:=coho_finite_kernel_crt_rows(Q,r,J0,T0inv,deg_bound_E0 :
        jordan_bases:=tuned select jordan_bases else [* *],batch_lifts:=tuned);
      coho_profile_end("h1_crt_generators",crt_timer,profile);
      if deferred then
        // Keep the independent CRT generators. Their ambient echelon form is
        // expensive and is not needed to impose any of the remaining maps.
        finite_lift:=finite_rows;
        if profile then printf "EFR_DEFERRED generators=%o ambient=%o\n",Nrows(finite_lift),Ncols(finite_lift); end if;
      else
        crt_timer:=coho_profile_start("h1_crt_finite_echelon",profile);
        finite_residue_kernel:=RowSpace(finite_rows);
        coho_profile_end("h1_crt_finite_echelon",crt_timer,profile);
      end if;
      if validate_linear_algebra then
        if deferred then
          coho_checkpoint_write(checkpoint,"finite_kernel_input",
            <checkpoint_context,finite_lift,Q,r,J0,T0inv,deg_bound_E0>);
          if local_finite_certificate then
            coho_certify_finite_kernel_local(Q,r,J0,T0inv,finite_lift,
              deg_bound_E0:profile:=profile);
          end if;
          if direct_finite_certificate then
            validation_timer:=coho_profile_start("finite_certificate_direct",profile);
            assert IsZero(finite_lift*matres0);
            assert Nrows(finite_lift) eq dimE0-Rank(matres0);
            certified_columns:=efr_modular_minor(finite_lift);
            coho_profile_end("finite_certificate_direct",validation_timer,profile);
          end if;
        else
          assert Basis(finite_residue_kernel) eq Basis(Kernel(matres0));
        end if;
      end if;
    else
      finite_residue_kernel:=Kernel(matres0);
    end if;
    coho_profile_end("h1_kernel_finite",detail_timer,profile);
    if deferred then
      detail_timer:=coho_profile_start("h1_deferred_constraint_products",profile);
      BA:=finite_lift*matE0nEinf;
      BL:=finite_lift*matlogforms;
      BI:=finite_lift*matresinf;
      coho_profile_end("h1_deferred_constraint_products",detail_timer,profile);
      detail_timer:=coho_profile_start("h1_deferred_small_kernels",profile);
      cocyc:=RowSpace(efr_kernel(HorizontalJoin(BA,BI):profile:=profile));
      finiteregularlogarithmic:=RowSpace(efr_kernel(HorizontalJoin(BA,BL):profile:=profile));
      forms1stkind:=RowSpace(efr_kernel(HorizontalJoin(HorizontalJoin(BA,BL),BI):profile:=profile));
      coho_profile_end("h1_deferred_small_kernels",detail_timer,profile);
    elif fast_constraints then
      detail_timer:=coho_profile_start("h1_kernel_constraints_shared",profile);
      cocyc,finiteregularlogarithmic,forms1stkind:=coho_shared_constraints(
        finite_residue_kernel,matE0nEinf,matlogforms,matresinf :
        primitive_rows:=true,validate:=validate_linear_algebra,profile:=profile,
        lift:=not delayed_lifts,native_logarithmic:=tuned);
      coho_profile_end("h1_kernel_constraints_shared",detail_timer,profile);
    else
      detail_timer:=coho_profile_start("h1_kernel_cocycles_restricted",profile);
      cocyc:=coho_restricted_kernel(finite_residue_kernel,
        cohomology_horizontal_join([*matE0nEinf,matresinf*]) :
        validate:=validate_linear_algebra,profile:=profile,label:="h1_cocycles");
      coho_profile_end("h1_kernel_cocycles_restricted",detail_timer,profile);
      detail_timer:=coho_profile_start("h1_kernel_logarithmic_restricted",profile);
      finiteregularlogarithmic:=coho_restricted_kernel(finite_residue_kernel,
        cohomology_horizontal_join([*matE0nEinf,matlogforms*]) :
        validate:=validate_linear_algebra,profile:=profile,label:="h1_logarithmic");
      forms1stkind:=coho_restricted_kernel(finiteregularlogarithmic,matresinf :
        validate:=validate_linear_algebra,profile:=profile,label:="h1_firstkind");
      coho_profile_end("h1_kernel_logarithmic_restricted",detail_timer,profile);
    end if;
  else
    forms2ndkind:=Kernel(matres0) meet Kernel(matresinf);
    cocyc:=E0nEinf meet forms2ndkind;
    forms1stkind:=logforms meet forms2ndkind;
  end if;
  
  coho_profile_end("h1_residue_kernels",timer,profile);
  timer:=coho_profile_start("h1_exact_forms",profile);
  // Compute a matrix with kernel (B0 intersect Binf)

  deg_bound_B0:=-ord0W-ordinfW-1;
  basisB0:=[];
  for i:=0 to d-1  do 
    for j:=0 to deg_bound_B0 do
      basisB0:=Append(basisB0,[i,j]);
    end for;
  end for;
  dimB0:=#basisB0;
  B0:=VectorSpace(RationalField(),dimB0);

  matB0nBinf:=ZeroMatrix(RationalField(),dimB0,d*(-ordinfW-ordinfWinv));
  for i:=1 to dimB0 do
    power_x:=basisB0[i][2];
    power_y:=basisB0[i][1];
    temp:=RowSequence(x^(power_x)*Winv)[power_y+1];
    for j:=0 to d-1 do
      for k:=0 to (-ordinfW-ordinfWinv-1) do
        matB0nBinf[i,j*(-ordinfW-ordinfWinv)+k+1]:=Coefficient(Numerator((Parent(W[1,1]).1)^(-ord0Winv)*temp[j+1]),k-ord0W-ord0Winv);
      end for;
    end for;
  end for;

  // Compute d(B0 intersect Binf).

  B0nBinf:=Kernel(matB0nBinf);
  basisB0nBinf:=Basis(B0nBinf);
  dimB0nBinf:=#basisB0nBinf;  

  list:=[];
  // v15: r*G0 is loop-invariant; build it once instead of once per exact
  // form (about 20 s each on genus-24 data). Same matrix, same products.
  if dimB0nBinf gt 0 then rG0Qx:=ChangeRing(r*G0,Qx); end if;
  for i:=1 to dimB0nBinf do
    vec:=basisB0nBinf[i];
    vecQxd:=Qxd!0;
    for j:=1 to dimB0 do
      vecQxd[basisB0[j][1]+1]:=vecQxd[basisB0[j][1]+1]+vec[j]*x^(basisB0[j][2]);
    end for;
    vecQxd:=vecQxd*rG0Qx+r*ddx_vec(vecQxd);
    coefs:=[];
    for j:=1 to dimE0 do
      power_x:=basisE0[j][2];
      power_y:=basisE0[j][1];
      coefs[j]:=Coefficient(vecQxd[power_y+1],power_x);  
    end for;
    list:=Append(list,E0!coefs);
  end for;
  // Compute bases
  coho_profile_end("h1_exact_forms",timer,profile);
  timer:=coho_profile_start("h1_complements",profile);
  detail_timer:=coho_profile_start("h1_complement_dual",profile);

  if linear_algebra_method eq "legacy" then
    cobound:=sub<cocyc|list>;
  end if;
  exact_rows:=list;
  if deferred then
    detail_coordinates:=coho_profile_start("h1_exact_coordinates",profile);
    factors:=Factorization(r);
    removable_support:=&*[Parent(r)|factors[i][1]:i in [1..#factors]|IsZero(J0[i])];
    coordinate_lift:=efr_deflate_polynomial_rows(finite_lift,d,removable_support);
    coordinate_exact:=efr_deflate_polynomial_rows(Matrix(list),d,removable_support);
    if profile then printf "EFR_SUPPORT cancelled_degree=%o original_width=%o coordinate_width=%o\n",
      Degree(removable_support),Ncols(finite_lift),Ncols(coordinate_lift);end if;
    coho_checkpoint_write(checkpoint,"exact_coordinates_input",
      <checkpoint_context,coordinate_exact,coordinate_lift>);
    exact_coordinates:=efr_row_coordinates(coordinate_exact,coordinate_lift:profile:=profile);
    exact_rows:=[Generic(cocyc)|Eltseq(v):v in RowSequence(exact_coordinates)];
    coho_profile_end("h1_exact_coordinates",detail_coordinates,profile);
  elif delayed_lifts then
    finite_lift:=BasisMatrix(finite_residue_kernel);
    finite_pivots:=[cohomology_pivot_index(v) : v in RowSequence(finite_lift)];
    exact_rows:=[RSpace(Rationals(),Nrows(finite_lift))|
      [v[j] : j in finite_pivots] : v in list];
    if validate_linear_algebra then
      assert coho_lift_selected_rows(exact_rows,finite_lift) eq list;
    end if;
  end if;

  if basis0 eq [] then
    b0:=Basis(forms1stkind);
    if delayed_lifts then b0:=coho_lift_selected_rows(b0,finite_lift); end if;
  else
    b0:=[];
    for i:=1 to #basis0 do
      b0[i]:=polys_to_vec(basis0[i],deg_bound_E0);
    end for;
  end if;  

  b5:=[];
  for i:=2 to dimB0nBinf do
    b5:=Append(b5,E0!list[i]);
  end for;
  
  if coordinate_complements then
    dualrows:=cohomology_complement_from_rows(cocyc,Basis(forms1stkind) cat exact_rows :
      validate:=validate_linear_algebra);
  elif linear_algebra_method ne "legacy" then
    A:=ambient_complements select E0 else cocyc;
    first_and_exact:=sub<A |
      [A!v : v in Basis(forms1stkind)] cat
      [A!v : v in list]>;
    dualspace:=cohomology_echelon_complement(cocyc,first_and_exact :
      validate:=validate_linear_algebra,ambient:=ambient_complements);
  else
    dualspace:=Complement(cocyc,forms1stkind+cobound);
  end if; // Take the dual w.r.t. cup product? Right now just any complement of forms of the 1st kind in H^1(X).
  if basis1 eq [] then
    b1:=coordinate_complements select dualrows else Basis(dualspace);
    if delayed_lifts then b1:=coho_lift_selected_rows(b1,finite_lift); end if;
  else
    b1:=[];
    for i:=1 to #basis1 do
      b1[i]:=polys_to_vec(basis1[i],deg_bound_E0);
    end for;
  end if;  

  basisH1X:=b0 cat b1;
  dimH1X:=#basisH1X;
  coho_profile_end("h1_complement_dual",detail_timer,profile);
  detail_timer:=coho_profile_start("h1_complement_logarithmic",profile);

  if linear_algebra_method eq "joined" then
    finiteregularlogarithmic:=Kernel(cohomology_horizontal_join(
      [* matE0nEinf,matlogforms,matres0 *]));
  elif linear_algebra_method in {"incremental","ambient"} then
    finiteregularlogarithmic:=logforms meet finite_residue_kernel;
  elif not linear_algebra_method in {"restricted","coordinates","infinity_first","crt"} and not canonical_crt then
    finiteregularlogarithmic:=logforms meet Kernel(matres0);
  end if;
  if coordinate_complements then
    logrows:=cohomology_pivot_complement_rows(finiteregularlogarithmic,forms1stkind);
  elif linear_algebra_method ne "legacy" then
    H1YmodH1X:=cohomology_echelon_complement(
      finiteregularlogarithmic,forms1stkind :
      validate:=validate_linear_algebra,ambient:=ambient_complements);
  else
    H1YmodH1X:=Complement(finiteregularlogarithmic,forms1stkind);
  end if; // 1-forms that generate H^1(Y) over H^1(X), where Y=X-x^{-1}(\infty)

  if basis2 eq [] then
    b2:=coordinate_complements select logrows else Basis(H1YmodH1X);
    if delayed_lifts then b2:=coho_lift_selected_rows(b2,finite_lift); end if;
  else
    b2:=[];
    for i:=1 to #basis2 do
      b2[i]:=polys_to_vec(basis2[i],deg_bound_E0);
    end for;
  end if;
  if deferred and #basis0 eq 0 and #basis1 eq 0 and #basis2 eq 0 then
    // A raw generator basis need not be primitive at the Chabauty prime.
    // Saturate while preserving holomorphic and logarithmic subspaces.
    // Large raw CRT heights can migrate into every later QC stage. Shorten
    // the nested differential lattices before forming the quotient inverse.
    height_timer:=coho_profile_start("v9_logarithmic_height_guard",profile);
    large_height:=exists{c:c in Eltseq(Matrix(b0 cat b1 cat b2))|
      Abs(Numerator(c)) ge 10^differential_shortening_digits};
    coho_profile_end("v9_logarithmic_height_guard",height_timer,profile);
    if large_height then
      // Save the actual arithmetic input BEFORE the formerly unbounded work.
      // Replays must validate the context and the external source manifests.
      coho_checkpoint_write(checkpoint,"differential_shortening_input",
        <checkpoint_context,b0,b1,b2,b5,d,removable_support,p>);
      shorten_timer:=coho_profile_start("v9_logarithmic_shorten",profile);
      B0,B1,B2:=efr_shorten_differentials(Matrix(b0),Matrix(b1),
        #b2 eq 0 select ZeroMatrix(Rationals(),0,dimE0) else Matrix(b2),
        #b5 eq 0 select ZeroMatrix(Rationals(),0,dimE0) else Matrix(b5),
        d,removable_support,p:profile:=profile,saturation:=lattice_saturation);
      b0:=[E0|v:v in RowSequence(B0)];
      b1:=[E0|v:v in RowSequence(B1)];
      b2:=[E0|v:v in RowSequence(B2)];
      coho_profile_end("v9_logarithmic_shorten",shorten_timer,profile);
    end if;
    saturation_timer:=coho_profile_start("v9_logarithmic_saturations",profile);
    B0:=efr_p_saturate(Matrix(b0),p:profile:=profile);
    B01:=efr_p_saturate(VerticalJoin(B0,Matrix(b1)),p:fixed_prefix:=#b0,profile:=profile);
    if #b2 gt 0 then
      B02:=efr_p_saturate(VerticalJoin(B0,Matrix(b2)),p:fixed_prefix:=#b0,profile:=profile);
      b2:=[E0|B02[i]:i in [#b0+1..Nrows(B02)]];
    end if;
    b1:=[E0|B01[i]:i in [#b0+1..Nrows(B01)]];
    b0:=[E0|B0[i]:i in [1..Nrows(B0)]];
    coho_profile_end("v9_logarithmic_saturations",saturation_timer,profile);
  end if;
  coho_profile_end("h1_complement_logarithmic",detail_timer,profile);
  detail_timer:=coho_profile_start("h1_complement_ambient",profile);

  if deferred then
    // cocyc and its logarithmic complement give independent rows in E0nEinf.
    // Select complementary E0nEinf basis vectors using a certified modular
    // column minor. This preserves the block structure of the quotient inverse.
    selected:=coho_lift_selected_rows(Basis(cocyc) cat logrows,finite_lift);
    b3:=efr_complement_rows(E0nEinf,selected);
    b4:=cohomology_pivot_complement_rows(E0,E0nEinf);
  elif coordinate_complements then
    b3:=delayed_lifts select
      coho_lifted_sum_complement_rows(E0nEinf,cocyc,logrows,finite_lift :
        validate:=validate_linear_algebra) else
      cohomology_sum_complement_rows(E0nEinf,cocyc,logrows :
        validate:=validate_linear_algebra);
    b4:=cohomology_pivot_complement_rows(E0,E0nEinf);
  elif linear_algebra_method ne "legacy" then
    A:=ambient_complements select E0 else E0nEinf;
    cocyc_and_log:=sub<A |
      [A!v : v in Basis(cocyc)] cat
      [A!v : v in Basis(H1YmodH1X)]>;
    b3:=Basis(cohomology_echelon_complement(E0nEinf,cocyc_and_log :
      validate:=validate_linear_algebra,ambient:=ambient_complements));
    b4:=Basis(cohomology_echelon_complement(E0,E0nEinf :
      validate:=validate_linear_algebra,ambient:=ambient_complements));
  else
    b3:=Basis(Complement(E0nEinf,cocyc+H1YmodH1X));
    b4:=Basis(Complement(E0,E0nEinf));
  end if;
  coho_profile_end("h1_complement_ambient",detail_timer,profile);
  detail_timer:=coho_profile_start("h1_basis_normalization",profile);
  
  b:=b0 cat b1 cat b2 cat b3 cat b4 cat b5;
  dimH1Y:=#b0+#b1+#b2;
  dimH1U:=#b0+#b1+#b2+#b3;

  if useU then
    dim:=dimH1U;
  elif useY then
    dim:=dimH1Y;
  else
    dim:=dimH1X;
  end if;

  for i:=1 to dim do
    valdenom:=0;
    for j:=1 to dimE0 do
      valdenom:=Minimum(valdenom,Valuation(b[i][j],p));
    end for;
    b[i]:=p^(-valdenom)*b[i];
  end for; 

  matb:=Matrix(b);
  coho_profile_end("h1_basis_normalization",detail_timer,profile);
  coho_profile_end("h1_complements",timer,profile);
  // With recovery enabled, assemble the small output lists before saving the
  // pre-inverse state. The default execution order is unchanged.
  if #checkpoint eq 0 then
    timer:=coho_profile_start("h1_quotient_inverse",profile);
    quo_map:=fast_inverse select
      coho_complement_block_inverse(matb,#b0+#b1+#b2,#b3,#b4 :
        selected_only:=not useU,modular:=deferred,validate:=validate_linear_algebra,profile:=profile) else matb^(-1);
    coho_profile_end("h1_quotient_inverse",timer,profile);
  end if;
  timer:=coho_profile_start("h1_output",profile);

  integrals:=[Qxd|];
  for i:=2 to dimB0nBinf do
    vec:=Qxd!0;
    for j:=1 to dimB0 do
      vec[basisB0[j][1]+1]:=vec[basisB0[j][1]+1]+(basisB0nBinf[i][j])*x^(basisB0[j][2]);
    end for;
    integrals:=Append(integrals,LeadingCoefficient(r)*vec); // factor lc(r) here, since working with dx/z basis instead of dx/r
  end for;

  Qxd:=RSpace(Qx,d);
  basis:=[Qxd|];
  
  for i:=1 to dim do
    vec:=Qxd!0;
    for j:=1 to dimE0 do
      vec[basisE0[j][1]+1]:=vec[basisE0[j][1]+1]+(RationalField()!(b[i][j]))*(Qx.1)^(basisE0[j][2]);
    end for;
    basis:=Append(basis,vec);
  end for;

  // Even when the caller only requests H^1(X), the construction above has
  // already computed the complementary logarithmic classes for H^1(Y),
  // where Y is obtained by removing the points over x = infinity.  Preserve
  // those exact p-normalized rows so a later Coleman setup can
  // promote the H^1(X) setup after symplectic normalization instead of
  // repeating all residue, intersection, and complement calculations.
  cached_basis2:=[Qxd|];
  if dimH1Y gt dimH1X then
    for i:=dimH1X+1 to dimH1Y do
      vec:=Qxd!0;
      for j:=1 to dimE0 do
        vec[basisE0[j][1]+1]:=vec[basisE0[j][1]+1]
          +(RationalField()!(b[i][j]))*(Qx.1)^(basisE0[j][2]);
      end for;
      cached_basis2:=Append(cached_basis2,vec);
    end for;
  end if;

  coho_profile_end("h1_output",timer,profile);
  if #checkpoint ne 0 then
    coho_checkpoint_write(checkpoint,"preinverse",
      <checkpoint_context,basis,integrals,cached_basis2,matb,#b0+#b1+#b2,#b3,#b4>);
    timer:=coho_profile_start("h1_quotient_inverse",profile);
    quo_map:=coho_complement_block_inverse(matb,#b0+#b1+#b2,#b3,#b4 :
      selected_only:=not useU,modular:=deferred,validate:=validate_linear_algebra,profile:=profile,checkpoint:=checkpoint);
    coho_profile_end("h1_quotient_inverse",timer,profile);
  end if;
  return basis,integrals,quo_map,cached_basis2,matb;
    
end function;
