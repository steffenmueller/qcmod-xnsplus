// Finite-precision Hecke-equivariant, isotropic Hodge splitting.
// Rational representatives of a p-adic operator need not solve an EXACT
// Sylvester equation. Solve the symmetric equation at its certified precision,
// then check the rational lift against the original operator. Smith pivots
// account for denominators; a nonzero obstruction is an error, never ignored.
//
// v14 precision repair. M/p^s is known modulo p^n, n=input-s. Dividing by a
// visible pivot of valuation h leaves y known modulo p^(n-h+min(0,v(y))), and
// U is unimodular, so X is known modulo p^(input+v-(s+hmax)). The v13 bound
// input+v omitted the loss max(0,s+hmax). Pivots at the working precision are
// the kernel (the T-equivariant symmetric forms, sum of mu(mu+1)/2 over the
// eigenvalue multiplicities mu of T on H^0) and do not enter hmax. A nonzero
// true pivot of valuation >= n cannot be told apart from the kernel here, so
// callers who know the spectrum should pass expected_kernel_dimension.
// Returns the splitting and its certified absolute precision.
function QC_equivariant_splitting_finite(T,p,input_precision,required_precision:
    expected_kernel_dimension:=-1, exact_first:=true)
  assert IsPrime(p) and p ne 2;
  g:=Nrows(T) div 2;
  assert Nrows(T) eq 2*g and Ncols(T) eq 2*g;
  assert Submatrix(T,g+1,1,g,g) eq 0;
  A:=Submatrix(T,1,1,g,g); D:=Submatrix(T,g+1,g+1,g,g);
  B:=Submatrix(T,1,g+1,g,g);
  pairs:=[]; equations:=[];
  for i in [1..g] do for j in [i..g] do
    E:=ZeroMatrix(Rationals(),g,g); E[i,j]:=1; E[j,i]:=1;
    Append(~pairs,<i,j>); Append(~equations,Eltseq(E*D-A*E));
  end for; end for;
  M:=Matrix(Rationals(),equations); b:=Vector(Rationals(),Eltseq(B));
  // Section 4.4 (splitting paragraph): the rank of this system must be
  // determined correctly. T is the exact rational Hecke matrix, so first try
  // to solve exactly over Q; a unique exact solution that is verified exactly
  // is an exact splitting (no precision loss).
  exact_ok:=false;
  if exact_first then exact_ok:=IsConsistent(M,b); end if;
  if exact_ok then
    // Exact solution of x*M = b with the free variables set to zero: reduced
    // echelon form of the augmented system M^T x^T = b^T; every pivot row
    // reads x_j + (free variables) = rhs, so x_j := rhs.
    Eq:=EchelonForm(HorizontalJoin(Transpose(M),Transpose(Matrix(b))));
    xq:=[Rationals()|0:k in [1..#pairs]];
    for rr in [1..Nrows(Eq)] do
      piv:=[j:j in [1..#pairs]|Eq[rr,j] ne 0];
      if #piv gt 0 then xq[piv[1]]:=Eq[rr,#pairs+1]; end if;
    end for;
    Xq:=ZeroMatrix(Rationals(),g,g);
    for k in [1..#pairs] do Xq[pairs[k,1],pairs[k,2]]:=xq[k]; Xq[pairs[k,2],pairs[k,1]]:=xq[k]; end for;
    splitq:=VerticalJoin(IdentityMatrix(Rationals(),g),-Xq);
    Pq:=HorizontalJoin(splitq,ZeroMatrix(Rationals(),2*g,g));
    // Exact verification: the system itself (equivariance) and isotropy.
    if Vector(Rationals(),xq)*M eq b and IsZero(Pq*Transpose(T)-Transpose(T)*Pq) and Xq eq Transpose(Xq) then
      printf "EXACT_SPLITTING solved over Q (free variables zero), verified exactly; Nsplit=Infinity\n";
      return splitq,Infinity();
    end if;
  end if;
  // The audited exact-rank guard is needed when no independent kernel
  // dimension is available. For the C17 recovery, the existing certified
  // algebra supplies that dimension; retain the same finite representative
  // without an unnecessary large rational Sylvester elimination.
  exact_rank:=expected_kernel_dimension ge 0 select #pairs-expected_kernel_dimension else Rank(M);
  if not exact_first then
    printf "PRECISION_AUDIT_SPLITTING mode=finite expected_kernel=%o exact_rank_fallback=%o\n",
      expected_kernel_dimension,expected_kernel_dimension lt 0;
  end if;
  s:=Minimum([0] cat [Valuation(c,p):c in Eltseq(M)|c ne 0]
                  cat [Valuation(c,p):c in Eltseq(b)|c ne 0]);
  n:=input_precision-Integers()!s;
  assert n gt 0;
  R:=pAdicRing(p,n); M0:=ChangeRing(M/p^s,R); b0:=ChangeRing(b/p^s,R);
  H,U,V:=SmithForm(M0);
  // Magma convention H=U*M0*V. Verify it at the working modulus.
  assert H eq U*M0*V;
  u:=b0*V; m:=#pairs; y:=[Rationals()|0:i in [1..m]]; rank:=0; hmax:=0;
  for i in [1..Minimum(Nrows(H),Ncols(H))] do
    if Valuation(H[i,i]) lt AbsolutePrecision(H[i,i]) then
      y[i]:=(Rationals()!u[i])/(Rationals()!H[i,i]); rank+:=1;
      hmax:=Maximum(hmax,Valuation(H[i,i]));
    else
      if Valuation(u[i]) lt n then
        error "SPLITTING_PRECISION: incompatible symmetric Sylvester constraints";
      end if;
    end if;
  end for;
  for i in [m+1..Ncols(H)] do
    if Valuation(u[i]) lt n then
      error "SPLITTING_PRECISION: nonzero compatibility obstruction";
    end if;
  end for;
  if rank ne exact_rank then
    error Sprintf("SPLITTING_PRECISION: p-adic rank %o differs from the certified rank %o of the Sylvester system; not certified",rank,exact_rank);
  end if;
  coords:=Vector(Rationals(),y)*ChangeRing(U,Rationals());
  X:=ZeroMatrix(Rationals(),g,g);
  for k in [1..m] do
    X[pairs[k,1],pairs[k,2]]:=coords[k];
    X[pairs[k,2],pairs[k,1]]:=coords[k];
  end for;
  split:=VerticalJoin(IdentityMatrix(Rationals(),g),-X);
  P:=HorizontalJoin(split,ZeroMatrix(Rationals(),2*g,g));
  residual:=P*Transpose(T)-Transpose(T)*P;
  v:=Minimum([0] cat [Valuation(c,p):c in Eltseq(split)|c ne 0]);
  achieved:=Minimum([Infinity()] cat [Valuation(c,p):c in Eltseq(residual)|c ne 0]);
  pivot_loss:=Maximum(0,Integers()!s+hmax);
  bound:=Integers()!Minimum(input_precision+Integers()!v,achieved)-pivot_loss;
  // Also apply the inversion bound (I') of the precision audit to the scaled pivot
  // system. Keep the pre-existing residual/pivot bound whenever it is lower.
  vb:=Minimum([n] cat [Valuation(c,p)-Integers()!s:c in Eltseq(b)|c ne 0]);
  audited_bound:=Minimum(n-hmax,n-2*hmax+vb);
  bound:=Integers()!Minimum(bound,audited_bound);
  kernel_dimension:=m-rank;
  if expected_kernel_dimension ge 0 and kernel_dimension ne expected_kernel_dimension then
    error Sprintf("SPLITTING_PRECISION: kernel dimension %o, expected %o (a true pivot may lie below p^%o)",
      kernel_dimension,expected_kernel_dimension,n);
  end if;
  if bound lt required_precision or achieved lt required_precision then
    error Sprintf("SPLITTING_PRECISION: certified=%o residual=%o required=%o pivot_loss=%o; increase precision",
      bound,achieved,required_precision,pivot_loss);
  end if;
  assert X eq Transpose(X); // Exact isotropy for the standard cup product.
  printf "FINITE_SPLITTING_PASS input=%o bound=%o residual=%o required=%o rank=%o variables=%o scale=%o hmax=%o pivot_loss=%o kernel=%o expected_kernel=%o\n",
    input_precision,bound,achieved,required_precision,rank,m,s,hmax,pivot_loss,
    kernel_dimension,expected_kernel_dimension ge 0 select expected_kernel_dimension else "unchecked";
  return split,bound;
end function;

// Neumann inversion: if F is known modulo p^N and N+v(F^-1)>0,
// its inverse is known modulo p^(N+2*v(F^-1)). Therefore F+p*F^-1
// has the minimum of these two precisions. Recognition is checked separately.
function QC_hecke_precision_from_frobenius(F,T,p,N)
  Fi:=F^-1;
  v:=Minimum([0] cat [Valuation(c,p):c in Eltseq(Fi)|c ne 0]);
  if N+v le 0 then error "SPLITTING_PRECISION: inverse is not certified"; end if;
  aq:=F+p*Fi;
  residual:=Minimum([Infinity()] cat [Valuation(c,p):c in Eltseq(T-aq)|c ne 0]);
  return Integers()!Minimum([N,N+1+2*v,residual]);
end function;
