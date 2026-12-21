/* Hecke actions in a fixed de Rham basis.

   COLUMN convention: F is the transpose of QCMod's stored row matrix;
   A acts on the first g (holomorphic) columns. A must be an independently
   identified, exact holomorphic Hecke action. Eigenvalues alone do not
   identify A. No rational reconstruction is performed by this module.
*/
function AlternativeMatrixValuation(M,p)
  return Minimum([Infinity()] cat [Valuation(a,p):a in Eltseq(M)|a ne 0]);
end function;

function AlternativeStandardCup(g,K)
  C:=ZeroMatrix(K,2*g,2*g);
  for i in [1..g] do C[i,g+i]:=1;C[g+i,i]:=-1;end for;
  return C;
end function;

function AlternativeFrobeniusFromHolomorphic(FH,Ap,p,N)
  // OPTIONAL COHOMOLOGY-ONLY reconstruction. Ap must independently be the
  // exact good-prime Hecke action on H^0(Omega). Eichler--Shimura gives
  // F^2 H = F H Ap - p H, so g Frobenius columns determine the proper
  // matrix when [H,FH] is invertible. This DOES NOT recover the missing
  // exact primitives and must not be substituted for full Coleman data.
  g:=Ncols(FH);K:=Rationals();assert Nrows(FH) eq 2*g;
  assert Nrows(Ap) eq g and Ncols(Ap) eq g;
  H:=VerticalJoin(IdentityMatrix(K,g),ZeroMatrix(K,g,g));
  B:=HorizontalJoin(H,ChangeRing(FH,K));
  if Determinant(B) eq 0 then error "Holomorphic Frobenius columns do not span the de Rham space";end if;
  Bi:=B^-1;s:=AlternativeMatrixValuation(Bi,p);
  if N+s le 0 then error "Insufficient precision for holomorphic Frobenius reconstruction";end if;
  D:=BlockMatrix(2,2,[ZeroMatrix(K,g,g),-p*IdentityMatrix(K,g),IdentityMatrix(K,g),ChangeRing(Ap,K)]);
  F:=B*D*Bi;
  bound:=Integers()!Minimum(N,N+AlternativeMatrixValuation(D,p)+s+Minimum(0,AlternativeMatrixValuation(B,p)+s));
  if bound le 0 then error "No certified Frobenius precision remains";end if;
  assert F*H eq FH;
  T:=B*DiagonalJoin(Ap,Ap)*Bi;
  assert F^2-T*F+p*IdentityMatrix(K,2*g) eq 0;
  cup:=AlternativeStandardCup(g,K);vF:=AlternativeMatrixValuation(F,p);
  assert AlternativeMatrixValuation(Transpose(F)*cup*F-p*cup,p) ge Minimum(bound+vF,2*bound);
  return F,bound;
end function;

function AlternativeFilteredHeckeLift(F,A,p,N)
  // A self-adjoint endomorphism preserving the standard Hodge space has
  // shape [ A X ; 0 A^t ], with X skew-symmetric. Solve only for X.
  // Use a certified invertible minor; the unused equations are checks,
  // not extra unjustified equations imposed on rounded input.
  g:=Nrows(A);K:=Rationals();m:=2*g;
  T0:=DiagonalJoin(A,Transpose(A));unknowns:=[];
  for i in [1..g] do for j in [i+1..g] do
    E:=ZeroMatrix(K,m,m);E[i,g+j]:=1;E[j,g+i]:=-1;
    Append(~unknowns,E);
  end for;end for;
  if #unknowns eq 0 then return T0,N,0;end if;
  M:=Matrix(K,#unknowns,m*m,&cat[Eltseq(E*F-F*E):E in unknowns]);
  rhs:=Vector(K,Eltseq(F*T0-T0*F));
  ech:=EchelonForm(M);pivots:=[];
  for row in Rows(ech) do
    pos:=[i:i in [1..Ncols(M)]|row[i] ne 0];
    if #pos gt 0 then Append(~pivots,pos[1]);end if;
  end for;
  if #pivots ne #unknowns then error "Filtered Frobenius comparison is not uniquely determined";end if;
  B:=Matrix(K,#unknowns,#unknowns,[M[i,j]:j in pivots,i in [1..#unknowns]]);
  Bi:=B^-1;s:=AlternativeMatrixValuation(Bi,p);
  if N+s le 0 then error "Insufficient precision for filtered Hecke comparison";end if;
  c:=Vector(K,[rhs[j]:j in pivots])*Bi;
  T:=T0+&+[c[i]*unknowns[i]:i in [1..#unknowns]];
  bound:=Integers()!Minimum(N,N+s+Minimum(AlternativeMatrixValuation(T0,p),AlternativeMatrixValuation(Matrix(K,1,#Eltseq(c),Eltseq(c)),p)));
  if bound le 0 then error "Filtered Hecke comparison loses all input precision";end if;
  check:=Minimum(bound+AlternativeMatrixValuation(F,p),N+AlternativeMatrixValuation(T,p));
  assert AlternativeMatrixValuation(T*F-F*T,p) ge check;
  return T,bound,N-bound;
end function;

function AlternativeHeckeLift(F,A,p,N)
  // The input F is certified modulo p^N in the supplied rational basis.
  // The inverse perturbation bound is a Neumann-series bound, not a
  // heuristic precision assigned after inspecting a residual.
  g:=Nrows(A);K:=Rationals();
  assert Ncols(A) eq g and Nrows(F) eq 2*g and Ncols(F) eq 2*g;
  F:=ChangeRing(F,K);A:=ChangeRing(A,K);
  H:=VerticalJoin(IdentityMatrix(K,g),ZeroMatrix(K,g,g));
  B:=HorizontalJoin(H,F*H);
  if Determinant(B) eq 0 then
    return AlternativeFilteredHeckeLift(F,A,p,N);
  end if;
  Bi:=B^-1;vBi:=AlternativeMatrixValuation(Bi,p);
  if N+vBi le 0 then error "Insufficient precision to certify the Hodge/Frobenius comparison inverse";end if;
  D:=DiagonalJoin(A,A);T:=B*D*Bi;
  vD:=AlternativeMatrixValuation(D,p);
  if vD eq Infinity() then return T,N,0;end if;
  bound:=N+vD+vBi+Minimum(0,AlternativeMatrixValuation(B,p)+vBi);
  bound:=Integers()!Minimum(N,bound);
  if bound le 0 then error "No certified precision remains in Hecke comparison";end if;
  C:=AlternativeStandardCup(g,K);
  assert T*H eq H*A;
  assert AlternativeMatrixValuation(Transpose(T)*C-C*T,p) ge bound;
  comm_bound:=Minimum(bound+AlternativeMatrixValuation(F,p),
                       N+AlternativeMatrixValuation(T,p));
  assert AlternativeMatrixValuation(T*F-F*T,p) ge comm_bound;
  return T,bound,N-bound;
end function;

function AlternativeHeckeFromQExpansions(forms,ell,level)
  // Weight two, trivial character, Gamma_0(level), including a verified
  // Atkin-Lehner eigenspace. Do not apply this q-formula to arbitrary Cartan
  // cusp expansions. A supplied basis must already be identified with H^0.
  assert IsPrime(ell) and level mod ell ne 0 and #forms gt 0;
  index:=level*&*[Rationals()|1+1/q:q in PrimeDivisors(level)];
  bound:=Floor(index/6);g:=#forms;K:=BaseRing(Parent(forms[1]));
  assert &and[AbsolutePrecision(f) gt ell*bound:f in forms];
  M:=Matrix(K,g,bound,[Coefficient(f,n):n in [1..bound],f in forms]);
  assert Rank(M) eq g;rows:=[];
  for f in forms do
    image:=Vector(K,[Coefficient(f,ell*n)+(n mod ell eq 0 select ell*Coefficient(f,n div ell) else K!0):n in [1..bound]]);
    ok,c:=IsConsistent(M,image);assert ok;Append(~rows,Eltseq(c));
  end for;
  // Columns are images of basis vectors, matching AlternativeHeckeLift.
  return Transpose(Matrix(K,g,g,&cat rows)),bound;
end function;



function AlternativeHeckeAlgebra(operators)
  // Exact closure of a commuting rational algebra; do not assume that any
  // designated T_p is a generator. Return a basis and a separating element.
  assert #operators gt 0;
  g:=Nrows(operators[1]);K:=Rationals();
  ops:=[ChangeRing(A,K):A in operators];
  assert &and[Nrows(A) eq g and Ncols(A) eq g:A in ops];
  assert &and[A*B eq B*A:A,B in ops];
  basis:=[IdentityMatrix(K,g)];V:=VectorSpace(K,g*g);
  span:=sub<V|[V!Eltseq(basis[1])]>;cursor:=1;
  while cursor le #basis do
    for A in ops do
      B:=basis[cursor]*A;v:=V!Eltseq(B);
      if not v in span then Append(~basis,B);span:=sub<V|Basis(span) cat [v]>;end if;
    end for;
    cursor+:=1;
  end while;
  // A finite union of proper hyperplanes cannot contain this moment curve.
  // The search is bounded by the number of collisions among g eigencharacters.
  for t in [0..g*(g-1)*(#basis-1) div 2+1] do
    S:=&+[t^(i-1)*basis[i]:i in [1..#basis]];
    f:=MinimalPolynomial(S);
    if Degree(f) eq #basis and IsSquarefree(f) then return basis,S;end if;
  end for;
  error "Input algebra is not a verified commutative semisimple Hecke algebra";
end function;

function AlternativeHeckePolynomial(A,B)
  // A certified polynomial identity, or an explicit failure when B is not
  // in Q[A]. This is useful with exact modular-symbols Hecke matrices.
  K:=Rationals();A:=ChangeRing(A,K);B:=ChangeRing(B,K);
  h:=Degree(MinimalPolynomial(A));powers:=[A^i:i in [0..h-1]];
  M:=Matrix(K,h,Nrows(A)^2,&cat[Eltseq(P):P in powers]);
  ok,c:=IsConsistent(M,Vector(K,Eltseq(B)));
  if not ok then return false,PolynomialRing(K)!0;end if;
  f:=PolynomialRing(K)!Eltseq(c);assert Evaluate(f,A) eq B;
  return true,f;
end function;

function AlternativeHeckeProjectors(A)
  // Exact rational CRT projectors, not a p-adic eigenspace guess.
  f:=MinimalPolynomial(A);assert IsSquarefree(f);R:=Parent(f);
  projectors:=[];factors:=Factorization(f);
  for pair in factors do
    h:=pair[1];q:=ExactQuotient(f,h);one,u,v:=XGCD(q,h);assert one eq 1;
    e:=Evaluate((u*q) mod f,A);
    assert e*e eq e and e*A eq A*e;Append(~projectors,e);
  end for;
  assert &+projectors eq IdentityMatrix(BaseRing(A),Nrows(A));
  assert &and[projectors[i]*projectors[j] eq 0:i,j in [1..#projectors]|i ne j];
  return projectors,[pair[1]:pair in factors];
end function;

function AlternativeHeckeCorrespondences(F,operators,p,N)
  basis,S:=AlternativeHeckeAlgebra(operators);g:=Nrows(S);
  T,bound,loss:=AlternativeHeckeLift(F,S,p,N);
  C:=AlternativeStandardCup(g,Rationals());Zs:=[];
  for i in [2..#basis] do
    A:=g*basis[i]-Trace(basis[i])*IdentityMatrix(Rationals(),g);
    U,n,l:=AlternativeHeckeLift(F,A,p,N);
    assert Trace(U) eq 0;
    Append(~Zs,U*C^-1);bound:=Minimum(bound,n);
  end for;
  return Zs,T,N-bound;
end function;

function AlternativeFrobeniusBlocks(F,operators,p,N)
  algebra,S:=AlternativeHeckeAlgebra(operators);
  es,fs:=AlternativeHeckeProjectors(S);g:=Nrows(S);K:=Rationals();
  H:=VerticalJoin(IdentityMatrix(K,g),ZeroMatrix(K,g,g));
  Bs:=[];sizes:=[];
  for e in es do
    U:=Transpose(BasisMatrix(RowSpace(Transpose(e))));
    Append(~Bs,HorizontalJoin(H*U,F*H*U));Append(~sizes,2*Ncols(U));
  end for;
  B:=Bs[1];for i in [2..#Bs] do B:=HorizontalJoin(B,Bs[i]);end for;
  if Determinant(B) eq 0 then error "Block basis needs a different Hodge/Frobenius comparison";end if;
  Bi:=B^-1;s:=AlternativeMatrixValuation(Bi,p);
  if N+s le 0 then error "Insufficient precision for block decomposition";end if;
  G:=Bi*F*B;
  // Conservative error bound for B^-1 F B, including the F dependence of B.
  vF:=AlternativeMatrixValuation(F,p);vB:=AlternativeMatrixValuation(B,p);
  bound:=Integers()!Minimum(N,N+Minimum([2*s+vF+vB,s+vB,s+vF]));
  if bound le 0 then error "No block precision remains";end if;
  offset:=0;
  for size in sizes do
    for i in [offset+1..offset+size] do for j in [1..2*g] do
      if j le offset or j gt offset+size then assert Valuation(G[i,j],p) ge bound;end if;
    end for;end for;
    offset+:=size;
  end for;
  return B,G,sizes,fs,bound;
end function;
