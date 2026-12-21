/* Exact linear algebra for the QCMod engine.

   Modular calculations select minors and propose rational answers. A nonzero
   modular minor proves a rational lower rank bound. Every reconstructed kernel
   is checked over Q, giving the matching upper bound. No probabilistic answer
   is returned. The auxiliary primes are unrelated to the Chabauty prime.
*/

efr_pivots := function(A)
  E := EchelonForm(A);
  return [ Min([j : j in [1..Ncols(E)] | E[i,j] ne 0]) :
    i in [1..Nrows(E)] | not IsZero(E[i]) ];
end function;

efr_integer_columns := function(A)
  // Column scaling preserves the left kernel, and often removes huge contents.
  B := ZeroMatrix(Integers(),Nrows(A),Ncols(A));
  for j in [1..Ncols(A)] do
    den := LCM([Denominator(A[i,j]) : i in [1..Nrows(A)]]);
    v := [Integers() | den*A[i,j] : i in [1..Nrows(A)]];
    c := GCD(v);
    if c ne 0 then
      for i in [1..Nrows(A)] do B[i,j] := v[i] div c; end for;
    end if;
  end for;
  return B;
end function;

efr_modular_minor := function(A : attempts:=8)
  // With independent rows as input, a full-row-rank modular image certifies
  // independence and returns pivot columns without rational row reduction.
  q := 1000003;
  for trial in [1..attempts] do
    try
      B := ChangeRing(A,GF(q));
      columns := efr_pivots(B);
      if #columns eq Nrows(A) then return columns; end if;
    catch err
      // A denominator may vanish at this auxiliary prime.
      columns := [];
    end try;
    q := NextPrime(q);
  end for;
  columns := efr_pivots(A);
  assert #columns eq Nrows(A);
  return columns;
end function;

efr_exact_solve := function(A,B : max_lifts:=4096,profile:=false,
    method:="auto",max_dixon_cpu:=30.0)
  // Solve A*X=B by Dixon lifting; return only after exact substitution.
  // Scaling each equation independently keeps the integer input small.
  assert Nrows(A) eq Ncols(A) and Nrows(B) eq Nrows(A);
  n := Nrows(A); k := Ncols(B);
  if n eq 0 or k eq 0 then return ZeroMatrix(Rationals(),n,k); end if;
  joined := Transpose(efr_integer_columns(Transpose(HorizontalJoin(A,B))));
  H := Submatrix(joined,1,1,n,n);
  C := Submatrix(joined,1,n+1,n,k);
  assert method in {"auto","dixon","native"};
  height:=Maximum([Integers()|0] cat [Abs(c):c in Eltseq(joined)]);
  bits:=height eq 0 select 0 else 1+Ilog(2,height);
  // Large coefficients make each Dixon residual product costly. On small
  // systems prefer native exact elimination; the final substitution is the
  // same certificate in every backend. Explicit methods support matched tests.
  native_first:=method eq "native" or
    (method eq "auto" and n le 128 and bits gt 4096);
  if profile then printf "EFR_SOLVE_POLICY dimension=%o rhs=%o input_bits=%o native_first=%o\n",n,k,bits,native_first;end if;
  if native_first then
    started:=Cputime();
    X:=Transpose(Solution(Transpose(A),Transpose(B)));
    assert A*X eq B;
    if profile then printf "EFR_EXACT_SOLVE method=native cpu=%o certified=true\n",Cputime(started);end if;
    return X;
  end if;
  q := 8388593; // a small word-size prime, suitable for dense finite-field BLAS
  rejected_primes := 0;
  while true do
    F := GF(q); Hq := ChangeRing(H,F);
    if Rank(Hq) eq n then break; end if;
    rejected_primes +:= 1;
    if rejected_primes eq 8 then
      assert not IsZero(Determinant(A));
    end if;
    q := NextPrime(q);
  end while;
  Hi := Hq^-1;
  residual := C;
  accumulated := ZeroMatrix(Integers(),n,k);
  modulus := Integers()!1; next_check := 1;
  lift_started:=Cputime();
  for iteration in [1..max_lifts] do
    if method eq "auto" and max_dixon_cpu gt 0 and
        Cputime(lift_started) ge max_dixon_cpu then
      if profile then printf "EFR_EXACT_SOLVE dixon_budget_reached=true lifts=%o cpu=%o\n",iteration-1,Cputime(lift_started);end if;
      break;
    end if;
    digit := ChangeRing(Hi*ChangeRing(residual,F),Integers());
    accumulated +:= modulus*digit;
    residual := Matrix(Integers(),n,k,[c div q : c in Eltseq(residual-H*digit)]);
    modulus *:= q;
    if iteration eq next_check then
      candidate := ZeroMatrix(Rationals(),n,k); good := true;
      Zm := Integers(modulus);
      for i in [1..n],j in [1..k] do
        ok,value := RationalReconstruction(Zm!accumulated[i,j]);
        if not ok then good:=false; break; end if;
        candidate[i,j] := value;
      end for;
      if good and A*candidate eq B then
        if profile then printf "EFR_EXACT_SOLVE dimension=%o rhs=%o lifts=%o certified=true\n",n,k,iteration; end if;
        return candidate;
      end if;
      if profile then printf "EFR_EXACT_SOLVE dimension=%o rhs=%o lifts=%o reconstructing=true\n",n,k,iteration; end if;
      next_check := Maximum(iteration+1,Ceiling(3*iteration/2));
    end if;
  end for;
  // This is a performance fallback, never a precision or correctness fallback.
  if profile then print "EFR_EXACT_SOLVE fallback=native"; end if;
  native_started:=Cputime();
  X := Transpose(Solution(Transpose(A),Transpose(B)));
  assert A*X eq B;
  if profile then printf "EFR_EXACT_SOLVE method=native cpu=%o certified=true\n",Cputime(native_started);end if;
  return X;
end function;

efr_kernel := function(A : profile:=false)
  // Return an independent (not necessarily echelon) basis of the LEFT kernel.
  m := Nrows(A); n := Ncols(A);
  if n eq 0 then return IdentityMatrix(Rationals(),m); end if;
  if m eq 0 then return ZeroMatrix(Rationals(),0,0); end if;
  Z := efr_integer_columns(A);
  q := 1000003; rank := -1;
  for trial in [1..2] do
    Aq := ChangeRing(Z,GF(q));
    rows := [m+1-i : i in efr_pivots(Transpose(RowSubmatrix(Aq,[m..1 by -1])))];
    if #rows gt rank then
      rank := #rows; independent := rows;
      columns := efr_pivots(RowSubmatrix(Aq,rows));
    end if;
    q := NextPrime(q);
  end for;
  if rank eq m then return ZeroMatrix(Rationals(),0,m); end if;
  if rank eq 0 then
    return IsZero(A) select IdentityMatrix(Rationals(),m) else BasisMatrix(Kernel(A));
  end if;
  free := [i : i in [1..m] | i notin independent];
  H := ChangeRing(Transpose(Submatrix(Z,independent,columns)),Rationals());
  B := ChangeRing(-Transpose(Submatrix(Z,free,columns)),Rationals());
  X := Transpose(efr_exact_solve(H,B : profile:=profile));
  K := ZeroMatrix(Rationals(),#free,m);
  for i in [1..#free] do
    K[i,free[i]] := 1;
    for j in [1..rank] do K[i,independent[j]] := X[i,j]; end for;
  end for;
  if not IsZero(K*A) then
    // The chosen primes both lost rank. Native exact computation handles it.
    if profile then print "EFR_KERNEL fallback=unlucky_rank"; end if;
    K := BasisMatrix(Kernel(A));
  end if;
  assert IsZero(K*A);
  return K;
end function;

efr_row_coordinates := function(V,B : profile:=false)
  // Coordinates C with C*B=V, without echelonizing the wide basis B.
  columns := efr_modular_minor(B);
  H := Transpose(Submatrix(B,[1..Nrows(B)],columns));
  C := Transpose(efr_exact_solve(H,
    Transpose(Submatrix(V,[1..Nrows(V)],columns)) : profile:=profile));
  assert C*B eq V;
  return C;
end function;

efr_complement_rows := function(V,rows)
  // V has a canonical basis. The supplied rows are independent and lie in V.
  // Any full-rank column minor suffices to choose complementary basis vectors;
  // rational echelon reduction of the wide supplied matrix is unnecessary.
  if #rows eq 0 then return Basis(V); end if;
  B := BasisMatrix(V);
  pivots := [Min([j : j in [1..Ncols(B)] | B[i,j] ne 0]) : i in [1..Nrows(B)]];
  C := Submatrix(Matrix(rows),[1..#rows],pivots);
  nonpivots:=[j:j in [1..Ncols(B)]|j notin pivots];
  if IsZero(Submatrix(B,[1..Nrows(B)],nonpivots)) then
    // V is a coordinate subspace; avoid a dense multiplication by its huge
    // embedded identity matrix (the usual case after pole balancing).
    assert IsZero(Submatrix(Matrix(rows),[1..#rows],nonpivots));
  else
    assert C*B eq Matrix(rows);
  end if;
  // Prefer high-degree coefficient slots. In the polynomial blocks used by
  // coho.m these expose monic leading terms, rather than large constant terms
  // of common support factors. This is only a choice of a certified minor.
  used := [Ncols(C)+1-j : j in efr_modular_minor(
    Submatrix(C,[1..Nrows(C)],[Ncols(C)..1 by -1]))];
  return [Generic(V) | B[i] : i in [1..Nrows(B)] | i notin used];
end function;

efr_p_saturate := function(B,p : fixed_prefix:=0,profile:=false)
  // Saturate an independent row lattice at p. Already saturated initial rows
  // may be held fixed, preserving the holomorphic subspace of a de Rham basis.
  Q:=Rationals(); A:=Matrix(Q,B); m:=Nrows(A); steps:=0;
  if m eq 0 then return A;end if;
  for i in [fixed_prefix+1..m] do
    valuation:=Minimum([Valuation(c,p):c in Eltseq(A[i])|c ne 0]);
    for j in [1..Ncols(A)] do A[i,j]/:=p^valuation;end for;
  end for;
  while true do
    Ap:=ChangeRing(A,GF(p));
    relations:=Kernel(Ap);
    if Dimension(relations) eq 0 then break;end if;
    v:=Basis(relations)[1];pivot:=Maximum([i:i in [1..m]|v[i] ne 0]);
    assert pivot gt fixed_prefix;
    v/:=v[pivot];
    coefficients:=[Q|Integers()!c:c in Eltseq(v)];
    replacement:=Vector(Q,coefficients)*A/p;
    for j in [1..Ncols(A)] do A[pivot,j]:=replacement[j];end for;
    steps+:=1;
    // Every step enlarges the integral lattice by index p and preserves its
    // rational span. There is no heuristic termination criterion.
  end while;
  if profile then printf "EFR_P_SATURATION rows=%o fixed=%o steps=%o\n",m,fixed_prefix,steps;end if;
  return A;
end function;

efr_deflate_polynomial_rows := function(B,d,H)
  // Internal coordinate compression only. Neither r nor the affine open changes.
  // Multiplication by H is injective, so coordinates can be solved after this
  // exact common-factor cancellation. Each quotient is checked by division.
  if Degree(H) eq 0 then return B;end if;
  assert Ncols(B) mod d eq 0;
  width:=Ncols(B) div d; new_width:=width-Degree(H);
  assert new_width gt 0;
  R:=Parent(H);
  C:=ZeroMatrix(Rationals(),Nrows(B),d*new_width);
  for i in [1..Nrows(B)],j in [0..d-1] do
    polynomial:=R![B[i,j*width+k]:k in [1..width]];
    quotient,remainder:=Quotrem(polynomial,H);
    assert remainder eq 0;
    for k in [0..new_width-1] do C[i,j*new_width+k+1]:=Coefficient(quotient,k);end for;
  end for;
  return C;
end function;

efr_crt_solve := function(A,B : max_primes:=4096,profile:=false)
  // Multi-prime alternative to Dixon lifting. Useful when rational input
  // heights make repeated integer residual products expensive. Rank-losing
  // primes and primes dividing input denominators are discarded.
  n:=Nrows(A);k:=Ncols(B);
  assert Ncols(A) eq n and Nrows(B) eq n;
  if n eq 0 or k eq 0 then return ZeroMatrix(Rationals(),n,k);end if;
  accumulated:=ZeroMatrix(Integers(),n,k);modulus:=Integers()!1;
  q:=8388593;next_check:=1;used:=0;
  for trial in [1..max_primes] do
    F:=GF(q);usable:=true;
    try
      Aq:=ChangeRing(A,F);Bq:=ChangeRing(B,F);
      usable:=Rank(Aq) eq n;
    catch err
      usable:=false;
    end try;
    if not usable then q:=NextPrime(q);continue;end if;
    image:=Aq^-1*Bq;
    correction:=ChangeRing((image-ChangeRing(accumulated,F))/(F!modulus),Integers());
    accumulated+:=modulus*correction;modulus*:=q;used+:=1;
    if used eq next_check then
      candidate:=ZeroMatrix(Rationals(),n,k);good:=true;Zm:=Integers(modulus);
      for i in [1..n],j in [1..k] do
        ok,value:=RationalReconstruction(Zm!accumulated[i,j]);
        if not ok then good:=false;break;end if;
        candidate[i,j]:=value;
      end for;
      if good and A*candidate eq B then
        if profile then printf "EFR_CRT_SOLVE dimension=%o rhs=%o primes=%o certified=true\n",n,k,used;end if;
        return candidate;
      end if;
      if profile then printf "EFR_CRT_SOLVE dimension=%o rhs=%o primes=%o reconstructing=true\n",n,k,used;end if;
      next_check:=Maximum(used+1,Ceiling(3*used/2));
    end if;
    q:=NextPrime(q);
  end for;
  if profile then print "EFR_CRT_SOLVE fallback=native";end if;
  X:=Transpose(Solution(Transpose(A),Transpose(B)));assert A*X eq B;
  return X;
end function;

efr_inflate_polynomial_rows := function(B,d,H)
  if Degree(H) eq 0 then return B;end if;
  width:=Ncols(B) div d;new_width:=width+Degree(H);R:=Parent(H);
  C:=ZeroMatrix(Rationals(),Nrows(B),d*new_width);
  for i in [1..Nrows(B)],j in [0..d-1] do
    polynomial:=(R![B[i,j*width+k]:k in [1..width]])*H;
    for k in [0..new_width-1] do C[i,j*new_width+k+1]:=Coefficient(polynomial,k);end for;
  end for;
  return C;
end function;

efr_short_lattice := function(B : profile:=false,label:="lattice")
  // Saturation computes row_Q(B) intersect Z^n. LLL directly on that basis
  // avoids the coefficient explosion of an intervening Hermite form.
  Z:=Transpose(efr_integer_columns(Transpose(B)));
  // Precondition very large entries before saturation. This changes only
  // the integer generators, not their Q-span or the saturated lattice.
  started:=Cputime();
  height:=Maximum([Integers()|0] cat [Abs(c):c in Eltseq(Z)]);
  if height gt 2^128 then
    Z:=LLL(Z);
    if profile then printf "EFR_LATTICE stage=%o_precondition cpu=%o\n",label,Cputime(started);end if;
  end if;
  started:=Cputime();
  if profile then printf "EFR_LATTICE stage=%o_saturation event=start rows=%o columns=%o\n",label,Nrows(Z),Ncols(Z);end if;
  V:=Saturation(Z);
  if profile then printf "EFR_LATTICE stage=%o_saturation cpu=%o\n",label,Cputime(started);end if;
  started:=Cputime();L,T:=LLL(V);
  if profile then printf "EFR_LATTICE stage=%o_lll cpu=%o\n",label,Cputime(started);end if;
  assert T*V eq L and Abs(Determinant(T)) eq 1;
  assert Nrows(L) eq Nrows(B);
  return ChangeRing(L,Rationals());
end function;

efr_short_p_lattice := function(B,p : profile:=false,label:="lattice")
  // QC needs the lattice at p, not its saturation at every rational prime.
  // Primitive integer rows preserve the Q-span.
  // p-saturation followed by unimodular LLL gives the unique p-saturated
  // Z_(p)-lattice in this rational subspace. Other prime indices are irrelevant.
  Z:=Transpose(efr_integer_columns(Transpose(B)));
  if Nrows(Z) eq 0 then return ChangeRing(Z,Rationals());end if;
  started:=Cputime();
  if profile then printf "EFR_LATTICE stage=%o_p_precondition event=start rows=%o columns=%o\n",label,Nrows(Z),Ncols(Z);end if;
  original:=Z;Z,T:=LLL(Z);
  assert T*original eq Z;
  assert Nrows(Z) eq Nrows(B) and Abs(Determinant(T)) eq 1;
  if profile then printf "EFR_LATTICE stage=%o_p_precondition cpu=%o\n",label,Cputime(started);end if;
  started:=Cputime();
  if profile then printf "EFR_LATTICE stage=%o_p_saturation event=start\n",label;end if;
  V:=ChangeRing(efr_p_saturate(Z,p:profile:=profile),Integers());
  if profile then printf "EFR_LATTICE stage=%o_p_saturation cpu=%o\n",label,Cputime(started);end if;
  started:=Cputime();L,T:=LLL(V);
  assert T*V eq L and Abs(Determinant(T)) eq 1;
  assert Nrows(L) eq Nrows(B) and Rank(ChangeRing(L,GF(p))) eq Nrows(L);
  if profile then printf "EFR_LATTICE stage=%o_p_lll cpu=%o certified=true\n",label,Cputime(started);end if;
  return ChangeRing(L,Rationals());
end function;

efr_short_complement := function(B,L,p)
  // Both rows span their nested p-saturated Z_(p)-lattices. A full-rank
  // minor mod p certifies the complement and preservation of the Hodge flag.
  C:=VerticalJoin(ChangeRing(B,GF(p)),ChangeRing(L,GF(p)));
  rows:=efr_pivots(Transpose(C));
  assert #rows eq Nrows(L) and rows[1..Nrows(B)] eq [1..Nrows(B)];
  return RowSubmatrix(L,[i-Nrows(B):i in rows|i gt Nrows(B)]);
end function;

efr_shorten_differentials := function(B0,B1,B2,Bexact,d,H,p : profile:=false,
    saturation:="p_local")
  // Work inside the same degree-bounded spaces, preserving the Hodge flag.
  // Only rational representatives change; exact forms and all quotient maps
  // are subsequently built from the resulting rows in the usual way.
  t:=Cputime();
  A0:=efr_deflate_polynomial_rows(B0,d,H);
  A1:=efr_deflate_polynomial_rows(B1,d,H);
  A2:=efr_deflate_polynomial_rows(B2,d,H);
  Aexact:=efr_deflate_polynomial_rows(Bexact,d,H);
  assert saturation in {"p_local","global"};
  short:=function(A,label)
    return saturation eq "global" select
      efr_short_lattice(A:profile:=profile,label:=label) else
      efr_short_p_lattice(A,p:profile:=profile,label:=label);
  end function;
  short0:=short(A0,"holomorphic");
  if profile then printf "EFR_SHORT_FORMS stage=holomorphic cpu=%o\n",Cputime(t);end if;
  // Include exact forms BEFORE shortening. An arbitrary chosen complement
  // can have huge coordinates although its de Rham classes admit small
  // representatives differing from it by exact differentials.
  // Reuse the reduced nested generators when enlarging the space. The
  // holomorphic-plus-exact lattice is saturated once, before the de Rham
  // enlargement, instead of feeding the original large rows to both calls.
  holomorphic_and_exact:=short(VerticalJoin(short0,Aexact),"holomorphic_exact");
  short01:=short(VerticalJoin(holomorphic_and_exact,A1),"de_rham");
  short1:=efr_short_complement(holomorphic_and_exact,short01,p);
  if profile then printf "EFR_SHORT_FORMS stage=de_rham cpu=%o\n",Cputime(t);end if;
  if Nrows(A2) gt 0 then
    short02:=short(VerticalJoin(short0,A2),"logarithmic");
    short2:=efr_short_complement(short0,short02,p);
  else
    short2:=A2;
  end if;
  if profile then printf "EFR_SHORT_FORMS stage=logarithmic cpu=%o\n",Cputime(t);end if;
  return efr_inflate_polynomial_rows(short0,d,H),
    efr_inflate_polynomial_rows(short1,d,H),efr_inflate_polynomial_rows(short2,d,H);
end function;
