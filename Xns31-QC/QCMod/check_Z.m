// check_Z.m
//
// Checks whether a rational 2g x 2g matrix Z satisfies the conditions
// (a)-(d) of [BDM+19, Section 4.4] for the class of a nice correspondence,
// with respect to a basis omega_1, ..., omega_2g of H^1_dR(X/Q).
//
// Conventions (the same as in QCMod):
//   * Z = sum_{i,j} Z[i,j] omega_i (x) omega_j;
//   * C[i,j] = omega_i cup omega_j; default: the standard symplectic matrix
//     C[i,g+i] = 1, C[g+i,i] = -1 (as in hecke_correspondence.m);
//   * the holomorphic forms are omega_i for i in hol (default [1..g]), so
//     Fil^1 H^1_dR is spanned by them;
//   * Frobenius acts by phi^* omega = F * omega (omega a column vector), and
//     condition (a) reads Transpose(F) * Z * F = p * Z (as in frobenius.m,
//     where g0 = -Transpose(F) * Z * f).
//
// Conditions:
//   (b) Z in Fil^1(H^1 (x) H^1): Z[i,j] = 0 whenever i and j are both
//       non-holomorphic indices.
//   (c) Z cup-products to zero: sum_{i,j} Z[i,j] * C[i,j] = 0.
//   (d) Z symmetrises to zero: Z is antisymmetric.
//   (a) Z is fixed by phi/p: Transpose(F) * Z * F = p * Z.
//
// (b), (c), (d) and Z <> 0 are checked exactly over Q. (a) involves the
// p-adic matrix F, so it can only be checked to finite precision: a failure
// is certified, a pass only shows (a) modulo p^P for the reported P.
// Optionally, if the exact rational matrix A of a Hecke operator (acting as
// the corresponding endomorphism on H^1_dR, in the same basis) is given, the
// code checks exactly whether Z * C lies in Q[A]. If A is known exactly,
// such a Z with (c) is the class of a nice correspondence, and then (a) and
// (b) hold automatically.
//
// Usage:
//   ok, report := CheckNiceZ(Z, g);
//   ok, report := CheckNiceZ(Z, g : F := F, p := p, NF := NF);
//   ok, report := CheckNiceZ(Z, g : A := A);
//   ok, report := CheckNiceZ(Z, g : Zp := Zpadic, NZ := n, p := p);
// ok is true iff all exact checks pass (and the optional checks that were
// requested do not certify a failure); report is an associative array.

function StandardSymplecticMatrix(g)
  C := ZeroMatrix(Rationals(), 2*g, 2*g);
  for i in [1..g] do
    C[i, g+i] := 1;
    C[g+i, i] := -1;
  end for;
  return C;
end function;

// Minimum p-adic valuation of the nonzero entries of a matrix over Q, or of
// all entries of a matrix over a p-adic ring or field.
function MinValuation(M, p)
  R := BaseRing(M);
  if Type(R) in {FldPad, RngPad} then
    vals := [];
    for c in Eltseq(M) do
      try
        Append(~vals, Valuation(c));
      catch e
        ;
      end try;
    end for;
  else
    vals := [Valuation(c, p) : c in Eltseq(M) | c ne 0];
  end if;
  return #vals eq 0 select Infinity() else Min(vals);
end function;

function CheckNiceZ(Z, g : C := 0, hol := [], F := 0, p := 0, NF := 0,
                     A := 0, Zp := 0, NZ := 0, verbose := true)
  n := 2*g;
  Z := ChangeRing(Z, Rationals());
  error if NumberOfRows(Z) ne n or NumberOfColumns(Z) ne n,
    "Z must be a 2g x 2g matrix";
  if C cmpeq 0 then
    C := StandardSymplecticMatrix(g);
  else
    C := ChangeRing(C, Rationals());
  end if;
  if #hol eq 0 then hol := [1..g]; end if;
  nonhol := [i : i in [1..n] | i notin hol];

  report := AssociativeArray();
  ok := true;

  // Sanity checks on the cup product matrix.
  report["C_antisymmetric"] := IsZero(C + Transpose(C));
  report["C_invertible"] := Determinant(C) ne 0;
  if not (report["C_antisymmetric"] and report["C_invertible"]) then
    ok := false;
  end if;

  // Z nonzero.
  report["nonzero"] := not IsZero(Z);
  ok := ok and report["nonzero"];

  // (d) antisymmetric.
  report["d_antisymmetric"] := IsZero(Z + Transpose(Z));
  ok := ok and report["d_antisymmetric"];

  // (b) Fil^1: the non-holomorphic x non-holomorphic block vanishes.
  report["b_Fil1"] := &and[Z[i,j] eq 0 : i in nonhol, j in nonhol];
  ok := ok and report["b_Fil1"];

  // (c) cup product zero (equivalently, the endomorphism has trace zero).
  cup := &+[Z[i,j]*C[i,j] : i in [1..n], j in [1..n]];
  report["c_cup_value"] := cup;
  report["c_cup_zero"] := cup eq 0;
  ok := ok and report["c_cup_zero"];

  // p-integrality of Z (Lemma 4.2 assumes this after rescaling).
  if p ne 0 then
    report["min_valuation_Z"] := MinValuation(Z, p);
  end if;

  // Optional: Z * C in Q[A], for the exact matrix A of a Hecke operator.
  if not (A cmpeq 0) then
    A := ChangeRing(A, Rationals());
    E := Z*C;
    powers := Matrix(Rationals(), [Eltseq(A^k) : k in [0..n-1]]);
    inQA, coeffs := IsConsistent(powers, Vector(Rationals(), Eltseq(E)));
    report["ZC_in_QA"] := inQA;
    if inQA then report["ZC_polynomial_coefficients"] := coeffs; end if;
    report["ZC_commutes_with_A"] := E*A eq A*E;
    ok := ok and inQA;
  end if;

  // Optional: Z agrees with a p-adic class Zp modulo p^NZ.
  if not (Zp cmpeq 0) then
    error if p eq 0 or NZ eq 0, "give p and NZ together with Zp";
    K := pAdicField(p, NZ + 10);
    D := ChangeRing(Z, K) - ChangeRing(Zp, K);
    vD := MinValuation(D, p);
    report["agrees_with_Zp_to"] := vD;
    report["agrees_with_Zp_mod_p^NZ"] := vD ge NZ;
    ok := ok and (vD ge NZ);
  end if;

  // Optional: (a) to finite precision.
  // If F' approximates the true F with ord(F - F') >= NF entrywise, then
  // ord((F^T Z F - p Z) - (F'^T Z F' - p Z)) >= NF + v(Z) + min(0, v(F')),
  // so (a) implies ord(R) >= P for the computed residual R.
  if not (F cmpeq 0) then
    error if p eq 0 or NF eq 0, "give p and NF together with F";
    R0 := BaseRing(F);
    vZ := MinValuation(Z, p);
    vF := MinValuation(F, p);
    P := NF + vZ + Minimum(0, vF);
    if Type(R0) in {FldPad, RngPad} then
      // Work with Magma's tracked precision as well: an entry only certifies
      // a failure if it has a nonzero digit below both P and its own
      // absolute precision.
      K := Type(R0) eq RngPad select FieldOfFractions(R0) else R0;
      Fk := ChangeRing(F, K);
      Zk := ChangeRing(Z, K);
      Res := Transpose(Fk)*Zk*Fk - p*Zk;
      fail := false; Pcheck := P; vRes := Infinity();
      for c in Eltseq(Res) do
        cap := Minimum(P, AbsolutePrecision(c));
        Pcheck := Minimum(Pcheck, cap);
        v := Valuation(c);
        vRes := Minimum(vRes, v);
        if v lt cap then fail := true; end if;
      end for;
    else
      Fq := ChangeRing(F, Rationals());
      Res := Transpose(Fq)*Z*Fq - p*Z;
      vRes := MinValuation(Res, p);
      Pcheck := P;
      fail := vRes lt P;
    end if;
    report["a_residual_valuation"] := vRes;
    report["a_checked_to_precision"] := Pcheck;
    report["a_consistent"] := not fail;          // pass: (a) holds mod p^Pcheck
    report["a_certified_failure"] := fail;
    ok := ok and not fail;
  end if;

  if verbose then
    printf "CheckNiceZ (g = %o)\n", g;
    printf "  Z nonzero:                     %o\n", report["nonzero"];
    printf "  (d) antisymmetric:             %o\n", report["d_antisymmetric"];
    printf "  (b) in Fil^1:                  %o\n", report["b_Fil1"];
    printf "  (c) cup product zero:          %o (value %o)\n",
      report["c_cup_zero"], report["c_cup_value"];
    if IsDefined(report, "min_valuation_Z") then
      printf "  min v_p(Z):                    %o\n", report["min_valuation_Z"];
    end if;
    if IsDefined(report, "ZC_in_QA") then
      printf "  Z*C in Q[A]:                   %o (commutes with A: %o)\n",
        report["ZC_in_QA"], report["ZC_commutes_with_A"];
    end if;
    if IsDefined(report, "agrees_with_Zp_to") then
      printf "  agrees with p-adic Z to:       %o digits\n",
        report["agrees_with_Zp_to"];
    end if;
    if IsDefined(report, "a_consistent") then
      if report["a_consistent"] then
        printf "  (a) holds modulo p^%o (residual valuation %o)\n",
          report["a_checked_to_precision"], report["a_residual_valuation"];
      else
        printf "  (a) FAILS: residual valuation %o < %o (certified)\n",
          report["a_residual_valuation"], report["a_checked_to_precision"];
      end if;
    end if;
    printf "  all requested checks pass:     %o\n", ok;
  end if;

  return ok, report;
end function;

/* Examples (classes from the papers; both should pass (b)-(d)):

   // X_s(13), [BDM+19, Section 6.4], g = 3, q = 7:
   Z1 := Matrix(Rationals(), 6, 6,
     [0, -976, -1104, 10, -6, 18,
      976, 0, -816, -3, 1, 3,
      1104, 816, 0, -3, 3, -11,
      -10, 3, 3, 0, 0, 0,
      6, -1, -3, 0, 0, 0,
      -18, -3, 11, 0, 0, 0]);
   CheckNiceZ(Z1, 3 : p := 17);

   // X_0^+(107), [Alg, (5.3)], g = 2, p = 61:
   Z := Matrix(Rationals(), 4, 4,
     [0, 2/3, -2, 4,
      -2/3, 0, 4, 2,
      2, -4, 0, 0,
      -4, -2, 0, 0]);
   CheckNiceZ(Z, 2 : p := 61);
*/
