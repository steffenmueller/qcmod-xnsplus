# QCMod: detailed catalogue of changes from the published QCMod to this repository

Prepared 24 October 2026, revised 27 October 2026 for the `qcmod-xnsplus`
repository. Summary of the ten most significant changes:
`QCMod_changes_top10.md`.

## 0. Conventions

- OLD = `<file>` in the committed QCMod, github.com/steffenmueller/QCMod at
  commit `cd7d336` (29 May 2026, the current head). Old line numbers were read
  in a copy of that commit with a few local edits (it asserted
  split-versus-trace equality of the Hodge data). Relative to the
  commit, the quoted old line numbers are too large by 1 in `qc_modular.m` lines
  7–340 and by up to 6 after that, by 2 in `applications.m` lines 1–719 and by
  110 after that, and by up to 20 in `hodge.m`.
- NEW = `Code/QCMod/<subfolder>/<file>` in the `qcmod-xnsplus`
  repository (26 October 2026). The old top-level file names survive as two-line
  loaders; line numbers below refer to the subfolder implementations:
  `proof_assembly/qc_modular.m` (Q), `proof_assembly/applications.m` (A),
  `height_calculations/heights.m` (H), `height_calculations/height_pairing.m`
  (HP), `hodge_structures/*`, `frobenius_structures/*` (fs/),
  `disk_computations/*` (dc/), `curve_geometry/*` (cg/).
- Not in this repository: the old or new files `mws_qc.m`, `howe_zhu.m`,
  `models_X0Nplus_g2g3.m`, `divisor_heights.m`, `qc_init_g2.m`,
  `prepared_radix.m`, `hensel.m`, `hecke_correspondence_new.m`
  and the example scripts for other curves. Entries below that concern them are
  kept for completeness and marked.
- "The full fork" is the authors' development tree of the engine, which is not
  public. "The corrected Section 4" is the authors' corrected version of
  Section 4 (the precision analysis) of "Quadratic Chabauty for modular curves:
  algorithms and examples"; it is not distributed with this repository.
- Classes: **T** theoretical (the certified mathematics changes: object, space,
  basis, hypothesis, certificate, precision bound or proof), **C** computational
  (same quantity, different algorithm or representation), **X** correctness (bug
  fix changing outputs), **I** instrumentation (options, exports, timing).
  Significance 1–5.
- Verified unchanged by `diff`: `second_patch_quartic.m`, `QCModQuartic`, the
  core of `coleman_integrals.m` (set_point … coleman_integrals_on_basis_divisors),
  `coho.m` lines 1–398 (auxiliary polynomials, residues, W0/W∞ matrices),
  `height()`, `expand_algebraic_function`, `teichmueller_pt`, `are_congruent`,
  `lindepQp`; also `mws_qc.m`, `howe_zhu.m`, `models_X0Nplus_g2g3.m` in the
  full fork (not included here).

---

## 1. Main pipeline (`qc_modular.m`)

| #    | Change                                               | Old → New                                                                                                                                                                                                                                                                                                                                                                                                                                             | Class                      | Sig |
| ---- | ---------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------- | --- |
| 1.1  | Default number of QC functions                       | `number_of_correspondences := rho−1` (110) → `Min(2, rho−1)` (Q1129)                                                                                                                                                                                                                                                                                                                                                                                  | C                          | 2   |
| 1.2  | `use_polys` → `polys`; single `hecke_corr` entry     | two code paths (231–235) → one (Q1545)                                                                                                                                                                                                                                                                                                                                                                                                                | C                          | 1   |
| 1.3  | Hecke source from exact holomorphic operators        | none → `hecke_holomorphic_operators/_provider`, `AlternativeHeckeCorrespondences` (fs/hecke_algebra.m 177–188): exact closure of the algebra, separating element lifted to H¹ (Neumann bound), `Z = (g·B_i − Tr B_i)·C⁻¹`                                                                                                                                                                                                                             | T                          | 4   |
| 1.4  | Height-fit option family                             | none → `height_pairing_basis_method`, `_operators`, `_min_precision` (3), `_min_heldout`, `_holdout_rows/_points`, `_training_points`, `_training_only`, `_max_points` (2), `root_recovery_points`, `away_height_function`, `joint_target_vectors`, `requested_fit_precision`, `certified_hecke_minpoly`, `target_values_list`, `number_of_height_correspondences`, `height_preparation_only`; validation block Q934–966                              | I (semantics in §4)        | 2   |
| 1.5  | Point options                                        | `Q_points(data,1000)` → `known_points := rational_points`; `qp_skip_disk_indices/_affine_residues` (the affine certificate then covers only retained disks and the returned `bool` does not record it, Q798–800); `qp_allow_expensive_minpoly_lift`; bounded `Qp_points` retry (`qp_max_lift_attempts` = 4, old loop unbounded, 161–168 → Q1374–1395)                                                                                                 | T for skips, C/X otherwise | 3   |
| 1.6  | Base point `[0,0]`                                   | `IsZero(base_point)` treated the valid point (0,0) as "none" (196) → `QC_explicit_base_point_supplied`; error if not a good affine point (Q1432–1448)                                                                                                                                                                                                                                                                                                 | X                          | 2   |
| 1.7  | Series-precision floor                               | `prec := Max([prec,100,tadicprec])` (150) → `Max([prec,2*N,tadicprec])` (Q1354); relies on the tail checks (§6.3, §7.1)                                                                                                                                                                                                                                                                                                                               | T (also C)                 | 3   |
| 1.8  | Symplectic complement                                | `symplectic_basis(cpm)` (137) → `symplectic_complement` with `assert T·cpm·Tᵗ = standard` (Q1208; hodge_structures/symplectic_basis.m 695–722); integrality checked on all components, old only `Coefficients(w[1])` (140 → Q1232–1236)                                                                                                                                                                                                               | C + X                      | 3   |
| 1.9  | Cohomology construction                              | `h1_basis` then full `coleman_data(useY)` (101, 147) → `cohomology_static_data`, setup, H¹(X)→H¹(Y) promotion, checkpoints, `precomputed_*` with consistency asserts (Q1003–1334)                                                                                                                                                                                                                                                                     | C                          | 2   |
| 1.10 | Correspondences rescaled to p-integral               | none → `Z := p^{max(0,−v(Z))}·Z`, away heights, joint targets and target values multiplied by the same scale (Q1549–1572)                                                                                                                                                                                                                                                                                                                             | T (also C)                 | 3   |
| 1.11 | CHECK_Z                                              | none → `CheckNiceZ` exact (b)(c)(d) and `Z·C ∈ Q[Tq]` (check_Z.m 69–210); F p-integral else `NOT_CERTIFIED`; (a) `FᵀZF = pZ` mod `p^{Ncorr+v(Z)+min(0,v(F))}`, F convention enforced (Q1615–1644)                                                                                                                                                                                                                                                     | T                          | 5   |
| 1.12 | Certified Hecke minimal polynomial                   | none → `Evaluate(certified_hecke_minpoly, Tq) ≡ 0 mod p^Ncorr` asserted (Q1645–1649)                                                                                                                                                                                                                                                                                                                                                                  | T                          | 3   |
| 1.13 | "Tq generates" test removed                          | `IsDiagonal(Tq) or deg charpoly < 2g → error` (245–247) → removed (Q1664: not a generation test; generic pairing needs no cyclic generator); span check `dim < rho−1` kept (Q1671–1676)                                                                                                                                                                                                                                                               | T                          | 3   |
| 1.14 | `Ncorr ≤ 0` rejected                                 | — → error (Q1611–1614)                                                                                                                                                                                                                                                                                                                                                                                                                                | X                          | 1   |
| 1.15 | Auxiliary height-only correspondences                | heights only from the QC correspondences (327–539) → loop over `height_correspondence_limit` correspondences; those beyond `number_of_correspondences` give height rows only, on rational-point disks only; loop stops when fit is full-rank with enough held-out rows and precision ≥ `requested_fit_precision` (Q1574–1591, 1939–1941, 2861–2865); `HEIGHT_FAMILY_TOO_SMALL` if the family cannot reach the dimension (Q1916–1921)                  | T (also C)                 | 3   |
| 1.16 | Unit-root splitting certified                        | echelon at N−2, no precision (270–288) → same construction with `abs_coerce`, `Nsplit = min(n_W+v, n_W+2v+min v(W))`, saturated Z-basis of the unit-root space, `Φ = Fᵀ` block structure (det A unit, C ≡ 0 mod p), `Nsplit := min(Nsplit, v(E′))` (Q1709–1771)                                                                                                                                                                                       | T                          | 4   |
| 1.17 | Hecke-equivariant splitting                          | `equivariant_splitting(Tq)` unconstrained exact solve (290) → symmetric (isotropic) Sylvester system; exact rational solve verified exactly ⇒ `Nsplit = ∞`; else Smith form over `Z/p^n`, p-adic rank must equal exact rank, `Nsplit = min(n−v_piv, n−2v_piv+v_b)` (dc/finite_splitting.m 6–95); certified T precision `min(N, N+1+2v(F⁻¹), v(T−(F+pF⁻¹)))` (100–107); for q ≠ p or supplied operators the old routine with `Nsplit = ∞` (Q1774–1784) | T                          | 4   |
| 1.18 | Supplied `eqsplit` verified                          | only the N−3 assert (294–298) → exact equivariance, symmetric lower block, identity upper block, else `Nsplit` from residual (Q1786–1797)                                                                                                                                                                                                                                                                                                             | T                          | 3   |
| 1.19 | Equivariance threshold                               | `≥ N−3` (298) → `≥ Min(N−3, Nsplit)` (Q1807)                                                                                                                                                                                                                                                                                                                                                                                                          | T                          | 2   |
| 1.20 | `Nsplit` capped into `Nend`                          | `Nend = min(Nexpansions, Nhtcoeffs)` (619) → additionally `Nend ≤ Nsplit + 4·min(0,c₁,v(β_Fil)) + min(0, v(C⁻¹))` (Q3077–3096)                                                                                                                                                                                                                                                                                                                        | T                          | 4   |
| 1.21 | `Nhodge`                                             | `Ncorr + min(0, pole order)` (350) → `Ncorr + min(0, λ)` over `QC_admissible_Z_basis(g)` (Q664–681, 2095–2133); needs standard cup product + holomorphic-first; restored checkpoints keep the pole-order value                                                                                                                                                                                                                                        | T                          | 4   |
| 1.22 | Hodge call                                           | `hodge_prec := 5`, split and trace both computed and asserted equal (337–351, local edit) → `hodge_prec := N`, method selection, cached ambient, fallback to split after 3 failures or `hodge_max_prec`, optional `hodge_validate` (Q1969–2093)                                                                                                                                                                                                  | C                          | 2   |
| 1.23 | `minvalgammafils`                                    | rational-function coefficient bound only (359–363) → minimum with the actual disk expansions (Q2486–2495)                                                                                                                                                                                                                                                                                                                                             | X                          | 2   |
| 1.24 | Pairing basis                                        | cyclic `E1(P)·Tq^i` (433–467) → Smith kernel of symmetric `T·B = B·Tᵗ`, dimension inferred, precision certified (HP 25–87, Q1886–1912); cyclic mode kept but refused at valF (Q3057–3061); `QC_saturated_equivariant_bilinear_basis` (Q536–652) appears unreachable                                                                                                                                                                                   | T                          | 5   |
| 1.25 | Fit of the coefficients                              | g×g inverse at the first g independent points (477–514, 545–556) → masked subset enumeration (≤ `height_pairing_max_points`, budget 100000) by rank and condition score, exact pivot solve with inversion cap, every row (training and held-out) must agree at ≥ `min_precision` digits (HP 135–313, Q2652–2902)                                                                                                                                      | T (also C)                 | 5   |
| 1.26 | Away heights and targets                             | commented out (17, 651–655) → `away_height_function` added to the fit RHS (Q2726–2732), `target_values_list` per correspondence in root finding (Q3133–3183), joint target labels (Q3456–3472, joint_targets.m 3–19); contract: callback vanishes at the base point and targets supplied (local_height_contract.m 18–30)                                                                                                                              | T                          | 5   |
| 1.27 | Whole-point hold-out disk check and control recovery | none (old sanity check commented out, 746–775) → evaluate `F_k` at held-out points, residual ≥ `min(Nend, prec, tail bound)` else error (Q3101–3121); `QC_check_recovered_controls` (joint_targets.m 45–76)                                                                                                                                                                                                                                           | T                          | 3   |
| 1.28 | Tensor precision into `Nexpansions`                  | `Nexpansions[k] := Ncurrent` (537) → `min(Ncurrent, jetcap)` with the tensor cap `space.precision + v(E1) + v(E2)` (Q2788–2810)                                                                                                                                                                                                                                                                                                                       | T                          | 3   |
| 1.29 | Legacy dual-basis coefficients capped                | Magma tracked precision only (549–553) → inversion bound `capht = min(Nhts+v_mat, NE1E2Ps+2v_mat+v(h))`, error if not certified (Q2912–2916); reachable only in cyclic mode                                                                                                                                                                                                                                                                           | T                          | 2   |
| 1.30 | valF constant                                        | `c₁ + min(c₂, c₁+c₃+2v(changebasis))` (606–614) → `min(c₁+c₂, c₁+v(Q_h), v(Q_h·β_Fil))` from the assembled bilinear form; p-integral basis required; `flog`; `VALF_CONSTANT` printed (Q3024–3069)                                                                                                                                                                                                                                                     | T (also X)                 | 5   |
| 1.31 | Lemma 4.7 hypothesis                                 | checked at the truncation order only (658, 679) → minimum over `{precf, q, pq}` with q the next power of p (Q3173–3181, 3207–3209)                                                                                                                                                                                                                                                                                                                    | T + X                      | 4   |
| 1.32 | Root finding per target, zero certificates           | `F = 0` only (655) → `F = target` for each target; `zeroes_certificate` and `_common_roots.tsv` written (Q3133–3345, 3484–3509)                                                                                                                                                                                                                                                                                                                       | T / I                      | 4   |
| 1.33 | Unresolved disks                                     | assertion failures (687) → `root_prec = 0` sentinel marks the disk for that correspondence; intersection anchored on informative correspondences; error if no correspondence is informative on a disk (Q3185–3227, 3415–3478)                                                                                                                                                                                                                         | T + X                      | 4   |
| 1.34 | `min_root_prec ≥ requested_fit_precision`            | — → `QC_ROOT_TARGET_UNMET` (Q3481–3483)                                                                                                                                                                                                                                                                                                                                                                                                               | T                          | 2   |
| 1.35 | Good-disk mask per correspondence                    | `G_list` of the last correspondence reused (568) → `final_good_disk_masks[k]` (Q2950); no observable difference expected                                                                                                                                                                                                                                                                                                                              | X (latent)                 | 1   |
| 1.36 | `height_preparation_only` receipt                    | — → returns `<data, hodge, frobenius, eqsplit, training points, correspondences, coeffs, dimension, precision, rows, cpm>` (Q2926–2936)                                                                                                                                                                                                                                                                                                               | I                          | 2   |
| 1.37 | Return values / meaning of success                   | same 6-tuple and `bool = (#fake = 0)`; success now also implies CHECK_Z, Nsplit/λ/fit certificates, held-out agreement, hold-out disk checks, control recovery, no fully unresolved disk                                                                                                                                                                                                                                                              | T                          | 3   |
| 1.38 | Caching/method options                               | `frobenius_backend`, `hodge_*`, `precomputed_*`, `cohomology_*`, `coleman_reduction_method`, `frobenius_*`, `frob_*`, `height_algebra_method`, `checkpoint_prefix`, `timing_file`, `qc_zeroes_*` (Q685–734)                                                                                                                                                                                                                                           | C / I                      | 1   |
| 1.39 | `QCModQuartic`                                       | textually identical (868–963 → Q3585–3669); inherits the new defaults                                                                                                                                                                                                                                                                                                                                                                                 | —                          | 1   |

---

## 2. Hecke correspondences and the cohomology setup

### 2.1 Hecke correspondences (`hecke_correspondence_new.m` → fs/hecke_correspondence.m, check_Z.m, fs/hecke_algebra.m)

| #     | Change                                   | Old → New                                                                                                                                                                                                                                               | Class         | Sig   |     |
| ----- | ---------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------- | ----- | --- |
| 2.1.1 | Precision budget at q = p                | `v(det F⁻ᵀ) + 1 + v(D)` (55–62) → `HeckeAtPrimePrecision`: cap `N + min(0, 1+2v)` with v = min v(F⁻ᵀ) (Neumann), minimum with recognition residual `v(A − A_q)` and telescoped error of `poly(A)`; `prec_loss_bd := safe_precision − N` (6–27, 104–119) | T             | 4     |     |
| 2.1.2 | Generated polynomials                    | `2g·x^i − Tr(A^i)` (74) → `x^i − Tr(A^i)/(2g)`, `prec_loss_bd −:= v(2g)` (95–97)                                                                                                                                                                        | T (rescaling) | 2     |     |
| 2.1.3 | Trace-zero repair                        | silent sparse `W/2` perturbation (80–88) → error if `v(Tr(Z·C)) < certified precision`; scalar correction `−(tr/2g)·C⁻¹` inside Q[A] when 2g is a p-unit; sparse only when p                                                                            | 2g (121–150)  | X + T | 3   |
| 2.1.4 | `use_polys` legacy formula removed       | `Z_i = Tr(f₁(T))f_i(T) − Tr(f_i(T))f₁(T)` (hecke_correspondence.m 97–119) → `Z = poly(A)·C⁻¹` with trace check                                                                                                                                          | T             | 2     |     |
| 2.1.5 | CHECK_Z                                  | see 1.11                                                                                                                                                                                                                                                | T             | 5     |     |
| 2.1.6 | Exact holomorphic Hecke algebra (opt-in) | see 1.3; `modular_holomorphic.m` hard-codes levels 67, 73 via q-expansions                                                                                                                                                                              | T             | 3     |     |

### 2.2 Integral bases, H¹ basis, linear algebra (`coho.m`, `singleintegrals.m` → cg/*, fs/singleintegrals.m)

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 2.2.1 | Integral bases W0, W∞ | `mat_W0/mat_Winf` (Magma maximal orders) verbatim (singleintegrals.m 62–71) → `efr_model_bases` (cg/model_precompute.m 277–317): balanced `V0 = TP·W0`, `V∞ = W·V0` with **diagonal** W, LLL height reduction within the pole filtration; certificates: polynomial inverse, transition in 1/x, p-integrality; fallback to raw bases. Same orders, different bases; all downstream coordinates differ | T + C | 5 |
| 2.2.2 | W0 by certified nodal normalisation | `MaximalOrderFinite` (coho.m 1–17) → `NodalOrder(f)` with `IsSquarefree(disc)` certificate, fallback (cg/nodal_order.m 10–96) | C | 3 |
| 2.2.3 | Residue Jordan forms | `JordanForm` per factor (coho.m 184–208) → `FastJordan0` closed forms for rank ≤ 1 residues with asserted identities (cg/fast_jordan.m) | C | 3 |
| 2.2.4 | G∞ by gauge transform | direct formula (76) → `W·G0·W⁻¹ + W′W⁻¹` using diagonal W (fs/singleintegrals.m 147–155) | C | 1 |
| 2.2.5 | Finite residue kernel | dense `matres0`, `Kernel ∩ Kernel` (456–486) → CRT generators from the Jordan data, residue matrix not formed (`deferred`, coho.m 833–937, 1198–1316); full local certificate only under `validate_cohomology_linear_algebra` (default off) | C | 4 |
| 2.2.6 | Kernels and complements | Magma `Kernel`, `meet`, `Complement` (440–583) → modular pivots + Dixon exact solves with `assert A·X = B`, `assert K·A = 0` (cg/exact_linear_algebra.m 49–162); complement vectors differ from Magma's | C | 4 |
| 2.2.7 | p-saturation of the H¹ lattice | none → `efr_p_saturate` of b0, b0∪b1, b0∪b1∪b2 (coho.m 1531–1565); spans of Fil¹, H¹(X), H¹(Y) preserved, basis p-primitive | T + C | 4 |
| 2.2.8 | Height shortening of differentials | none → above 10^192-digit coefficients: deflate by removable support, saturate and LLL nested lattices including exact forms, re-inflate (cg/exact_linear_algebra.m 297–390); representatives of classes change modulo exact forms | T + C | 3 |
| 2.2.9 | `quo_map` | full inverse `Matrix(b)⁻¹` (606) → structured block inverse of the core only, selected columns (coho.m 682–796) | C | 3 |
| 2.2.10 | Prepared residue maps | recomputed per monomial (473–484) → precomputed Laurent data and inverses (coho.m 1039–1068) | C | 2 |
| 2.2.11 | Infinity constraints by coefficient shifting | per-monomial (430–452) → shifted W⁻¹ once, spot-check against old formula on five rows (coho.m 1151–1172) | C | 2 |
| 2.2.12 | Static/setup split, checkpoints, reuse | two full `basis_coho` runs → `cohomology_static_data`, `..._from_static`, `coleman_data_with_frob_images_from_setup` (fs/singleintegrals.m 95–228, 634–718) | C | 2 |
| 2.2.13 | H¹(X) → H¹(Y) promotion | second `basis_coho(useY)` (qc 147) → `cohomology_setup_Y_from_h1_setup` with exact identities `M_c·P_c = I`, `transform·old = new` (471–617); fallback to recomputation | C | 3 |
| 2.2.14 | Legacy checkpoint upgrade, cross-prime ambient reuse | none → `cohomology_upgrade_legacy_h1_setup`, `..._from_cache` rescaling a basis saturated at p′ for use at p (285–410); opt-in | T (opt-in) | 2 |
| 2.2.15 | Exact floor-log in `delta`, `Nmax` | real `Log` (81, 1–16) → `flog` | X | 2 |
| 2.2.16 | Rational connection | finite rings only (frobenius.m 22) → `ConnectionNeedsRationals` ⇒ O = Q, `ConnectionInputCap` asserting F, Z, W0, W0⁻¹, Q, z p-integral and returning `min(N, gcap, zfcap, etacap)`; bounded contraction modulo `p^{M+s+t}` (fs/rational_connection.m 32–160) | T + C | 3 |
| 2.2.17 | Frobenius contraction reuse across Z | per-Z products → `V8PrepareFrobeniusReuse`, universal product over an exact Hecke algebra, optional reference assert (fs/correspondence_reuse.m 10–141) | C | 2 |
| 2.2.18 | Normalized-algebra diagnostics (opt-in) | none → `AlternativeNormalizedAlgebra` certificates (cg/normalized_algebra.m) | C | 1 |

---

## 3. Hodge filtration, cup product, symplectic basis (`hodge.m`, `symplectic_basis.m` → hodge_structures/*)

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 3.1 | Method | generic routine with `assert #infplaces eq 1` and a splitting field, fallback to splitting-field routine (hodge.m 5–562) → `hodge_method ∈ {hybrid (default), placewise, split}` (Q934–937, 1996–2056; hodge_hybrid.m 257–922, hodge.m 45–342, 344–624) | C + T (restriction removed) | 4 |
| 3.2 | Linear algebra | over the splitting field (hodge.m 141–154, 235) → trace or Q-coordinate equations over Q (hodge.m 14–37, 185–219; hodge_hybrid.m 87–99, 630–637) | C | 3 |
| 3.3 | Z-independent ambient caching | recomputed per call → ambient record, Z-independent η matrix and γ matrices cached across correspondences and for the λ-basis (hodge_hybrid.m 16–26, 115–175; Q1848–1882) | C | 3 |
| 3.4 | Exact connection at infinity | `Expand(…, RelPrec := prec+3)` at function-field places (hodge.m 80–124) → `U′ = AU`, `U(0) = I` solved over Q (infinity_connection.m 17–80) with hypotheses "regular-singular connection", "unramified fibre of total degree n" and assertions (defect, no residues on H¹ rows, η residue matrix of rank n−1); only initial values live in residue fields (hodge_hybrid.m 180–255) | C + T | 4 |
| 3.5 | Degree bound for γ_Fil | unbounded `degx +:= 1` loop (186–242) → `gamma_bound = 2·pole + inverse_transition_pole`, error beyond it (hodge_hybrid.m 189–194, 796–800); connection path only | T | 3 |
| 3.6 | Local precision regime | `hodge_prec := 5`, `RelPrec := prec+3`, unbounded +5 retries → `hodge_prec := N`, absolute-precision completions with guards 5 / 4g+5, per-place retries driven by product-precision floors, `hodge_max_prec = 30` (hodge_hybrid.m 280–281, 514–603; Q702, 730, 2066–2079) | C / T | 3 |
| 3.7 | Absolute-precision assertions before reading coefficients | none → `assert AbsolutePrecision(·) ≥ 0` at every residue/principal-part read in hybrid (hodge_hybrid.m 125, 147, 747, 813, 869–882) | X / T | 3 |
| 3.8 | Exact validation (`hodge_validate`) | split-vs-trace equality assert in the locally edited copy → recompute residue, principal part and base-point conditions exactly (hodge_hybrid.m 862–913); off by default, on after a failure | T (optional) | 3 |
| 3.9 | `Nhodge` by λ-bound | see 1.21 | T | 5 |
| 3.10 | Fallback policy | generic → split on error → ambient → split; driver: 3 attempts or max prec, then split, else error (Q2057–2091) | C | 2 |
| 3.11 | Base-point normalisation | function-field place `bpt` (qc 208) → cached rationals `x_bpt`, `b0_bpt`; no place needed on the connection path (hodge_hybrid.m 322–323, 850–854) | C | 2 |
| 3.12 | Residue fields and places | per-root subfields / compositum (hodge.m 45–61, 320–341) → `OptimizedRepresentation`, reuse by isomorphism class, degree-one place via `TwoGenerators` (hodge_hybrid.m 429–505) | C | 2 |
| 3.13 | Shared cup/Hodge expansions | independent (symplectic_basis.m 55–67; hodge.m 74–136) → hybrid cup product at `N` exports a local-expansion cache, transported through the symplectic change (symplectic_basis.m 479–543; Q1218–1228) | C | 3 |
| 3.14 | Checkpointing | none → lean ambient checkpoint and per-correspondence `<η, β, γ, loss, prec, validated>`; restored correspondences accepted after dimension checks only and skip λ (Q1973–1994, 2144–2146) | C + T | 3 |
| 3.15 | Sign convention | unchanged; comment relating Ω = −Ω_x to (4.1)/−(4.2) added (hodge.m 124–129) | I | 1 |
| 3.16 | Cup-product strategy | `split := false` trace path with retries (qc 125–134; symplectic_basis.m 94–155) → auto cascade; with a static cache `efr_rational_trace_cup` (infinity_connection.m 94–114) with assertions (zero residues, antisymmetric full-rank matrix, zero holomorphic block, holomorphic rows integral), deterministic precision `2·pole+2`, no retry | C + T | 4 |
| 3.17 | `symplectic_complement` | g²-variable system (symplectic_basis.m 160–249) → one g×g inverse plus antisymmetrisation, `assert T·C·Tᵗ = standard` (695–722); old routine retained | C + T | 3 |
| 3.18 | Standardness tracking | implicit → `cup_is_standard`, `sympl_basis_change`, `prepared_cpm` asserted standard; λ-bound refuses otherwise (Q1200–1216, 1339–1344, 2106–2109); precomputed data with non-standard cup basis rejected (Q1205–1207) | T | 3 |
| 3.19 | Integrality of the symplectic basis | see 1.8 | X | 3 |

---

## 4. Heights and the height pairing (`heights.m`, `divisor_heights.m` → height_calculations/*, joint_targets.m, `Code/LocalHeights_nsplus.m`)

### 4.1 Local height at p

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 4.1.1 | `frob_equiv_iso` precision | returns `min(N, minprec)`; F coerced `Qp!F` (full relative precision) (heights.m 9–39) → `abs_coerce(F, data`N)`, caps `n_a = min(n₀+v₁, n_F+2v₁+ord f)`, `n_b`, `n_g`, error if inverses not certified (H 10–24, 64–99); cached variant `V8FrobeniusEquivariantIso` (shared_coordinates.m 16–46) | T (+C) | 4 |
| 4.1.2 | Basis expansions p-integral at good points | only `Coefficient(ω, −1) = 0` asserted (117–125) → `NOT_CERTIFIED` if any coefficient has negative valuation (H 219–223, 369–373, 600–606) | T | 3 |
| 4.1.3 | Double-integral precision `Ndouble` | `tiny_integral_prec(... N := N+min(v_η, −⌊log_p N⌋))` (162–166) → plus `log_factor := 2, tail_val := v_η`, `flog` (H 258–262, 702–707); see 6.3 | T | 4 |
| 4.1.4 | Bilinear contraction | (2g)² products (152–157) → 2g products, "batched" (H 102–133) | C | 1 |
| 4.1.5 | Z-independent transport series ("ambient") and checkpoints | recomputed per Z → `transport_series_ambient`, `parallel_transport_from_ambient` (same `Ndouble`), `efr_transport_denominator` modular inverse with acceptance criterion, `V10InfinityCount` (H 417–759; fs/transport_denominator.m) | C | 2 |
| 4.1.6 | Hecke-algebra sharing of ωᵀZΩ | none → `AlternativeHeightAlgebra` requires squarefree `MinimalPolynomial(S)` of degree g and certifies `BᵀZB = [[0,H],[−Hᵀ,0]]` exactly; universal series, per-Z projection with coefficient re-cap `N + v(ω_i) + v(Z_ij) + v(Ω_j)`; disables itself otherwise (hecke_heights.m 24–239) | C (cap: T) | 3 |
| 4.1.7 | `height()` | formula unchanged; cached `V8Height` (shared_coordinates.m 48–64) | C | 1 |
| 4.1.8 | Endpoint geometry | unchanged (base → Teichmüller → disk; expansion at `Qppoints[i]`) | — | — |

### 4.2 Global height pairing

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 4.2.1 | Space and basis | cyclic `E1(P)·Tq^i`, coordinates in `Q_p[x]/charpoly` via `E1_tensor_E2` (heights.m 340–349; qc 433–467) → symmetric Tq-equivariant forms, Smith kernel, dimension inferred, integral basis, certified precision (HP 25–87); tensors `(a·B_k·b)_k` capped at `space.precision + v(a) + v(b)` (HP 89–119) | T | 5 |
| 4.2.2 | Hypothesis | cyclic module, `rho = g` by default (qc 106–111) → symmetric equivariance for the supplied operators; `height_pairing_operators` may add Hecke matrices (same holomorphic basis, certified to Ncorr) (Q780–782, 1893–1894); the example scripts compute the exact dimension (`QCIExactPairingDimension`, xnsplus_local.m 46–57) | T | 5 |
| 4.2.3 | Solve | g×g inverse at `min(matprec, NE1E2Ps, Nhts)` (qc 545–556) → rows `<l, P, e1, e2, h, cap, tensor>`; pivot rows/columns by rank mod p then visible p-adic rank; exact square solve; caps `min(cap+v_inv, cap−s+2v_inv+v(h))`; not least squares (HP 135–200) | T (+C) | 5 |
| 4.2.4 | Training points | first g points with independent tensors (qc 477–513) → masked subset enumeration ≤ `height_pairing_max_points` by rank, size, condition score (HP 215–253); whitelist, `training_only`, hold-outs, `min_heldout`; `QC_check_height_point_contract` (local_height_contract.m 3–16); the example scripts re-certify the frozen choice with the right-hand sides masked (`QCICertifyFrozenPoints`, xnsplus_checks.m 2–37) | T (+C) | 4 |
| 4.2.5 | Held-out agreement and whole-point disk check | none → every row must be `AGREES_AT_WORKING_PRECISION` with ≥ `min_precision` digits (HP 260–313); `F_k` at held-out points with certified tail bound (Q3101–3121) | T | 4 |
| 4.2.6 | `Nhtcoeffs` | `minprec(height_coeffs)` from an uncapped product (qc 557) → coefficients carry the inversion cap; loop continues until ≥ `requested_fit_precision` (Q2861–2865, 2920); cyclic path capped by `capht` (Q2912–2916) | T | 3 |
| 4.2.7 | valF / c₃ | see 1.30 | T | 4 |
| 4.2.8 | Auxiliary height correspondences | see 1.15 | T (+C) | 3 |
| 4.2.9 | `use_log_basis` / external coefficients | allowed freely (qc 318–578) → `use_log_basis` requires coefficients; external non-log coefficients require cyclic mode; operators/hold-outs/away function require the equivariant method (Q954–966); `Q_h` for log basis = −coeff on the diagonal, −coeff/2 off it (Q3037–3045) | T / I | 2 |
| 4.2.10 | Cyclic-basis search (legacy) | single-point logs (qc 437–463) → pairwise and Vandermonde families, `changebasis` capped at `n_B + 2v_B` (Q343–434, 2622–2628); cannot reach root finding | T / C (moot) | 2 |
| 4.2.11 | Exports | none → `_height_checks.tsv`, `_height_coefficients.m`, `_height_points_corr<l>.tsv`, `_away_height_observations.tsv`, `_pairing_linear_data.m`, receipts | I | 1 |

### 4.3 Local heights away from p

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 4.3.1 | Entry into the equations | none → fit RHS, root targets, joint labels, control recovery (see 1.26, 1.27) | T | 5 |
| 4.3.2 | Contract | — → callback must return a `FldPadElt` at p, vanish at the base point; targets required (local_height_contract.m 18–30) | T | 3 |
| 4.3.3 | `LocalHeights_nsplus.m` (new) | Brandt module of the maximal order and of the index-N order, `graphHecke = (ℓ/N)·T_ℓ`, edge lengths `2w_i/(N²−1)` (N ≡ 3 mod 4) or two edges of `4w_i/(N²−1)` (N ≡ 1 mod 4); genus characters, Atkin–Lehner; `ModularData` identifies `H⁰(X_ns⁺(N), Ω¹)` with the `w_{N²} = +1`, N-new part and lists "ordinary components" (non-minimal twists of level-N forms by characters of order ≠ 2); `LocalHeightPowerVectors`: toric coefficients, ordinary traces, supersingular block traces with consistency asserts; `LocalHeightPotential`: weighted graph Laplacian `L F = m + ½Σ c_e·len(e)`, requires total mass zero (trace-zero correspondence) and connectedness, gauge at a base vertex; monic trace-zero `Z_r = T_ℓ^r − Tr/(2g)`; output per supersingular component, to be shifted by the base component and multiplied by `log_p(N)` | T (new mathematics) | 5 |
| 4.3.4 | Assumptions stated in code | Betts–Dogra formula; a rational point's local height at N is the potential at the component it reduces to; the component retraction is external input (`CM_points.txt` via the per-level `CM_adapter.m` in `Models for X_ns+(N)`); ordinary-component identification via non-quadratic twists; edge lengths as above | T | 5 |
| 4.3.5 | Sign convention | `QCModNsPlusAwayAtVertex(... convention_scale := −1)`, the sign in h_N(x) = −f(red(x))·log_p(N) (nsplus_bad_heights.m 63–70); the example scripts `qc_Xns19.m`, `qc_Xns23.m` set `sign := −1` before any height is computed, as recorded in `Code/local_height_assumptions.txt`; `N=13/CM_adapter.m` defaults to +1 because the N = 13 coefficient vanishes; only ±1 allowed; the engine does not fix one sign | T | 4 |
| 4.3.6 | Precision of the away term | `Log(K!level)` in `pAdicField(p, digits+10)`; propagated into the row cap | T | 2 |
| 4.3.7 | `MetricHeightPotential` | duplicate of the potential with an independent slope check (metric_local_heights.m) | C | 1 |

### 4.4 Divisor heights (Coleman–Gross; `divisor_heights.m` is not part of this repository)

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 4.4.1 | Residue-sum precision over extensions | degree d: `NI1ext := min(d·prec x, d·prec y, …)`, `Nmin := min(Nmin, ⌊NI1ext/d⌋)` (539–575) → ramification index e, tail over powers of p, absolute precisions (divisor_heights.m 485–500, 556–592) | T / X | 3 |
| 4.4.2 | Final precision cap | `ChangePrecision(~ht, …)` (relative) (821) → `ht + O(p^Nht)` (absolute) (836–838) | X | 3 |
| 4.4.3 | Everything else | identical, including the `+away` vs `−away` discrepancy between `height_coefficients` (384) and `new_height_coefficients` (429) | — | — |

---

## 5. Root finding and point recovery (`applications.m` → proof_assembly/applications.m, dc/misc.m)

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 5.1 | Root certificate | `count_roots_in_unit_ball` (integral Newton slopes only) + `roots_Zpt` + simplicity assert + `root_prec = ⌊(N−k)/#roots⌋` for all roots (1045–1083; misc.m 432–474) → `QC_isolate_roots`: Strassmann count over C_p (last unit coefficient), recursion into residue classes, Newton for a simple root mod p, per-root precision depth + M (A 1279–1385) | T | 5 |
| 5.2 | Multiple roots / zero series | errors (`assert`, "f·p^{−v} reduces to zero") (571–573, 1069) → `root_prec = 0` sentinel, disk masked for that correspondence (A 1358–1377; Q3185–3227) | T + X | 4 |
| 5.3 | Working precision of the series | ring precision N (1052–1062) → `min(N, AbsolutePrecision of coefficients) − min_val` (A 1367–1369; also `my_roots_Zpt` 869–870) | X | 3 |
| 5.4 | `separate` | ring precision, uncapped (1033–1042) → element absolute precision, separation capped by it (A 1264–1275) | X | 3 |
| 5.5 | `roots[j][2] ≤ 0` multiple-root flag | detected derivative vanishing (my_roots_Zpt 615) → now the certified precision (≥ 1), flag only via congruent duplicates (Q3257–3261) | X (semantics) | 2 |
| 5.6 | Lemma 4.7 hypothesis, valF, `Nend ≤ Nsplit`, floor 2N | see 1.31, 1.30, 1.20, 1.7 | T | — |
| 5.7 | `FindQpointQp` | compares x and `b[2]` only (misc.m 289–307) → all integral-basis coordinates (dc/misc.m 357–375) | X | 3 |
| 5.8 | Fake point criterion, success | unchanged: congruence with a known point, else `lindepQp` reconstruction and `Q(P) = 0`; multiple root at a rational point is an error; all known points must be recovered; `bool = (#fake = 0)` | — | — |
| 5.9 | Intersection of correspondences | anchored on the first (785–809) → on the first informative one (Q3414–3454) | T | 3 |
| 5.10 | Control points | none → `QC_check_recovered_controls`: exactly one simple congruent solution with a unique target index per correspondence (joint_targets.m 45–76) | T / I | 2 |
| 5.11 | Base point `[0,0]` | see 1.6 | X | 2 |
| 5.12 | Teichmüller points | unchanged (timing wrappers only) | I | 1 |
| 5.13 | Zero certificates and TSV outputs | none → `QCMod_zeroes_v2`, `_common_roots.tsv` (Q3290–3345, 3484–3509) | I | 2 |
| 5.14 | `algdepQp` | → wrapper using the element's actual absolute precision, rescaling negative valuations (dc/misc.m 41–54); `lindepQp` unchanged | X | 1 |
| 5.15 | `Fp_points` | 4-tuples → 5-tuples with the y residue (A 169–192) | C | 1 |
| 5.16 | `Qp_points` | infinite disks lifted (151–258) → skipped with a warning (A 279–287); skip lists for audited omissions; normalized-fibre and bounded-Newton lifts with residue verification, minpoly fallback gated by `allow_expensive_minpoly_lift` (A 295–667; dc/normalized_fibre.m) | C (skips: T) | 3 |
| 5.17 | `Q_points` | `PointSearch` + `Decomposition` (412–517) → seeded by `known_points`, exact squarefree-fibre roots when applicable, infinite places via `MaximalOrderInfinite` (A 698–845) | C | 2 |
| 5.18 | Removed | `quad_Qp_points_in_polydisk`, `load "hensel.m"` | C | 1 |
| 5.19 | `qc_init_g2.m` (not part of this repository) | `IsIsomorphic` over Q_p fails in Magma 2.29 → `try/catch`, explicit map with `Check := false` and an exact pull-back check to valuation ≥ N−3 (`ENV_COMPAT`) (137–167) | X | 2 |
| 5.20 | X_ns⁺(N) helper modules (new) | `xnsplus_geometry.m` (admissibility of W, W⁻¹, r mod p; disk coverage TSV), `xnsplus_checks.m` (frozen training-point certificate, logarithm-rank certificate), `xnsplus_local.m` (fresh local-height family, constraint and horizontal-height TSVs), `native_profile.m`, `precision_accounting/phase_timing.m`; in the full fork the first three are named `interactive_*.m` and were loaded by the interface's generated drivers, here by `qc_Xns19.m` and `qc_Xns23.m` | I | 1–2 |

---

## 6. Frobenius structure, lift, reductions, Coleman integrals (`frobenius.m`, `froblift.m`, `reductions.m`, `singleintegrals.m` → fs/*, dc/coleman_integrals.m)

### 6.1 Precision theory

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 6.1.1 | `Nmax` | formula unchanged; `flog` instead of real log (singleintegrals.m 1–16 → fs/correspondence_reuse.m 319–336; also `red_lists` N₀/N∞, `delta`) | X | 2 |
| 6.1.2 | Lemma 4.2 κ | `min(κ₁, κ₂, 0)`; `kappa_inf` unassigned when `finflist` is all zero (frobenius.m 219–227) → `min(κ₁, κ₂, −1)`, empty lists handled (fs/frobenius.m 300–307, 764–766) | T + X | 4 |
| 6.1.3 | Lemma 4.3 g₁ | `rhs = p·Nmax − p·κ + log_p(e₀)`, `f₁ = ⌊log_p((j−1)e₀)⌋ + ⌊log_p((−ord_∞ W⁻¹ + 1)e_∞)⌋` (228–233) → `j_max(m)` with `rhs = p·m − p·κ + p·log_p(e₀)`, `g₁ = max_{m ≥ Nmax}[flog(j_max(m)e₀) − (m − Nmax)]`, loop stopped at the first negative term (fs/frobenius.m 772–792); `f₂` unchanged | T | 5 |
| 6.1.4 | Output precision of G on the rational path | `N − max(f₁, f₂)` (240) → also `≤ input_cap − max(f₁,f₂)` and `≤ data`N − coordinate_guard`, error if ≤ 0 (fs/frobenius.m 798–809; rational_connection.m 57–102, 162–176) | T | 4 |
| 6.1.5 | `tiny_integral_prec` | `m₂` minimised over an (empty for e = 1) range with factor e (singleintegrals.m 1256–1293) → `c = e·log_factor`, sweep over powers of p until `(q/p)(p−1) ≥ c`, `m₂ += min(0, tail_val)`; `flog` (dc/coleman_integrals.m 1182–1250) | T | 5 |
| 6.1.6 | Lemma 4.4 cap | none → for e = 1, v(t) = 1: `paper = min(ν₁′, ν₂+D, ν₁″, ν₂′)` (double) or `min(ν₁+D, ν₂+D)` (single); `m := min(m, paper)` (1230–1246) | T | 4 |
| 6.1.7 | Endpoint precision | none (1555–1557, 2022–2030) → `NIP1P2 ≤ QC_point_precision(P₁), (P₂)` in `tiny_integrals_on_basis` (degree-1 fields) and `coleman_integrals_on_basis` (1516–1518, 1989–1992; cg/auxpolys.m 119–129) | T | 4 |
| 6.1.8 | t-adic floor | `max(prec, 100)` (1421–1438) → `max(prec, 2N)` (1378–1398) | T | 3 |
| 6.1.9 | `Ndouble` | see 4.1.3 | T | 4 |
| 6.1.10 | `frob_equiv_iso` | see 4.1.1 | T | 4 |

### 6.2 Integrality hypotheses

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 6.2.1 | φ*ω p-integral | comment "no precision loss since the basis is p-integral" (frobenius.m 153) → `NOT_CERTIFIED` error (fs/frobenius.m 281–284) | T | 4 |
| 6.2.2 | Basis expansions at good points | see 4.1.2 | T | 4 |
| 6.2.3 | Non-integral η | coercion failure (137–151) → `eta_shift`, rational path charges it in `etacap` (fs/frobenius.m 645–668; rational_connection.m 87–97) | T | 3 |
| 6.2.4 | Rational coefficient ring | `getrings(p, Nmax)` always, comments assuming integrality (22, 25, 84) → O = Q when primitives or F have p-denominators; asserted integrality of F, Z, W0, W0⁻¹, Q, r; bounded contraction with shifts (rational_connection.m 32–160; bounded_contraction_cache.m) | T | 5 |
| 6.2.5 | Guards on fast kernels | — → finite-arithmetic operators only for p-integral r, M, rows; else reference path (fs/finite_arithmetic.m 106–148; fs/reductions.m 911–918, 1023–1030) | C | 2 |

### 6.3 Frobenius lift and reductions (computational)

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 6.3.1 | `froblift` Newton iteration | same schedule and formulas; sparse exact `x → x^p` then one radix reduction, Kronecker-packed products above size thresholds (fs/froblift.m 99–327; fs/packed_product.m) | C | 3 |
| 6.3.2 | Basis change `F(W0)·M·W0⁻¹` | per entry (froblift.m 253–259) → common denominator, batched substitution operator, cached W0⁻¹ (fs/froblift.m 398–448; packed_batch.m) | C | 3 |
| 6.3.3 | `froblift` validation | comments → optional asserts `α·φ(r) = 1`, `α₁·φ(Δ) = 1`, `Q(x^p, β) = 0` (338–348) | I | 1 |
| 6.3.4 | `frobenius()` action | per form (273–305) → cached powers, accumulate then reduce (fs/froblift.m 470–538) | C | 2 |
| 6.3.5 | "normalized" lift backend (opt-in) | — → `AlternativeIntrinsicLift` via the normalized algebra with multiplication-table certificates (fs/intrinsic_lift.m) | C | 3 |
| 6.3.6 | `red_lists` | exact inverses over Q_i (reductions.m 250–352) → structured shifted inverses `−B/l + (1/l + 1/(λ−l))·C` pre-rounded at `Nw + guard`, bounded modular products (fs/reductions.m 255–406; finite_arithmetic.m 83–99) | C | 3 |
| 6.3.7 | Finite cohomological reduction | `coho_red_fin` exact over Q (390–488) → `coho_red_fin_prepared` with integer/modular quotient operators, reduced `v` before the carry (justified by linearity and integrality of the carry operators), `certify` option off by default (fs/reductions.m 894–1105) | C | 4 |
| 6.3.8 | Infinite reduction, basis changes, `reduce_with_fs` | line-for-line with precomputed data and selected `quo_map` columns (fs/reductions.m 853–866, 1108–1223); legacy paths kept | C | 2 |
| 6.3.9 | `frobmatrix` → `frobmatrix_with_images` | keeps raw Frobenius images of all basis forms incl. boundary forms for η (fs/form_jobs.m) | C | 2 |
| 6.3.10 | Prepared radix division, packed products | new helpers with degree asserts (bounded_family.m; `prepared_radix.m` of the full fork is not loaded by `qc_modular.m` and is not included here) | C | 2 |

### 6.4 Coleman integrals, points, local coordinates

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 6.4.1 | Core routines | identical (see §0) | — | — |
| 6.4.2 | `minpoly` fast path | nullspace search (291–374) → Möbius transport of `MinimalPolynomial` with asserts, reference fallback; `update_minpolys(target)` (dc/coleman_integrals.m 257–380) | C | 2 |
| 6.4.3 | `Qp_points` on bad disks | minpolys + factorisation → normalized-fibre jets and fibre characters, re-verified to N digits, fallback (A 201–322; dc/normalized_fibre.m) | C | 3 |
| 6.4.4 | Infinite disks skipped | see 5.16 | C | 2 |
| 6.4.5 | `xy_coordinates` | cached certified W0⁻¹ (dc/coleman_integrals.m 6–41) | C | 1 |
| 6.4.6 | Transport ambient, modular denominator inversion | see 4.1.5 | C | 3 |

### 6.5 Frobenius structure G

| # | Change | Old → New | Class | Sig |
|---|---|---|---|---|
| 6.5.1 | Ambient + per-Z assembly | one routine (frobenius.m 11–241) → `frob_struc_ambient` + `frob_struc_from_ambient`; G layout unchanged (fs/frobenius.m 127–326, 570–822) | C | 3 |
| 6.5.2 | Fused contraction | `χ = φω·Zf + φη − g₀ω` (189) → `u = φω + F·ω`, `χ = uᵀZf + φη` when F is integral and inputs exact; algebraically identical (fs/rational_connection.m 187–199; frobenius.m 704–707) | C | 3 |
| 6.5.3 | Factored G record | G in R (qc 379) → `V8FactoredFrobeniusRF`, `V8EvaluateG` with cached Horner (fs/frobenius.m 295–309, 736–739) | C | 2 |
| 6.5.4 | φ*η from cached boundary images; Hecke-family sharing | — → `frob_basis_images`, `V10FrobeniusUniversal`, per-Z projection with optional reference assert (fs/frobenius.m 645–652; bounded_family.m 182–248) | C | 2 |
| 6.5.5 | Checkpoints | — → ambient and structure checkpoints; modular encodings are diagnostic only (fs/frobenius.m 329–525) | C | 2 |
| 6.5.6 | W0 with rational constants | `Ox!W0[i,j]` (41) → `ExactQuotient(Ox!W0n, Ox!W0d)` (161) | X | 1 |

---

## 7. Inputs and caveats

- The sign of the away-height term is an input, not computed by the engine
  (4.3.5): the example scripts fix −1, the sign in h_N(x) = −f(red(x))·log_p(N),
  as recorded in `Code/local_height_assumptions.txt`.
- The component (retraction) of each rational point on the special fibre at N is
  supplied externally (4.3.4).
- `AlternativeLocalHeightFamily` is defined but has no caller in this repository;
  `QC_saturated_equivariant_bilinear_basis` has a single call site in
  `qc_modular.m`.
- `symplectic_complement` is asserted to be symplectic; that it returns the same
  representative as the old `symplectic_basis` is stated in a comment but not
  asserted.
- Restored Hodge checkpoints keep the pole-order `Nhodge` rather than the λ-bound
  (3.14, 1.21).
- With `qp_skip_*` the returned boolean does not record that disks were omitted
  (1.5).

---

## 8. This repository versus the full fork

- The browser interface (a Python HTTP server, two HTML pages, per-run Magma
  driver generation, bounded Magma runner, model and point registers) was
  added on 24 November 2026 under `Code/qcmod_interactive/` with the launcher
  `start.py` and the runner `Code/run_bounded.py`, adapted to this layout; its
  generated drivers load `xnsplus_*.m`, and each run copies
  `Code/LocalHeights_nsplus.m` next to its engine copy. The example scripts `qc_Xns19.m` and `qc_Xns23.m` are the generated
  drivers of two certified runs (X_ns⁺(19) at p = 7, X_ns⁺(23) at p = 37) with
  relative paths; their results were reproduced in this layout on 26–27 October
  2026 (`roots.txt`, common-root and control-recovery tables byte-identical).
- `interactive_geometry.m`, `interactive_checks.m`, `interactive_local.m` are
  renamed `xnsplus_geometry.m`, `xnsplus_checks.m`, `xnsplus_local.m`; their
  contents are unchanged.
- `height_calculations/nsplus_bad_heights.m` loads `../../LocalHeights_nsplus.m`
  (that is, `Code/LocalHeights_nsplus.m`, SHA-256 `9bd9a1fc…`) instead of a
  per-run copy `../inputs/LocalHeights_nsplus.m`; the file is otherwise
  unchanged, so its line numbers are larger by 2.
- The per-level CM adapters (`N=13`, `N=17`, `N=19`, `N=23` and the N = 29/31
  adapter) moved from the interface folder to `Models for X_ns+(N)`; the
  adopted-premises file moved to `Code/local_height_assumptions.txt` with its
  interface wording removed; the N = 19 unipatch moved to
  `N=19/quintic_unipatch_p7.m` (same content). `start.py` verifies the hashes in
  `MANIFEST.json`; `SHA256SUMS` lists every file.
- When this document was written, every other engine file was byte-identical to
  the engine as audited on 23 October 2026, except that on 24 November 2026 the
  internal checkpoint tags were renamed to the `qcmod-` prefix; no arithmetic
  changed. Files changed after that are not listed here.
