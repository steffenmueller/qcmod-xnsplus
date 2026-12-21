# QCMod: the ten most significant changes from the published QCMod to this repository

Prepared 24 October 2026, revised 27 October 2026 for the `qcmod-xnsplus`
repository. The companion document `QCMod_changes_detailed.md` lists every
change found, by module, with line references and evidence.

## Baseline and scope

- **Old** = the committed QCMod, github.com/steffenmueller/QCMod at commit
  `cd7d336` (29 May 2026, the current head of that repository). In that commit
  `hecke_correspondence_new.m` (trace-zero polynomials in the recognised Hecke
  matrix) is already the default. Old line numbers were read in a copy
  with a few local edits; see the note in the detailed
  catalogue for the offsets.
- **New** = the `qcmod-xnsplus` repository (26 October 2026): the
  engine performance rewrite plus the precision audit of 21–23
  October 2026, restricted to the modules that
  `qc_modular.m` loads, the three X_ns^+(N) helper modules `xnsplus_*.m`,
  `Code/LocalHeights_nsplus.m`, the plane models with their CM data, and the
  example scripts `qc_Xns17.m`, `qc_Xns19.m`, `qc_Xns23.m`. The modules and example
  scripts for curves other than X_ns^+(N) (`mws_qc.m`, `howe_zhu.m`,
  `models_X0Nplus_g2g3.m`, `divisor_heights.m`, `qc_init_g2.m`,
  `prepared_radix.m`, the `qc_X0*`, `qc_X11`, `qc_X15`, `qc_XS4_13` scripts and
  the genus 4–6 package), are not part of this repository.
- "The full fork" is the authors' development tree of the engine, which is not
  public. "The corrected Section 4" is the authors' corrected version of
  Section 4 (the precision analysis) of "Quadratic Chabauty for modular curves:
  algorithms and examples"; it is not distributed with this repository.
- Size: about 10 000 lines of core Magma in the old tree, about 21 000 in the
  engine of this repository (the old top-level files survive as two-line loaders
  of subfolder modules).

**Classification used below.** *Theoretical* = the mathematics that the output
certifies changes: a different object, space or basis; a new or dropped
hypothesis; a new certificate; a different precision bound or a different proof
of correctness. *Computational* = the same mathematical quantity obtained by a
different algorithm, representation, caching or reuse. *Correctness* = a bug fix
that changes outputs. Several items are both; the reason is given each time. For
example, a non-cyclic basis of the space of height pairings is theoretical
under this rule because the space in which the pairing is expressed, and the
hypothesis under which it is determined, change.

---

## 1. The global height pairing: non-cyclic equivariant basis and rank-driven fit

**Theoretical (also computational).** Old: the pairing was written in g
coordinates obtained from the cyclic basis `E1(P)·Tq^i`, i = 0..g−1, at one
rational point P (`qc_modular.m` 433–467), and the g coefficients were obtained by
inverting the g×g matrix of `E1⊗E2` at the first g rational points whose tensors
were independent (545–556). This assumes that the Lie algebra is a cyclic
`Q_p[Tq]`-module and, by default, that the Picard number equals the genus
(`rho := g`, 106–111).

New: the space of symmetric bilinear forms B with `T·B = B·Tᵗ` for Tq (and any
supplied extra Hecke operators) is computed as the Smith-form kernel over
`Z/p^n` (`height_calculations/height_pairing.m` 25–87); its dimension is
*computed, not assumed to be g*, an integral basis is returned with a certified
precision, and the coefficients are fitted on a subset of rational points of size
at most `height_pairing_max_points` (default 2) chosen with the right-hand sides
masked, so that the choice depends only on the tensors. Every observation not used
in the fit, including held-out points, must agree at working precision or the run
errors (`QC_height_pairing_finish`, 278–313). The old "Tq generates the Hecke
algebra" rejection was removed as no longer needed (`proof_assembly/qc_modular.m`
1664). The old cyclic mode still exists but is refused before root finding
(`NOT_CERTIFIED: cyclic height basis mode is not covered by the corrected c3
bound`, 3057–3061), so the certified path is the non-cyclic one.

Why it matters: the certified object (coefficients on a lattice basis of an
equivariant space of inferred dimension) and the hypothesis under which it is
determined are different; the held-out agreement is a new certificate. The
numerical linear algebra (pivot selection, inversion caps) is the computational
side.

## 2. Local heights away from p enter the quadratic Chabauty equations

**Theoretical (new mathematics).** Old: contributions away from p were commented
out (`away_contributions`, `qc_modular.m` 17, 651–655); the root search solved
`F = 0` only. New: an `away_height_function(l, P)` is added to the local height at
p before it becomes a fitting observation (`qc_modular.m` 2726–2732), a
`target_values_list` gives the allowed values and the roots of `F_k = target` are
found for each target (3133–3183), and `joint_target_vectors` label each common
root by the tuples of targets it is compatible with (3456–3472,
`joint_targets.m`). A contract requires the callback to vanish at the base point
and targets to be supplied (`local_height_contract.m` 18–30).

The values come from `Code/LocalHeights_nsplus.m`: for X_ns⁺(N) and a trace-zero
polynomial in T_ℓ it computes the Betts–Dogra local height at N as a potential on
the dual graph of the special fibre (Brandt-module Hecke action, toric and
ordinary components, weighted Laplacian with gauge at a base vertex), returned per
supersingular component and multiplied by log_p(N). The component of each rational
point is *not* computed by the code; it is supplied from the CM tables
`CM_points.txt` through the per-level `CM_adapter.m` in `Models for X_ns+(N)`,
which match the intrinsic key of each point (bad prime, supersingular j,
automorphism weight) against the freshly computed graph. The sign convention is
fixed before any height is computed: the example scripts use −1 for every level,
as recorded in `Code/local_height_assumptions.txt` (the engine default
`convention_scale := −1` is the sign in h_N(x) = −f(red(x))·log_p(N), the
Betts–Dogra formula as stated in the accompanying paper; for
N = 13 the coefficient vanishes and the sign is immaterial). These are new
assumptions as well as new computations.

## 3. Certified root isolation replaces the heuristic Z_p root finder

**Theoretical.** Old `roots_with_prec` (`applications.m` 1045–1083) bounded the
number of roots by the Newton polygon restricted to *integral* slopes, computed
roots with `roots_Zpt` (which iterates `my_roots_Zpt` "to catch a bug that causes
it to miss roots"), asserted simplicity, and assigned every root the precision
`⌊(N − k)/#roots⌋`. New `QC_isolate_roots` (`proof_assembly/applications.m`
1279–1336): the number of zeros of the truncation in the closed unit ball over C_p
with multiplicity is the index of the last unit coefficient (Strassmann); residue
classes are recursed into; a simple root mod p is one certified Z_p root by Hensel;
each root carries its own precision depth + M. Unresolvable clusters and series
that vanish modulo p^N no longer abort: they mark the disk as uninformative for
that correspondence, the intersection is anchored on an informative
correspondence, and a disk on which no correspondence is informative is a hard
error (`qc_modular.m` 3185–3227, 3415–3478). This implements Lemma 4.7 / Remark
4.8 of the corrected Section 4 and closes the completeness gap of the old count
(zeros in extensions of Q_p were ignored).

## 4. The coefficient lower bound of the QC function and the tail hypothesis

**Theoretical (also correctness).** Old: `valF(i) = −2⌊log_p i⌋ + c₁ + min(c₂,
c₁ + c₃ + 2·v(changebasis))` with `c₃ = v(height_coeffs)` (`qc_modular.m`
606–614, citing Prop. 2.19 of arXiv:2501.07833), and the hypothesis of Lemma 4.7
was tested at the truncation order only (658). New: the actual global bilinear
form `Q_h = Σ coeff_j B_j` is assembled, `valF_const = min(c₁ + c₂, c₁ + v(Q_h),
v(Q_h·β_Fil))`, the pairing basis must be p-integral, and `valF(i) =
−2·flog_p(i) + valF_const` with an exact integer floor-log (3024–3069). The Lemma
4.7 hypothesis `min_{i ≥ m}(valF(i) + i) ≥ n` is checked at m and at the next
powers of p, where `i − 2⌊log_p i⌋` drops (3173–3181). The final precision `Nend`
is additionally capped by the splitting precision (item 6).

## 5. Certification of the Hecke correspondences (CHECK_Z and the Hecke budget)

**Theoretical.** Old: Z = poly(A)·C⁻¹ with A the LLL-recognised Hecke matrix,
polys `2g·x^i − Tr(A^i)`; a nonzero trace was silently repaired by a sparse
perturbation; the precision budget was `v(det F⁻ᵀ) + 1 + v(D)`; the only checks
were a p-adic dimension count and a "Tq generates" test by diagonality
(`hecke_correspondence_new.m`, `qc_modular.m` 228–257). New
(`frobenius_structures/hecke_correspondence.m`, `check_Z.m`, `qc_modular.m`
1549–1649): polys `x^i − Tr(A^i)/(2g)`; the budget is an entrywise Neumann bound
for F⁻ᵀ plus the recognition residual and the telescoped evaluation error; a trace
residual below the certified precision is an error and the repair stays in Q[A];
every Z is rescaled by a power of p to be p-integral (targets and away heights
scaled with it); `CheckNiceZ` verifies exactly over Q conditions (b) Fil¹-block,
(c) cup-zero, (d) antisymmetry and `Z·C ∈ Q[Tq]`, and (a) `FᵀZF = pZ` modulo
p^{Ncorr}; F must be p-integral; an externally certified minimal polynomial can be
asserted. Opt-in: correspondences from an exactly known holomorphic Hecke algebra
(`hecke_algebra.m`) instead of LLL recognition. The conditions of BDM+19 §4.4 are
thus enforced hypotheses of the output rather than assumptions.

## 6. The splitting of H¹: isotropic equivariant splitting with certified precision

**Theoretical.** Old: `equivariant_splitting(Tq)` solved an unconstrained g×g
Sylvester system over Q, or the unit-root splitting was formed from an echelon
form at precision N − 2; one assertion checked equivariance to N − 3; no precision
was attached (`qc_modular.m` 270–298). New (`disk_computations/finite_splitting.m`,
`qc_modular.m` 1707–1817): the unknown block is restricted to symmetric matrices
(isotropy); the rational system is solved exactly first and, when the exact
solution verifies, `Nsplit = ∞` (this is the case in every example run); otherwise
a Smith-form solve over `Z/p^n` with the p-adic rank compared to the exact rank
gives a certified `Nsplit`. The unit-root splitting gets a Frobenius-invariance
certificate (saturated Z-basis of the unit-root space, `Φ = Fᵀ` block structure,
residual). A supplied splitting is verified exactly. `Nsplit` is propagated:
`Nend ≤ Nsplit + 4·m + v_fit` (3077–3096), a bound the old code did not have and the
paper did not state.

## 7. Hodge filtration: λ-bound for the precision, hybrid method, exact connection at infinity

**Theoretical for the precision bound; computational for the method.** Old:
`Nhodge = Ncorr + min(0, pole order of the Ω expansions)`; the generic routine
required a single place at infinity and a global splitting field, with the
splitting-field routine as fallback (`hodge.m`). New: `Nhodge = Ncorr + min(0,
λ)` where λ is the minimum p-adic valuation of the Hodge data (η, β_Fil, γ_Fil)
over an admissible Z-basis of the lattice of correspondences; this uses linearity
of the Hodge data in Z and requires the standard symplectic cup product with the
holomorphic forms first, else `NOT_CERTIFIED` (`qc_modular.m` 2095–2133). The
default method "hybrid" works place by place in optimised residue fields with
linear algebra over Q, removing the old restrictions; when a static cohomology
cache exists the local expansions and the cup product come from the exact
unramified connection at infinity `U′ = AU` solved over Q
(`hodge_structures/infinity_connection.m`), with new explicit hypotheses
(regular-singular, unramified fibre) and a proved degree bound for γ_Fil. Optional
exact validation of the residue and principal-part conditions replaced the old
split-versus-trace equality assertion.

## 8. Frobenius-structure and Coleman-integral precision bounds

**Theoretical.** The bounds that feed the output precision were changed in
`frobenius_structures/frobenius.m` and `disk_computations/coleman_integrals.m`:

- Lemma 4.2: `κ = min(κ₁, κ₂, −1)` instead of `min(κ₁, κ₂, 0)` (old 227 → new 766),
  and the empty-list crash for κ_inf is fixed.
- Lemma 4.3: `g₁ = max_{m ≥ Nmax} [⌊log_p(j_max(m)e₀)⌋ − (m − Nmax)]` with the
  threshold constant `p·log_p(e₀)` (old: the m = Nmax term only, constant
  `log_p(e₀)`; old 228–233 → new 772–792).
- `tiny_integral_prec` (old `singleintegrals.m` 1256–1293 → new 1182–1250): a
  `log_factor` of 2 for double integrals, a `tail_val` term, a sweep over powers of
  p for the omitted tail, and a cap by the Lemma 4.4 value; `Ndouble` uses it.
- Endpoint precision: single Coleman and tiny integrals are capped by the p-adic
  precision of the endpoints (`QC_point_precision`).
- `frob_equiv_iso`: F coerced at `data`N` digits instead of full relative
  precision, and inversion-bound caps `n_a, n_b, n_g` on s^φ.
- Rational-connection representation when primitives, F or η have p-denominators
  (old code could not represent this), with an input cap from product-error
  accounting and an evaluation cap (`rational_connection.m`).
- Series-precision floor 100 → 2N, justified by the tail checks being active.
- All `Floor(Log(p, ·))` replaced by an exact integer floor-log (off by one at
  powers of p).

## 9. Hypotheses made explicit as certificates

**Theoretical (assumptions, not computations).** The new code errors with
`NOT_CERTIFIED` where the old code assumed: F p-integral (`qc_modular.m`
1627–1629); φ*ω_i p-integral (`frobenius.m` 281–284); the t-expansions of the basis
forms at good points p-integral (`heights.m` 219–223 and twice more); the pairing
basis p-integral (3032–3036); the symplectic basis p-integral in *all* components
(old checked only the first component, `qc_modular.m` 140 → 1232–1236); standard
cup product and holomorphic-first basis for the λ-bound; `Ncorr > 0`; recovered
control points and held-out disks (whole-point disk check with a certified tail
bound, 3101–3121); `min_root_prec ≥ requested_fit_precision`. Together with items 5
and 6 this changes what "success = true" asserts: the same return tuple, but every
hypothesis of Section 4 has been checked on the way. One caveat: with the new
`qp_skip_*` options the affine certificate covers only the retained disks and the
returned boolean does not record that.

## 10. The performance rewrite of Tuitman's machinery

**Computational, with a few theoretical consequences noted.** Most of the new
line count is a rewrite for speed that computes the same objects: balanced and
height-reduced integral bases W0, W∞ with a diagonal transition and exact
polynomial-inverse certificates (`model_precompute.m`); a p-saturated,
pivot-complement, optionally LLL-shortened basis of H¹_dR with exact
modular/Dixon linear algebra instead of Magma's `Kernel`/`Complement`
(`exact_linear_algebra.m`, `coho.m`); residue kernels from CRT generators without
forming the residue matrix; prepared and bounded modular reductions, Kronecker-packed
products and a sparse Newton lift in `froblift`; Z-independent "ambient" caching of
Frobenius structures and parallel transports; sharing of Frobenius and height
contractions across correspondences through an exactly certified Hecke-algebra
basis (`hecke_heights.m`, `bounded_family.m`); checkpoints and resumption. Each
fast path either asserts an exact identity or falls back to the legacy routine,
and `*_validate` options compare with the old code. The consequences that are not
purely computational: the *bases* of H¹ and of the integral closures differ from
Magma's choices (allowed by Tuitman's theory, but all coordinates differ);
infinite residue disks are no longer lifted in `Qp_points`; the full local
certificate of the CRT residue kernel runs only under
`validate_cohomology_linear_algebra` (default off); and restored Hodge checkpoints
keep the old pole-order `Nhodge` rather than the λ-bound.

---

### Not changed

`QCModQuartic`, `second_patch_quartic.m`, the Teichmüller and local-coordinate
routines, the height formula `h(Φ)`, the fake-point criterion and the meaning of
the returned boolean, the parallel-transport geometry (base point → Teichmüller
point → disk), the working-precision formula `Nmax`, and `f₂ = ⌊log_p(m_∞ e_∞)⌋`.
`mws_qc.m` (Mordell–Weil sieve), `howe_zhu.m` and `models_X0Nplus_g2g3.m` are
unchanged in the full fork but are not part of this repository; neither is
`divisor_heights.m`, which changed only in two precision fixes (ramification
index instead of degree in the residue-sum precision; absolute instead of
relative precision cap).

### The interface

A local browser interface
generates a Magma driver per run. Since 24 November 2026 it is part of this
repository under `Code/qcmod_interactive/` with the launcher `start.py`,
adapted to this layout: the engine at `Code/QCMod`, the helper modules under
their names below, `LocalHeights_nsplus.m` copied from `Code/` into each run,
the CM adapters and premises file read from `Models for X_ns+(N)` and `Code/`.
Its three Magma helper modules are renamed `xnsplus_geometry.m`
(fresh admissibility of the integral bases mod p, disk-coverage table),
`xnsplus_checks.m` (frozen training-point certificate, optional logarithm-rank
certificate) and `xnsplus_local.m` (fresh local-height family at N, constraint
and horizontal-height tables), and the example scripts `qc_Xns19.m` and
`qc_Xns23.m`, which are the drivers of two certified runs with relative paths.
They drive `QCModAffine` with the options above and add instrumentation only.
The only other difference from the engine as audited on 21–23 October 2026 is that
`height_calculations/nsplus_bad_heights.m` loads `Code/LocalHeights_nsplus.m`
directly instead of a per-run copy.
