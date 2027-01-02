<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron.**

Partial formalization of the paper's results: the algebraic, analytic, extremal-function, variational, and matrix cores across Parts I–IV and Appendix A are proved directly with zero custom axioms, while all 22 main theorems, corollaries, and propositions are formalized conditionally on explicitly typed cited literature results and named differential-geometric and geometric-measure-theory bridge steps of this paper's own proof (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every theorem in this folder is checked by Lean's kernel | passed |
| nanoda and con-ron | Two independent proof checkers re-checked the exported proofs | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_almost_symmetric_volume_rigidity/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Croke–Dairbekov–Sharafutdinov (2000) Conjecture Holds for Almost Locally Symmetric Manifolds

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity).

## Scope and Status

This is a **partial formalization** built on Lean 4.37.1 and Mathlib with zero custom axioms and zero open proof placeholders. All 48 numbered environments of version 3 (13 theorems, 7 corollaries, 2 propositions, and 26 lemmas) are mapped in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

### Proved Directly Without Additional Geometric Assumptions

Every declaration below is proved unconditionally from Lean's three standard axioms on concrete real-object structures (with compiled non-vacuous witnesses in `AlmostSymmetric/Defs/Witnesses.lean`):

- **Extremal functions, Dress retraction, and injective hull (`AlmostSymmetric/Proofs/Extremal.lean`):**
  - Lemma `vol:retract` (all four parts: self-duality `p(φ) = p(φ)*`, continuity, partner attainment, 1-Lipschitz non-expansiveness, idempotence, and `Γ`-equivariance on `BoundarySpace`);
  - Lemma `vol:heights` (construction of `B` and `Θ`, 1-Lipschitz property, `Γ`-equivariance, extremality and continuity of `Θ(x, y, ·)`, universal `2δ` height bound, and `4δ` diameter bound on `ℬ_x`);
  - Lemma `cb:hull` (b) (`Γ`-equivariant `L`-Lipschitz extension from `X₀ ⊆ X` into the injective hull `ℰ`) and (c) (constant-shift rigidity `S = b`);
  - Lemma `cb:change` (extremal comparison `e' ≤ e → e' = e` and ray-limit equality).
- **Part III analytic, probabilistic, numerical, and matrix cores (`AlmostSymmetric/Proofs/DiameterJ.lean`, `AlmostSymmetric/Proofs/DiameterMatrix.lean`):**
  - Properties of `J(u) = √u coth(√u) - 1`: nonnegativity, strict positivity, continuity, strict monotonicity, concavity on `[0, ∞)`, and unique existence of `t_n > 0` for `n ≥ 5`;
  - Scale-free second-moment bound `∫ W r² dμ ≤ (b / (1 + b)) Δ²` and ratio `3n / (4n + 2)`;
  - Eigenvalue product minimization `∏ (a - q_i) ≥ (a - 1)^n` with uniqueness for `n ≥ 5`, symmetric-plus-skew determinant inequality `det(S + A) ≥ det(S)`, Frobenius-trace determinant bound `det(1 + E) ≥ 1`, and singular-value AM-GM bound `|det A| ≤ 1`;
  - Exact certified dimension-4 numerical check (`0.58525 * 4.4² < 3.367²` and `J(3.367²) < 2.376 < 50/21`).
- **Part I algebraic, analytic, and defect-absorption cores (`AlmostSymmetric/Proofs/VolumeCore.lean`, `AlmostSymmetric/Proofs/AuxiliaryCores.lean`, `AlmostSymmetric/Proofs/DeepAnalysisCores.lean`):**
  - Rank-one symmetric space entropy gap `λ = n + d - 2 > √2 d` across `ℝ, ℂ, ℍ, 𝕆`;
  - Lemma `vol:jacobian` polar-decomposition bound, convex-weight BCG combination, and first-order trace-error cancellation;
  - Lemma `vol:angles` quadratic `log(cosh d)` lower bound, angle bound, Gronwall linear ODE, and algebraic assembly;
  - Lemma `vol:size` monotonicity, exact growth inequality `\eqref{eq:vol_11}`, exponent `β = 2(n - 1)/(n + 1) < 2`, and subquadratic partner bootstrap;
  - Lemma `vol:even` partner lower bound and triangle inequality; Lemma `vol:poincare` algebraic closing inequality;
  - Section 7 triple-angle `L²` identity, area-formula defect bound, and defect-absorption vanishing (`I ≤ (1/4 + 1/4) I → I = 0`).
- **Part II and Appendix A cores (`AlmostSymmetric/Proofs/EntropyAndWalls.lean`, `AlmostSymmetric/Proofs/DeepAnalysisCores.lean`):**
  - Lemma `ent:heights` (all four parts (a)–(d) proved unconditionally on `ConjugacyHeightData`);
  - Lemma `ent:bounds` (a) probability-measure barycentre distance bound `R ≤ 3 L`;
  - Section 11 constant-vanishing (`c = 0`) from two-sided bounds;
  - Appendix A moving-walls positive-semidefinite determinant bound `det(1 + B) ≥ 1`, outward radial bound `l - n Δ`, and reversal-shift lemma (`h' = ψ_{b/2} ∘ h`).
- **Part IV variational, ODE, matrix, and curvature cores (`AlmostSymmetric/Proofs/PartIVCore.lean`, `AlmostSymmetric/Proofs/AuxiliaryCores.lean`, `AlmostSymmetric/Proofs/DeepAnalysisCores.lean`):**
  - Ekeland's variational principle proved from scratch in any complete metric space;
  - Lemma `cb:John` (a) singular-value AM-GM bound and quantitative entropy-defect stability (`∑ (σ_i - 1 - log σ_i) ≤ n δ - log(1 - δ)`);
  - Lemma `cb:density` algebraic step and ODE integration yielding the `c_n' ρ^n` lower density bound;
  - Lemma `cb:estimates` hyperbolic tangent lower bound (`q tanh(q/2) ≥ 0.46 q min(1, q)`) and unit-vector `σ` construction;
  - Lemma `cb:R` horoball-centre matrix lower bound `det(1 + D) ≥ exp(tr D - |D|²) ≥ exp(tr D / 2) ≥ 1` and cubic contraction;
  - Lemma `cb:lsc` closing limit, Theorem `cb:domains` two-sided height estimate, Theorem `cb:path` first-exception infimum and limiting volume inequality, Theorem `cb:fillings` (c) small-volume distance exclusion, and Corollary `cb:examples` Gromov–Thurston warped-product curvature bounds.

### Conditional Main Statements and Explicitly Typed Assumptions

All 22 main results in `AlmostSymmetric/Paper/Statements.lean` are conditional on two openly separated classes of typed hypotheses (detailed in [WHAT_TO_READ.md](WHAT_TO_READ.md)):

1. **Cited external theorems from the literature:**
   - Besson–Courtois–Gallot (1995, 1996) and Ruan (2022) (barycentre determinant inequality and minimal entropy rigidity);
   - Hamenstädt (1992, 1999) and Feldman–Ornstein (1987) (time-preserving conjugacies, surface regularity, and volume equality for `κ < 4`);
   - D'Ambrosio (preprint, Theorems 1.2 and 1.3) and Wu–Peng (preprint, Theorem 1.1) (smooth contact conjugacy and volume equality from equal marked length spectra);
   - Gromov (1978), Peters (1987), Coornaert (1993), Bessières–Besson–Courtois–Gallot (2012), and Taylor (2006) (diameter bound, Cheeger–Gromov compactness, shadow lemma, limit-isometry rigidity, and `C¹` isometry regularity);
   - Goel (companion paper, Theorems 32.1(3) and 34.1(1)) (dimension-4 matrix and second-moment inequalities);
   - Ambrosio–Kirchheim (2000), Kirchheim (1994), Ivanov (2009), John's ellipsoid theorem, and Wenger (2005) (metric integral currents, slicing, inscribed volume, and Banach-space isoperimetric inequality);
   - Gromov–Thurston (1987), Pansu (1989), and Bourdon (1995) (branched-cover non-symmetric manifolds and conformal dimension);
   - Myers–Steenrod, Klingenberg (1974), Mañé (1987), and Eberlein (1973).
2. **Differential-geometric and geometric-measure-theory steps of this paper's own proof not yet formalized from scratch (absent from Mathlib 4.37.1):**
   - **Part I (`vol:main`, `vol:filling`, `vol:rigid`, `vol:uniform`):** Riemannian manifold curvature, Levi-Civita connection, Jacobi/Riccati equations, harmonic-coordinate compactness (`vol:model`), round-measure logarithmic gradients (`vol:round`), horosphere Jacobian comparison (`vol:pairs`), degree-theoretic existence of the natural map (`vol:map`), maximal-function integral estimates (`vol:even`), mod-2 superlevel coarea/isoperimetric Poincaré step (`vol:poincare`), ball-volume local-isometry descent (`vol:isometry`), glued-collar extension and interior-to-boundary smoothness (`vol:filling`), `C³`-to-`(1.1)` rescaling (`vol:uniform`), and non-orientable orientation-cover lifting / centralizer descent (`vol:rigid`, `vol:uniform` are formalized in the oriented case via `C.degreeOne`);
   - **Part II (`ent:near`, `ent:c2cor`, `ent:entropy`, `ent:compact`):** Section 8 conjugacy-to-height construction (`ConjugacyHeightData`) and pointed equivariant Gromov–Hausdorff precompactness (not formalized in `prop_ent_compact`), Morse-lemma convergence of Busemann functions and conformal densities (`ent:limits`), near-equality BCG barycentre stability (`ent:bounds`), BV push-forward Poincaré step (`ent:constant`), Section 11 equicontinuity, `Γ`-invariance, two-sided constant bounds, feet diameter-vanishing, `C²`-to-`C⁰` rescaling (`ent:c2cor`), and the Section 11 natural-map limit and `C¹`-diffeomorphism step (`ent:entropy`);
   - **Part III and Appendix A (`diam:size`, `wall:main`, `wall:cor`):** minimax pseudogradient deformation, Sard selection, degree/Myers–Steenrod/ergodicity descent for the height centre (`diam:size`) and moving walls (`wall:main`), constant-shift existence and conjugacy regularity (`wall:cor`), and the `n = 4` Frobenius-to-determinant bridge from `[GoelBL, Thm 32.1(3)]`;
   - **Part IV (`cb:open`, `cb:local`, `cb:symmetric`, `cb:almost`, `cb:path`, `cb:meaning`, `cb:near`, `cb:metrics`, `cb:examples`, `cb:domains`, `cb:fillings`):** Ambrosio–Kirchheim slicing, Vitali covering, Gibbs-measure concentration (`cb:gibbs`, `cb:derivatives`), integral-current equality descent (`cb:equality`), horoball-centre and barycentre-map local/global strict minimality criteria (`cb:local`, `cb:symmetric`, `cb:fillings`(a)–(b) are interface wrappers assuming their conclusion bridges directly), the Part I current absorption bridge (`cb:almost`), the Section 17 contradiction / `MetricPath` openness and Lipschitz volume-transfer fields (`cb:open`, `cb:path`, `cb:near`), pushed-forward cycle bounds and Arzelà–Ascoli hull-rigidity compactness (`cb:meaning`, `cb:metrics`), Gromov–Thurston warped branched-cover strict minimality (`cb:examples`), limiting area and boundary equality descent (`cb:domains`), and relative-current Ekeland lower-density replacement (`cb:fillings`(c)).

## Guide

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the file-by-file map, assumption inventory, and witness summary.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which installs Lean `v4.37.1` from `lean-toolchain`), then from this directory run:

```sh
lake build AlmostSymmetric && lake env lean PrintAxioms.lean
```

Expected result: clean build with exit code `0`, zero warnings, and every declaration in `PrintAxioms.lean` depending only on Lean's three standard axioms.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
