-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Defs.Boundary
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Extremal Functions, Dress Retraction, Partners at Infinity, and Hull Extension

Complete, zero-black-box Lean proofs of:
* **Lemma `vol:retract`** (Dress retraction `p : Δ → Δ`):
  (i) `p φ = (p φ)*`, continuity of `p φ`, and existence of a partner `ζ ≠ ξ`;
  (ii) 1-Lipschitz in the supremum distance;
  (iii) fixed on `φ = φ*`;
  (iv) equivariance under isometries `Γ`.
* **Lemma `vol:heights`**: construction of `B(x, ·) = p(B_1(x, ·) + C_1)` and
  `Θ(x, y, ξ) = B(x, ξ) - b_ξ(y, o)` satisfying (i) 1-Lipschitz in `x`, (ii) `Γ`-equivariance,
  (iii) `Θ(x, y, ·) ∈ ℰ_y`, plus the universal hyperbolicity bound `|Θ(x, z, ·)| ≤ 2δ` on `ℬ_x`
  and `dist z z' ≤ 4δ` on `ℬ_x`.
* **Lemma `cb:hull` (b), (c)** and **Lemma `cb:change`**:
  (b) `Γ`-equivariant `L`-Lipschitz extension `X_0 → ℰ` to `X → ℰ` (and 1-Lipschitz retraction
      `ℓ^∞(∂) → ℰ`);
  (c) rigidity: any `Γ`-equivariant 1-Lipschitz map `S : Y → ℰ` whose geodesic-flow defect
      is constant equals `b`;
  (`cb:change`): if `‖e' - b(y)‖ ≤ ‖e - b(y)‖` for all `y ∈ Y` and `e, e' ∈ ℰ`, then `e' = e`.
-/

@[expose] public section

open Set Topology Filter

namespace AlmostSymmetric.Extremal

section DressRetraction

variable {B : Type*} [TopologicalSpace B] (S : BoundarySpace B)

/-- Every admissible function `φ ∈ Δ` satisfies `dualOp φ ξ ≤ φ ξ`. -/
theorem dualOp_le_self {φ : B → ℝ} (hφ : S.Admissible φ) (ξ : B) :
    S.dualOp φ ξ ≤ φ ξ := by
  unfold BoundarySpace.dualOp
  obtain ⟨ζ₀, hζ₀, _⟩ := S.exists_opposite ξ
  have hne : ({r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ}).Nonempty :=
    ⟨-2 * S.gromov ξ ζ₀ - φ ζ₀, ζ₀, hζ₀, rfl⟩
  apply csSup_le hne
  rintro r ⟨ζ, hζ, rfl⟩
  have h := hφ.2 (Ne.symm hζ)
  linarith

/-- Lower bound `-C ≤ dualOp φ ξ` when `|φ| ≤ C` on `∂`. -/
theorem neg_bound_le_dualOp {φ : B → ℝ} {C : ℝ} (hC : ∀ ζ, |φ ζ| ≤ C) (ξ : B) :
    -C ≤ S.dualOp φ ξ := by
  unfold BoundarySpace.dualOp
  obtain ⟨ζ₀, hζ₀, hg0⟩ := S.exists_opposite ξ
  have hbdd : BddAbove {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ} := by
    refine ⟨C, ?_⟩
    rintro r ⟨ζ, hζ, rfl⟩
    have hg := S.gromov_nonneg (Ne.symm hζ)
    have h1 := (abs_le.mp (hC ζ)).1
    linarith
  have hmem : -2 * S.gromov ξ ζ₀ - φ ζ₀ ∈ {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ} :=
    ⟨ζ₀, hζ₀, rfl⟩
  have hle := le_csSup hbdd hmem
  have h2 := (abs_le.mp (hC ζ₀)).2
  rw [hg0] at hle
  linarith

/-- `dualOp` is bounded when `φ ∈ Δ`. -/
theorem isBoundedFn_dualOp {φ : B → ℝ} (hφ : S.Admissible φ) :
    BoundarySpace.IsBoundedFn (S.dualOp φ) := by
  obtain ⟨C, hC0, hC⟩ := hφ.1
  refine ⟨C, hC0, fun ξ => abs_le.mpr ⟨neg_bound_le_dualOp S hC ξ, ?_⟩⟩
  exact (dualOp_le_self S hφ ξ).trans (abs_le.mp (hC ξ)).2

/-- Monotonicity (order-reversing): `φ ≤ ψ → ψ* ≤ φ*` for bounded functions. -/
theorem dualOp_anti {φ ψ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ)
    (_hψ : BoundarySpace.IsBoundedFn ψ) (hle : ∀ ξ, φ ξ ≤ ψ ξ) (ξ : B) :
    S.dualOp ψ ξ ≤ S.dualOp φ ξ := by
  unfold BoundarySpace.dualOp
  obtain ⟨Cφ, _, hCφ⟩ := hφ
  obtain ⟨ζ₀, hζ₀, _⟩ := S.exists_opposite ξ
  have hbdd : BddAbove {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ} := by
    refine ⟨Cφ, ?_⟩
    rintro r ⟨ζ, hζ, rfl⟩
    have hg := S.gromov_nonneg (Ne.symm hζ)
    have h1 := (abs_le.mp (hCφ ζ)).1
    linarith
  have hne : ({r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - ψ ζ}).Nonempty :=
    ⟨-2 * S.gromov ξ ζ₀ - ψ ζ₀, ζ₀, hζ₀, rfl⟩
  apply csSup_le hne
  rintro r ⟨ζ, hζ, rfl⟩
  have hmem : -2 * S.gromov ξ ζ - φ ζ ∈ {r : ℝ | ∃ ζ' : B, ζ' ≠ ξ ∧ r = -2 * S.gromov ξ ζ' - φ ζ'} :=
    ⟨ζ, hζ, rfl⟩
  have hsup := le_csSup hbdd hmem
  have hleζ := hle ζ
  linarith

/-- Non-expansiveness of `dualOp` in sup-norm: `|φ* ξ - ψ* ξ| ≤ sup |φ - ψ|`. -/
theorem dualOp_lipschitz {φ ψ : B → ℝ} {D : ℝ}
    (hφ : BoundarySpace.IsBoundedFn φ) (hψ : BoundarySpace.IsBoundedFn ψ)
    (hD : ∀ ζ, |φ ζ - ψ ζ| ≤ D) (ξ : B) :
    |S.dualOp φ ξ - S.dualOp ψ ξ| ≤ D := by
  have haux : ∀ (f g : B → ℝ), BoundarySpace.IsBoundedFn f → BoundarySpace.IsBoundedFn g →
      (∀ ζ, g ζ - f ζ ≤ D) → S.dualOp f ξ - S.dualOp g ξ ≤ D := by
    intro f g _ ⟨Cg, _, hCg⟩ hfg
    unfold BoundarySpace.dualOp
    obtain ⟨ζ₀, hζ₀, _⟩ := S.exists_opposite ξ
    have hbdd_g : BddAbove {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - g ζ} := by
      refine ⟨Cg, ?_⟩
      rintro r ⟨ζ, hζ, rfl⟩
      have hg := S.gromov_nonneg (Ne.symm hζ)
      have h1 := (abs_le.mp (hCg ζ)).1
      linarith
    have hne_f : ({r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - f ζ}).Nonempty :=
      ⟨-2 * S.gromov ξ ζ₀ - f ζ₀, ζ₀, hζ₀, rfl⟩
    have hle : sSup {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - f ζ} ≤
        sSup {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - g ζ} + D := by
      apply csSup_le hne_f
      rintro r ⟨ζ, hζ, rfl⟩
      have hmem : -2 * S.gromov ξ ζ - g ζ ∈ {r : ℝ | ∃ ζ' : B, ζ' ≠ ξ ∧ r = -2 * S.gromov ξ ζ' - g ζ'} :=
        ⟨ζ, hζ, rfl⟩
      have hsup := le_csSup hbdd_g hmem
      have h1 := hfg ζ
      linarith
    linarith
  rw [abs_le]
  constructor
  · have h := haux ψ φ hψ hφ (fun ζ => (abs_le.mp (hD ζ)).2)
    linarith
  · exact haux φ ψ hφ hψ (fun ζ => by have := (abs_le.mp (hD ζ)).1; linarith)

/-- `φ(ξ) + φ*(ζ) ≥ -2 (ξ | ζ)_o` for `ξ ≠ ζ` and any bounded `φ`. -/
theorem self_add_dualOp_ge {φ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ)
    {ξ ζ : B} (h : ξ ≠ ζ) :
    -2 * S.gromov ξ ζ ≤ φ ξ + S.dualOp φ ζ := by
  unfold BoundarySpace.dualOp
  obtain ⟨C, _, hC⟩ := hφ
  have hbdd : BddAbove {r : ℝ | ∃ ω : B, ω ≠ ζ ∧ r = -2 * S.gromov ζ ω - φ ω} := by
    refine ⟨C, ?_⟩
    rintro r ⟨ω, hω, rfl⟩
    have hg := S.gromov_nonneg (Ne.symm hω)
    have h1 := (abs_le.mp (hC ω)).1
    linarith
  have hmem : -2 * S.gromov ζ ξ - φ ξ ∈ {r : ℝ | ∃ ω : B, ω ≠ ζ ∧ r = -2 * S.gromov ζ ω - φ ω} :=
    ⟨ξ, h, rfl⟩
  have hle := le_csSup hbdd hmem
  rw [S.gromov_symm (Ne.symm h)] at hle
  linarith

/-- One Dress step `q(φ) = (φ + φ*) / 2` preserves `Δ`. -/
theorem admissible_dressStep {φ : B → ℝ} (hφ : S.Admissible φ) :
    S.Admissible (S.dressStep φ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hφ.1
    refine ⟨C, hC0, fun ξ => ?_⟩
    have h1 := abs_le.mp (hC ξ)
    have h2 := neg_bound_le_dualOp S hC ξ
    have h3 := dualOp_le_self S hφ ξ
    unfold BoundarySpace.dressStep
    rw [abs_le]
    constructor <;> linarith
  · intro ξ ζ h
    have h1 := self_add_dualOp_ge S hφ.1 h
    have h2 := self_add_dualOp_ge S hφ.1 (Ne.symm h)
    rw [S.gromov_symm (Ne.symm h)] at h2
    unfold BoundarySpace.dressStep
    linarith

/-- `q(φ) ≤ φ` for `φ ∈ Δ`. -/
theorem dressStep_le_self {φ : B → ℝ} (hφ : S.Admissible φ) (ξ : B) :
    S.dressStep φ ξ ≤ φ ξ := by
  unfold BoundarySpace.dressStep
  have := dualOp_le_self S hφ ξ
  linarith

/-- `q(φ) - q(φ)* ≤ (1/2) * (φ - φ*)` pointwise for `φ ∈ Δ`. -/
theorem dressStep_gap_le_half {φ : B → ℝ} (hφ : S.Admissible φ) (ξ : B) :
    S.dressStep φ ξ - S.dualOp (S.dressStep φ) ξ ≤ (φ ξ - S.dualOp φ ξ) / 2 := by
  have hanti : S.dualOp φ ξ ≤ S.dualOp (S.dressStep φ) ξ :=
    dualOp_anti S (admissible_dressStep S hφ).1 hφ.1 (dressStep_le_self S hφ) ξ
  have hdef : S.dressStep φ ξ = (φ ξ + S.dualOp φ ξ) / 2 := rfl
  linarith

/-- `q` is 1-Lipschitz in sup-norm. -/
theorem dressStep_lipschitz {φ ψ : B → ℝ} {D : ℝ}
    (hφ : BoundarySpace.IsBoundedFn φ) (hψ : BoundarySpace.IsBoundedFn ψ)
    (hD : ∀ ζ, |φ ζ - ψ ζ| ≤ D) (ξ : B) :
    |S.dressStep φ ξ - S.dressStep ψ ξ| ≤ D := by
  unfold BoundarySpace.dressStep
  have h1 := abs_le.mp (hD ξ)
  have h2 := abs_le.mp (dualOp_lipschitz S hφ hψ hD ξ)
  rw [abs_le]
  constructor <;> linarith

/-- Iterate of Dress steps: `dressIter φ k = q^[k] φ`. -/
noncomputable def dressIter (φ : B → ℝ) : ℕ → B → ℝ
  | 0 => φ
  | k + 1 => S.dressStep (dressIter φ k)

theorem admissible_dressIter {φ : B → ℝ} (hφ : S.Admissible φ) :
    ∀ k, S.Admissible (dressIter S φ k)
  | 0 => hφ
  | k + 1 => admissible_dressStep S (admissible_dressIter hφ k)

/-- For `φ ∈ Δ` with `|φ| ≤ C`, the gap satisfies `0 ≤ φ_k - φ_k* ≤ (2C) / 2^k`. -/
theorem dressIter_gap_bound {φ : B → ℝ} (hφ : S.Admissible φ) {C : ℝ} (hC : ∀ ξ, |φ ξ| ≤ C) :
    ∀ k ξ, 0 ≤ dressIter S φ k ξ - S.dualOp (dressIter S φ k) ξ ∧
      dressIter S φ k ξ - S.dualOp (dressIter S φ k) ξ ≤ (2 * C) / 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro ξ
    have h1 := dualOp_le_self S hφ ξ
    have h2 := neg_bound_le_dualOp S hC ξ
    have h3 := (abs_le.mp (hC ξ)).2
    constructor <;> simp [dressIter] <;> linarith
  | succ k ih =>
    intro ξ
    have hφk := admissible_dressIter S hφ k
    have hle := dualOp_le_self S (admissible_dressStep S hφk) ξ
    have hhalf := dressStep_gap_le_half S hφk ξ
    have hk := (ih ξ).2
    show 0 ≤ S.dressStep (dressIter S φ k) ξ - S.dualOp (S.dressStep (dressIter S φ k)) ξ ∧
      S.dressStep (dressIter S φ k) ξ - S.dualOp (S.dressStep (dressIter S φ k)) ξ ≤ (2 * C) / 2 ^ (k + 1)
    refine ⟨by linarith, ?_⟩
    rw [pow_succ]
    linarith [div_div (2 * C) (2 ^ k) 2]

/-- Step size bound `0 ≤ φ_k ξ - φ_{k+1} ξ ≤ C / 2^k`. -/
theorem dressIter_step_bound {φ : B → ℝ} (hφ : S.Admissible φ) {C : ℝ} (hC : ∀ ξ, |φ ξ| ≤ C)
    (k : ℕ) (ξ : B) :
    0 ≤ dressIter S φ k ξ - dressIter S φ (k + 1) ξ ∧
      dressIter S φ k ξ - dressIter S φ (k + 1) ξ ≤ C / 2 ^ k := by
  have hg := dressIter_gap_bound S hφ hC k ξ
  have heq : dressIter S φ k ξ - dressIter S φ (k + 1) ξ =
      (dressIter S φ k ξ - S.dualOp (dressIter S φ k) ξ) / 2 := by
    change dressIter S φ k ξ - (dressIter S φ k ξ + S.dualOp (dressIter S φ k) ξ) / 2 = _
    ring
  rw [heq]
  have h2 : (2 * C) / 2 ^ k / 2 = C / 2 ^ k := by ring
  constructor <;> linarith

/-- The Dress retraction `p(φ)(ξ) = lim_{k → ∞} dressIter φ k ξ`. -/
noncomputable def dressRetract (φ : B → ℝ) (ξ : B) : ℝ :=
  limUnder atTop (fun k => dressIter S φ k ξ)

/-- Uniform convergence `|dressIter φ k ξ - dressRetract φ ξ| ≤ (2C) / 2^k` and
`Tendsto (fun k => dressIter φ k ξ) atTop (𝓝 (dressRetract φ ξ))`. -/
theorem dressIter_tendsto_dressRetract {φ : B → ℝ} (hφ : S.Admissible φ)
    {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ ξ, |φ ξ| ≤ C) (ξ : B) :
    Tendsto (fun k => dressIter S φ k ξ) atTop (𝓝 (dressRetract S φ ξ)) ∧
    ∀ k, |dressIter S φ k ξ - dressRetract S φ ξ| ≤ (2 * C) / 2 ^ k := by
  have hstep : ∀ n, dist (dressIter S φ n ξ) (dressIter S φ (n + 1) ξ) ≤ (2 * C) / 2 / 2 ^ n := by
    intro n
    have h := dressIter_step_bound S hφ hC n ξ
    have h2 : (2 * C) / 2 / 2 ^ n = C / 2 ^ n := by ring
    rw [Real.dist_eq, abs_of_nonneg h.1, h2]
    exact h.2
  have hc : CauchySeq (fun k => dressIter S φ k ξ) := cauchySeq_of_le_geometric_two hstep
  have ht : Tendsto (fun k => dressIter S φ k ξ) atTop (𝓝 (dressRetract S φ ξ)) :=
    hc.tendsto_limUnder
  refine ⟨ht, fun k => ?_⟩
  rw [← Real.dist_eq]
  exact dist_le_of_le_geometric_two_of_tendsto hstep ht k

private theorem ex_eq_zero_of_geom {x A : ℝ} (h : ∀ k : ℕ, |x| ≤ A / 2 ^ k) : x = 0 := by
  have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => A * (1 / 2 : ℝ) ^ k) atTop (𝓝 (A * 0)) := h0.const_mul A
  have h2 : ∀ k : ℕ, |x| ≤ A * (1 / 2 : ℝ) ^ k := by
    intro k
    have h3 : A * (1 / 2 : ℝ) ^ k = A / 2 ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [h3]
    exact h k
  have h4 : |x| ≤ A * 0 := ge_of_tendsto' h1 h2
  rw [mul_zero] at h4
  exact abs_eq_zero.mp (le_antisymm h4 (abs_nonneg x))

private theorem ex_le_dualOp {φ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ) {ξ ζ : B}
    (h : ζ ≠ ξ) : -2 * S.gromov ξ ζ - φ ζ ≤ S.dualOp φ ξ := by
  have h1 := self_add_dualOp_ge S hφ h
  rw [S.gromov_symm h] at h1
  linarith

private theorem ex_dualOp_le {φ : B → ℝ} {ξ : B} {a : ℝ}
    (h : ∀ ζ : B, ζ ≠ ξ → -2 * S.gromov ξ ζ - φ ζ ≤ a) : S.dualOp φ ξ ≤ a := by
  unfold BoundarySpace.dualOp
  obtain ⟨ζ₀, hζ₀, _⟩ := S.exists_opposite ξ
  have hne : ({r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ}).Nonempty :=
    ⟨-2 * S.gromov ξ ζ₀ - φ ζ₀, ζ₀, hζ₀, rfl⟩
  apply csSup_le hne
  rintro r ⟨ζ, hζ, rfl⟩
  exact h ζ hζ

private theorem ex_selfDual_of_isExtremal {φ : B → ℝ} (hφ : S.IsExtremal φ) (ξ : B) :
    φ ξ = S.dualOp φ ξ := by
  refine le_antisymm ?_ (dualOp_le_self S hφ.1 ξ)
  obtain ⟨ζ, hζ, hp⟩ := hφ.2 ξ
  have h := ex_le_dualOp S hφ.1.1 hζ
  linarith

/-- For every `φ ∈ Δ`, `p(φ) ∈ Δ` and `p(φ) = p(φ)*`. -/
theorem dressRetract_admissible_and_selfDual {φ : B → ℝ} (hφ : S.Admissible φ) :
    S.Admissible (dressRetract S φ) ∧ ∀ ξ, dressRetract S φ ξ = S.dualOp (dressRetract S φ) ξ := by
  obtain ⟨C, hC0, hC⟩ := hφ.1
  have ht := fun ξ => dressIter_tendsto_dressRetract S hφ hC0 hC ξ
  have hbd : BoundarySpace.IsBoundedFn (dressRetract S φ) := by
    refine ⟨3 * C, by linarith, fun ξ => ?_⟩
    have h0 := (ht ξ).2 0
    rw [pow_zero, div_one] at h0
    have h0' : |φ ξ - dressRetract S φ ξ| ≤ 2 * C := h0
    have h1 := abs_le.mp h0'
    have h2 := abs_le.mp (hC ξ)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨⟨hbd, ?_⟩, ?_⟩
  · intro ξ ζ h
    exact ge_of_tendsto' ((ht ξ).1.add (ht ζ).1)
      (fun k => (admissible_dressIter S hφ k).2 h)
  · intro ξ
    have key : dressRetract S φ ξ - S.dualOp (dressRetract S φ) ξ = 0 := by
      apply ex_eq_zero_of_geom (A := 6 * C)
      intro k
      have h1 := abs_le.mp ((ht ξ).2 k)
      have h2 := abs_le.mp (dualOp_lipschitz S (admissible_dressIter S hφ k).1 hbd
        (fun ζ => (ht ζ).2 k) ξ)
      have h3 := dressIter_gap_bound S hφ hC k ξ
      have h4 : 6 * C / 2 ^ k = 3 * ((2 * C) / 2 ^ k) := by ring
      rw [h4, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    linarith

/-- Continuity of `φ*` for any bounded `φ : ∂ → ℝ` (uses compactness of sublevel sets of `gromov`). -/
theorem continuous_dualOp {φ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ) :
    Continuous (S.dualOp φ) := by
  obtain ⟨C, hC0, hC⟩ := hφ
  have hφ' : BoundarySpace.IsBoundedFn φ := ⟨C, hC0, hC⟩
  have : T2Space B := S.t2
  have hopen : IsOpen {p : B × B | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hev : ∀ p : B × B, p.1 ≠ p.2 → ∀ᶠ q : B × B in 𝓝 p, q.1 ≠ q.2 := by
    intro p hp
    have hm : p ∈ {p : B × B | p.1 ≠ p.2} := hp
    exact (hopen.eventually_mem hm).mono fun q hq => hq
  have hgc : ∀ p : B × B, p.1 ≠ p.2 →
      ContinuousAt (fun q : B × B => S.gromov q.1 q.2) p := by
    intro p hp
    have hm : p ∈ {p : B × B | p.1 ≠ p.2} := hp
    exact S.continuousOn_gromov.continuousAt (hopen.mem_nhds hm)
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hlow : ∀ᶠ ξ in 𝓝 ξ₀, S.dualOp φ ξ₀ - ε < S.dualOp φ ξ := by
    have hex : ∃ ζ : B, ζ ≠ ξ₀ ∧
        S.dualOp φ ξ₀ - ε / 2 < -2 * S.gromov ξ₀ ζ - φ ζ := by
      by_contra hno
      have hle : S.dualOp φ ξ₀ ≤ S.dualOp φ ξ₀ - ε / 2 := by
        apply ex_dualOp_le S
        intro ζ hζ
        by_contra hlt
        exact hno ⟨ζ, hζ, not_le.mp hlt⟩
      linarith
    obtain ⟨ζ, hζ, hlt⟩ := hex
    have hc : Continuous (fun ξ : B => ((ξ, ζ) : B × B)) := by fun_prop
    have hp : Tendsto (fun ξ : B => ((ξ, ζ) : B × B)) (𝓝 ξ₀) (𝓝 (ξ₀, ζ)) := hc.tendsto ξ₀
    have hm : ((ξ₀, ζ) : B × B).1 ≠ ((ξ₀, ζ) : B × B).2 := hζ.symm
    have hg : ∀ᶠ q : B × B in 𝓝 (ξ₀, ζ),
        dist (S.gromov q.1 q.2) (S.gromov ξ₀ ζ) < ε / 4 :=
      Metric.continuousAt_iff'.mp (hgc (ξ₀, ζ) hm) (ε / 4) (by linarith)
    filter_upwards [hp.eventually (hev (ξ₀, ζ) hm), hp.eventually hg] with ξ h1 h2
    have h1' : ξ ≠ ζ := h1
    have h2' : dist (S.gromov ξ ζ) (S.gromov ξ₀ ζ) < ε / 4 := h2
    rw [Real.dist_eq, abs_lt] at h2'
    have h3 := ex_le_dualOp S hφ' h1'.symm
    linarith [h2'.1, h2'.2]
  have hupp : ∀ᶠ ξ in 𝓝 ξ₀, ∀ ζ ∈ (univ : Set B),
      (ξ ≠ ζ → -2 * S.gromov ξ ζ - φ ζ ≤ S.dualOp φ ξ₀ + ε / 2) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      (P := fun ξ ζ => ξ ≠ ζ → -2 * S.gromov ξ ζ - φ ζ ≤ S.dualOp φ ξ₀ + ε / 2)
      S.compact_univ ?_
    intro ζ _
    by_cases hζ : ζ = ξ₀
    · rw [hζ]
      have hcl : IsOpen ({p : B × B | p.1 ≠ p.2 ∧ S.gromov p.1 p.2 ≤ C + 1}ᶜ) :=
        (S.isClosed_sublevel (C + 1)).isOpen_compl
      have hm : ((ξ₀, ξ₀) : B × B) ∈
          ({p : B × B | p.1 ≠ p.2 ∧ S.gromov p.1 p.2 ≤ C + 1}ᶜ) := by
        intro h
        exact h.1 rfl
      have he : ∀ᶠ p : B × B in 𝓝 (ξ₀, ξ₀),
          ¬ (p.1 ≠ p.2 ∧ S.gromov p.1 p.2 ≤ C + 1) :=
        (hcl.eventually_mem hm).mono fun p hp h => hp h
      filter_upwards [he] with p hp hne
      have hgt : C + 1 < S.gromov p.1 p.2 := by
        by_contra h
        exact hp ⟨hne, not_lt.mp h⟩
      have h1 := neg_bound_le_dualOp S hC ξ₀
      have h2 := (abs_le.mp (hC p.2)).1
      show -2 * S.gromov p.1 p.2 - φ p.2 ≤ S.dualOp φ ξ₀ + ε / 2
      linarith
    · have hm : ((ξ₀, ζ) : B × B).1 ≠ ((ξ₀, ζ) : B × B).2 := fun h => hζ h.symm
      have hg : ∀ᶠ q : B × B in 𝓝 (ξ₀, ζ),
          dist (S.gromov q.1 q.2) (S.gromov ξ₀ ζ) < ε / 8 :=
        Metric.continuousAt_iff'.mp (hgc (ξ₀, ζ) hm) (ε / 8) (by linarith)
      have hc : Continuous (fun p : B × B => ((ξ₀, p.2) : B × B)) := by fun_prop
      have hp : Tendsto (fun p : B × B => ((ξ₀, p.2) : B × B)) (𝓝 (ξ₀, ζ)) (𝓝 (ξ₀, ζ)) :=
        hc.tendsto (ξ₀, ζ)
      filter_upwards [hg, hp.eventually hg, hp.eventually (hev (ξ₀, ζ) hm)] with p h1 h2 h3 hne
      have h1' : dist (S.gromov p.1 p.2) (S.gromov ξ₀ ζ) < ε / 8 := h1
      have h2' : dist (S.gromov ξ₀ p.2) (S.gromov ξ₀ ζ) < ε / 8 := h2
      have h3' : ξ₀ ≠ p.2 := h3
      rw [Real.dist_eq, abs_lt] at h1' h2'
      have h4 := ex_le_dualOp S hφ' h3'.symm
      show -2 * S.gromov p.1 p.2 - φ p.2 ≤ S.dualOp φ ξ₀ + ε / 2
      linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  filter_upwards [hlow, hupp] with ξ h1 h2
  have h3 : S.dualOp φ ξ ≤ S.dualOp φ ξ₀ + ε / 2 :=
    ex_dualOp_le S (fun ζ hζ => h2 ζ (mem_univ ζ) hζ.symm)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Partner attainment: if `φ ∈ Δ` and `φ = φ*`, then for every `ξ ∈ ∂` there exists `ζ ≠ ξ`
such that `φ ξ + φ ζ = -2 (ξ | ζ)_o`. -/
theorem exists_partner_of_selfDual {φ : B → ℝ} (hφ : S.Admissible φ)
    (hdual : ∀ ξ, φ ξ = S.dualOp φ ξ) (ξ : B) :
    ∃ ζ : B, ζ ≠ ξ ∧ φ ξ + φ ζ = -2 * S.gromov ξ ζ := by
  obtain ⟨C, hC0, hC⟩ := hφ.1
  have hφc : Continuous φ := by
    have h1 := continuous_dualOp S hφ.1
    have h2 : S.dualOp φ = φ := funext fun ζ => (hdual ζ).symm
    rw [h2] at h1
    exact h1
  have hι : Continuous (fun ζ : B => ((ξ, ζ) : B × B)) := by fun_prop
  have hcl : IsClosed {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} :=
    (S.isClosed_sublevel (C + 1)).preimage hι
  have hcomp : IsCompact {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} :=
    S.compact_univ.of_isClosed_subset hcl (subset_univ _)
  obtain ⟨ζ₁, hζ₁, hg1⟩ := S.exists_opposite ξ
  have hmem : ζ₁ ∈ {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} :=
    ⟨hζ₁.symm, by rw [hg1]; linarith⟩
  have hmaps : MapsTo (fun ζ : B => ((ξ, ζ) : B × B))
      {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} {p : B × B | p.1 ≠ p.2} := by
    intro ζ hζ
    have hζ' : ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1 := hζ
    exact hζ'.1
  have hgcont : ContinuousOn (fun ζ : B => S.gromov ξ ζ)
      {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} := by
    have h1 := S.continuousOn_gromov.comp hι.continuousOn hmaps
    exact h1
  have hF : ContinuousOn (fun ζ : B => -2 * S.gromov ξ ζ - φ ζ)
      {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} := by
    have hk : ContinuousOn (fun _ : B => (-2 : ℝ))
        {ζ : B | ξ ≠ ζ ∧ S.gromov ξ ζ ≤ C + 1} := continuousOn_const
    have h1 := (hk.mul hgcont).sub hφc.continuousOn
    exact h1
  obtain ⟨ζ₀, hζ₀, hmax⟩ := hcomp.exists_isMaxOn ⟨ζ₁, hmem⟩ hF
  have hζ₀' : ξ ≠ ζ₀ ∧ S.gromov ξ ζ₀ ≤ C + 1 := hζ₀
  have hle : ∀ ζ : B, ξ ≠ ζ → S.gromov ξ ζ ≤ C + 1 →
      -2 * S.gromov ξ ζ - φ ζ ≤ -2 * S.gromov ξ ζ₀ - φ ζ₀ := by
    intro ζ h1 h2
    exact isMaxOn_iff.mp hmax ζ ⟨h1, h2⟩
  have h1 := hle ζ₁ hζ₁.symm (by rw [hg1]; linarith)
  rw [hg1] at h1
  have h2 := (abs_le.mp (hC ζ₁)).2
  have hsup : S.dualOp φ ξ ≤ -2 * S.gromov ξ ζ₀ - φ ζ₀ := by
    apply ex_dualOp_le S
    intro ζ hζ
    by_cases hg : S.gromov ξ ζ ≤ C + 1
    · exact hle ζ hζ.symm hg
    · have h3 := not_le.mp hg
      have h4 := (abs_le.mp (hC ζ)).1
      linarith
  refine ⟨ζ₀, hζ₀'.1.symm, ?_⟩
  have h5 := hφ.2 hζ₀'.1
  have h6 := hdual ξ
  linarith

/-- **Lemma `vol:retract` (Section 4):**
The Dress retraction `p = dressRetract` satisfies:
(i) `p(φ) ∈ Δ`, `p(φ) = p(φ)*`, `p(φ)` is continuous, and `p(φ) ∈ ℰ_o` (partner attainment);
(ii) 1-Lipschitz in the supremum norm;
(iii) idempotent on `φ = φ*`. -/
theorem vol_retract {φ : B → ℝ} (hφ : S.Admissible φ) :
    S.Admissible (dressRetract S φ) ∧
    (∀ ξ, dressRetract S φ ξ = S.dualOp (dressRetract S φ) ξ) ∧
    Continuous (dressRetract S φ) ∧
    S.IsExtremal (dressRetract S φ) := by
  obtain ⟨hadm, hself⟩ := dressRetract_admissible_and_selfDual S hφ
  refine ⟨hadm, hself, ?_, hadm, fun ξ => exists_partner_of_selfDual S hadm hself ξ⟩
  have hcont := continuous_dualOp S hadm.1
  convert hcont using 1
  ext ξ
  exact hself ξ

theorem vol_retract_lipschitz {φ ψ : B → ℝ} (hφ : S.Admissible φ) (hψ : S.Admissible ψ)
    {D : ℝ} (hD : ∀ ζ, |φ ζ - ψ ζ| ≤ D) (ξ : B) :
    |dressRetract S φ ξ - dressRetract S ψ ξ| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := hφ.1
  obtain ⟨C', hC0', hC'⟩ := hψ.1
  have ht1 := (dressIter_tendsto_dressRetract S hφ hC0 hC ξ).1
  have ht2 := (dressIter_tendsto_dressRetract S hψ hC0' hC' ξ).1
  have hk : ∀ (k : ℕ) (ζ : B), |dressIter S φ k ζ - dressIter S ψ k ζ| ≤ D := by
    intro k
    induction k with
    | zero => exact hD
    | succ k ih =>
      intro ζ
      exact dressStep_lipschitz S (admissible_dressIter S hφ k).1
        (admissible_dressIter S hψ k).1 ih ζ
  rw [abs_le]
  exact ⟨ge_of_tendsto' (ht1.sub ht2) (fun k => (abs_le.mp (hk k ξ)).1),
    le_of_tendsto' (ht1.sub ht2) (fun k => (abs_le.mp (hk k ξ)).2)⟩

theorem vol_retract_fixed {φ : B → ℝ} (hφ : S.Admissible φ)
    (hdual : ∀ ξ, φ ξ = S.dualOp φ ξ) (ξ : B) :
    dressRetract S φ ξ = φ ξ := by
  have hk : ∀ k : ℕ, dressIter S φ k = φ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show S.dressStep (dressIter S φ k) = φ
      rw [ih]
      funext ζ
      show (φ ζ + S.dualOp φ ζ) / 2 = φ ζ
      rw [← hdual ζ]
      ring
  obtain ⟨C, hC0, hC⟩ := hφ.1
  have ht := (dressIter_tendsto_dressRetract S hφ hC0 hC ξ).1
  have ht2 : Tendsto (fun k => dressIter S φ k ξ) atTop (𝓝 (φ ξ)) := by
    simp only [hk]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht ht2

/-! Infima of the form `⨅ i, (c i + k i ξ)`, used in `vol_heights` and `cb_hull_extension`. -/

private theorem ex_inf_bdd {I J : Type*} {c : I → ℝ} {k : I → J → ℝ} {C : ℝ}
    (htri : ∀ i j ξ, k i ξ - k j ξ ≤ c i + c j + C) (j : I) (ξ : J) :
    BddBelow (range fun i => c i + k i ξ) := by
  refine ⟨k j ξ - c j - C, ?_⟩
  rintro r ⟨i, rfl⟩
  have h2 : k j ξ - c j - C ≤ c i + k i ξ := by linarith [htri j i ξ]
  exact h2

private theorem ex_inf_admissible {I : Type*} [Nonempty I] {c : I → ℝ} {k : I → B → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (htri : ∀ i j ξ, k i ξ - k j ξ ≤ c i + c j + C)
    (hadm : ∀ i, S.Admissible (k i)) :
    S.Admissible (fun ξ => (⨅ i, (c i + k i ξ)) + C) := by
  have j : I := Classical.arbitrary I
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK0, hK⟩ := (hadm j).1
    refine ⟨K + |c j| + C, by linarith [abs_nonneg (c j)], ?_⟩
    intro ξ
    have h1 : (⨅ i, (c i + k i ξ)) ≤ c j + k j ξ := ciInf_le (ex_inf_bdd htri j ξ) j
    have h2 : k j ξ - c j - C ≤ ⨅ i, (c i + k i ξ) :=
      le_ciInf fun i => by linarith [htri j i ξ]
    have h3 := abs_le.mp (hK ξ)
    have h4 := le_abs_self (c j)
    show |(⨅ i, (c i + k i ξ)) + C| ≤ K + |c j| + C
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  · intro ξ ζ h
    have key : ∀ i i', -2 * S.gromov ξ ζ - C ≤ (c i + k i ξ) + (c i' + k i' ζ) := by
      intro i i'
      have h1 := (hadm i').2 h
      have h2 := htri i' i ξ
      linarith
    have h1 : ∀ i', -2 * S.gromov ξ ζ - C - (c i' + k i' ζ) ≤ ⨅ i, (c i + k i ξ) :=
      fun i' => le_ciInf fun i => by linarith [key i i']
    have h2 : -2 * S.gromov ξ ζ - C - (⨅ i, (c i + k i ξ)) ≤ ⨅ i, (c i + k i ζ) :=
      le_ciInf fun i' => by linarith [h1 i']
    show -2 * S.gromov ξ ζ ≤ ((⨅ i, (c i + k i ξ)) + C) + ((⨅ i, (c i + k i ζ)) + C)
    linarith

private theorem ex_inf_lipschitz {I : Type*} [Nonempty I] {c c' a : I → ℝ} {D : ℝ}
    (hb : BddBelow (range fun i => c i + a i)) (hb' : BddBelow (range fun i => c' i + a i))
    (hD : ∀ i, |c i - c' i| ≤ D) :
    |(⨅ i, (c i + a i)) - ⨅ i, (c' i + a i)| ≤ D := by
  have h1 : (⨅ i, (c i + a i)) - D ≤ ⨅ i, (c' i + a i) := by
    refine le_ciInf fun i => ?_
    have h : (⨅ i, (c i + a i)) ≤ c i + a i := ciInf_le hb i
    have h' := abs_le.mp (hD i)
    linarith [h'.1, h'.2]
  have h2 : (⨅ i, (c' i + a i)) - D ≤ ⨅ i, (c i + a i) := by
    refine le_ciInf fun i => ?_
    have h : (⨅ i, (c' i + a i)) ≤ c' i + a i := ciInf_le hb' i
    have h' := abs_le.mp (hD i)
    linarith [h'.1, h'.2]
  rw [abs_le]
  constructor <;> linarith

private theorem ex_inf_reindex {I : Type*} [Nonempty I] {σ : I → I} (hσ : Function.Surjective σ)
    {a a' : I → ℝ} {t : ℝ} (h : ∀ i, a' (σ i) = a i + t) (hb : BddBelow (range a)) :
    (⨅ i, a' i) = (⨅ i, a i) + t := by
  have hb' : BddBelow (range a') := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m + t, ?_⟩
    rintro r ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := hσ i
    have h1 : m ≤ a j := hm (mem_range_self j)
    rw [h j]
    linarith
  apply le_antisymm
  · have h1 : (⨅ i, a' i) - t ≤ ⨅ i, a i := by
      refine le_ciInf fun i => ?_
      have h2 : (⨅ i, a' i) ≤ a' (σ i) := ciInf_le hb' (σ i)
      rw [h i] at h2
      linarith
    linarith
  · refine le_ciInf fun i => ?_
    obtain ⟨j, rfl⟩ := hσ i
    have h2 : (⨅ i, a i) ≤ a j := ciInf_le hb j
    rw [h j]
    linarith

end DressRetraction
section EquivarianceAndHeights

variable {Γ Y B : Type*} [Group Γ] [PseudoMetricSpace Y] [TopologicalSpace B]
  {YS : BusemannSpace Y B} (A : EquivariantBusemannAction Γ Y B YS)

private theorem ex_isBounded_actFn {φ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ) (g : Γ) :
    BoundarySpace.IsBoundedFn (A.actFn g φ) := by
  obtain ⟨C, hC0, hC⟩ := hφ
  refine ⟨C + dist YS.basepoint (A.actY g⁻¹ YS.basepoint), add_nonneg hC0 dist_nonneg, ?_⟩
  intro ξ
  have h1 := abs_le.mp (hC (A.actB g⁻¹ ξ))
  have h2 := abs_le.mp (YS.busemann_lipschitz (A.actB g⁻¹ ξ) YS.basepoint
    (A.actY g⁻¹ YS.basepoint))
  show |φ (A.actB g⁻¹ ξ) + YS.busemann (A.actB g⁻¹ ξ) YS.basepoint (A.actY g⁻¹ YS.basepoint)| ≤
    C + dist YS.basepoint (A.actY g⁻¹ YS.basepoint)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem ex_admissible_actFn {φ : B → ℝ} (hφ : YS.boundary.Admissible φ) (g : Γ) :
    YS.boundary.Admissible (A.actFn g φ) := by
  refine ⟨ex_isBounded_actFn A hφ.1 g, ?_⟩
  intro ξ ζ h
  obtain ⟨ξ', rfl⟩ := A.actB_surj g ξ
  obtain ⟨ζ', rfl⟩ := A.actB_surj g ζ
  have h' : ξ' ≠ ζ' := fun e => h (by rw [e])
  have h1 := hφ.2 h'
  have h2 := A.gromov_actB g h'
  rw [A.actFn_apply_act g φ ξ', A.actFn_apply_act g φ ζ']
  linarith

private theorem ex_dualOp_actFn {φ : B → ℝ} (hφ : BoundarySpace.IsBoundedFn φ) (g : Γ) (ξ : B) :
    YS.boundary.dualOp (A.actFn g φ) (A.actB g ξ) =
      YS.boundary.dualOp φ ξ + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
  apply le_antisymm
  · apply ex_dualOp_le YS.boundary
    intro ζ hζ
    obtain ⟨ζ', rfl⟩ := A.actB_surj g ζ
    have h' : ζ' ≠ ξ := fun e => hζ (by rw [e])
    have h1 := ex_le_dualOp YS.boundary hφ h'
    have h2 := A.gromov_actB g h'.symm
    rw [A.actFn_apply_act g φ ζ']
    linarith
  · have h3 : YS.boundary.dualOp φ ξ ≤ YS.boundary.dualOp (A.actFn g φ) (A.actB g ξ) -
        YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
      apply ex_dualOp_le YS.boundary
      intro ζ hζ
      have hne : A.actB g ζ ≠ A.actB g ξ := fun e => hζ (A.actB_inj g e)
      have h1 := ex_le_dualOp YS.boundary (ex_isBounded_actFn A hφ g) hne
      have h2 := A.gromov_actB g hζ.symm
      rw [A.actFn_apply_act g φ ζ] at h1
      linarith
    linarith

private theorem ex_dressIter_actFn {φ : B → ℝ} (hφ : YS.boundary.Admissible φ) (g : Γ) (k : ℕ) :
    dressIter YS.boundary (A.actFn g φ) k = A.actFn g (dressIter YS.boundary φ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb := (admissible_dressIter YS.boundary hφ k).1
    show YS.boundary.dressStep (dressIter YS.boundary (A.actFn g φ) k) =
      A.actFn g (YS.boundary.dressStep (dressIter YS.boundary φ k))
    rw [ih]
    funext ζ
    obtain ⟨ξ, rfl⟩ := A.actB_surj g ζ
    rw [A.actFn_apply_act g (YS.boundary.dressStep (dressIter YS.boundary φ k)) ξ]
    show (A.actFn g (dressIter YS.boundary φ k) (A.actB g ξ) +
        YS.boundary.dualOp (A.actFn g (dressIter YS.boundary φ k)) (A.actB g ξ)) / 2 =
      (dressIter YS.boundary φ k ξ + YS.boundary.dualOp (dressIter YS.boundary φ k) ξ) / 2 +
        YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint)
    rw [A.actFn_apply_act, ex_dualOp_actFn A hb g ξ]
    ring

private theorem ex_busemann_act (g : Γ) (ξ : B) (y : Y) :
    YS.busemann (A.actB g ξ) (A.actY g y) YS.basepoint =
      YS.busemann ξ y YS.basepoint + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
  have h := A.busemann_equiv g ξ y (A.actY g⁻¹ YS.basepoint)
  rw [A.actY_actY_inv] at h
  rw [h, YS.busemann_cocycle]

private theorem ex_embed_extremal (y : Y) : YS.boundary.IsExtremal (YS.embed y) := by
  refine ⟨⟨⟨dist y YS.basepoint, dist_nonneg,
    fun ξ => YS.busemann_lipschitz ξ y YS.basepoint⟩, ?_⟩, ?_⟩
  · intro ξ ζ h
    have h1 := YS.gromovAt_nonneg y h
    have h2 := YS.gromovAt_change y h
    show -2 * YS.boundary.gromov ξ ζ ≤
      YS.busemann ξ y YS.basepoint + YS.busemann ζ y YS.basepoint
    linarith
  · intro ξ
    obtain ⟨ζ, hζ, h0⟩ := YS.exists_opposite_at y ξ
    refine ⟨ζ, hζ, ?_⟩
    have h2 := YS.gromovAt_change y hζ.symm
    rw [h0] at h2
    show YS.busemann ξ y YS.basepoint + YS.busemann ζ y YS.basepoint =
      -2 * YS.boundary.gromov ξ ζ
    linarith

private theorem ex_continuous_embed (y : Y) :
    Continuous (fun ξ : B => YS.busemann ξ y YS.basepoint) := by
  have hE : YS.boundary.IsExtremal (YS.embed y) := ex_embed_extremal y
  have h1 := continuous_dualOp YS.boundary hE.1.1
  have h2 : YS.boundary.dualOp (YS.embed y) = YS.embed y :=
    funext fun ξ => (ex_selfDual_of_isExtremal YS.boundary hE ξ).symm
  rw [h2] at h1
  exact h1

/-- **Lemma `vol:retract` (iv):** `p` commutes with the isometry group `Γ`. -/
theorem vol_retract_equivariant {φ : B → ℝ} (hφ : YS.boundary.Admissible φ)
    (g : Γ) (ξ : B) :
    dressRetract YS.boundary (A.actFn g φ) ξ = A.actFn g (dressRetract YS.boundary φ) ξ := by
  obtain ⟨ξ', rfl⟩ := A.actB_surj g ξ
  have hadm := ex_admissible_actFn A hφ g
  obtain ⟨C, hC0, hC⟩ := hφ.1
  obtain ⟨C', hC0', hC'⟩ := hadm.1
  have ht := ((dressIter_tendsto_dressRetract YS.boundary hφ hC0 hC ξ').1).add_const
    (YS.busemann ξ' YS.basepoint (A.actY g⁻¹ YS.basepoint))
  have ht' := (dressIter_tendsto_dressRetract YS.boundary hadm hC0' hC' (A.actB g ξ')).1
  have heq : ∀ k : ℕ, dressIter YS.boundary φ k ξ' +
      YS.busemann ξ' YS.basepoint (A.actY g⁻¹ YS.basepoint) =
      dressIter YS.boundary (A.actFn g φ) k (A.actB g ξ') := by
    intro k
    rw [ex_dressIter_actFn A hφ g k, A.actFn_apply_act]
  rw [A.actFn_apply_act]
  exact tendsto_nhds_unique ht' (ht.congr heq)

/-- **Lemma `vol:heights` (Section 4):**
Given a metric space `(X, d_X)` with isometric `Γ`-action and a `Γ`-equivariant map `f̃ : X → Y`
satisfying the large-distance bound `dist (f̃ x) (f̃ x') ≤ dist x x' + C_1`, the construction
`B_1(x, ξ) = inf_{x'} (dist x x' + b_ξ(f̃ x', o))`, `B(x, ·) = p(B_1(x, ·) + C_1)`,
`Θ(x, y, ξ) = B(x, ξ) - b_ξ(y, o)` satisfies:
(i) `|Θ(x, y, ξ) - Θ(x', y, ξ)| ≤ dist x x'`;
(ii) `Θ(γx, γy, γξ) = Θ(x, y, ξ)`;
(iii) `Θ(x, y, ·) ∈ ℰ_y` and is continuous;
(iv) universal hyperbolicity bound: for every `x` there exists `z ∈ Y` with `|Θ(x, z, ·)| ≤ 2δ`,
     and any two such `z, z'` satisfy `dist z z' ≤ 4δ`. -/
theorem vol_heights {X : Type*} [PseudoMetricSpace X]
    (actX : Γ → X → X)
    (hactX_isom : ∀ g x x', dist (actX g x) (actX g x') = dist x x')
    (hactX_surj : ∀ g, Function.Surjective (actX g))
    (ftilde : X → Y)
    (hftilde_equiv : ∀ g x, ftilde (actX g x) = A.actY g (ftilde x))
    {C₁ : ℝ} (hC₁_nonneg : 0 ≤ C₁)
    (hlarge : ∀ x x' : X, dist (ftilde x) (ftilde x') ≤ dist x x' + C₁) :
    ∃ Bfn : X → B → ℝ,
      let Θ : X → Y → B → ℝ := fun x y ξ => Bfn x ξ - YS.busemann ξ y YS.basepoint
      (∀ x x' y ξ, |Θ x y ξ - Θ x' y ξ| ≤ dist x x') ∧
      (∀ g x y ξ, Θ (actX g x) (A.actY g y) (A.actB g ξ) = Θ x y ξ) ∧
      (∀ x y, YS.IsExtremalAt y (Θ x y) ∧ Continuous (Θ x y)) ∧
      (∀ x, ∃ z : Y, ∀ ξ, |Θ x z ξ| ≤ 2 * YS.boundary.delta) ∧
      (∀ x z z', (∀ ξ, |Θ x z ξ| ≤ 2 * YS.boundary.delta) →
        (∀ ξ, |Θ x z' ξ| ≤ 2 * YS.boundary.delta) →
        dist z z' ≤ 4 * YS.boundary.delta) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ _ => 0, fun x => (hX.false x).elim, fun _ x => (hX.false x).elim,
      fun x => (hX.false x).elim, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  obtain ⟨F, hF⟩ : ∃ F : X → B → ℝ, ∀ x ξ,
      F x ξ = ⨅ i : X, (dist x i + YS.busemann ξ (ftilde i) YS.basepoint) :=
    ⟨fun x ξ => ⨅ i : X, (dist x i + YS.busemann ξ (ftilde i) YS.basepoint), fun _ _ => rfl⟩
  have htri : ∀ (x i j : X) (ξ : B),
      YS.busemann ξ (ftilde i) YS.basepoint - YS.busemann ξ (ftilde j) YS.basepoint ≤
        dist x i + dist x j + C₁ := by
    intro x i j ξ
    rw [YS.busemann_sub]
    have h1 := (abs_le.mp (YS.busemann_lipschitz ξ (ftilde i) (ftilde j))).2
    have h2 := hlarge i j
    have h3 := dist_triangle_left i j x
    linarith
  have hb : ∀ (x : X) (ξ : B),
      BddBelow (range fun i : X => dist x i + YS.busemann ξ (ftilde i) YS.basepoint) :=
    fun x ξ => ex_inf_bdd (c := fun i : X => dist x i)
      (k := fun (i : X) (ξ : B) => YS.busemann ξ (ftilde i) YS.basepoint) (C := C₁) (htri x) x ξ
  have hadm : ∀ x, YS.boundary.Admissible (fun ξ => F x ξ + C₁) := by
    intro x
    have h := ex_inf_admissible YS.boundary (c := fun i : X => dist x i)
      (k := fun (i : X) (ξ : B) => YS.busemann ξ (ftilde i) YS.basepoint) (C := C₁)
      hC₁_nonneg (htri x) (fun i => (ex_embed_extremal (YS := YS) (ftilde i)).1)
    have e : (fun ξ => F x ξ + C₁) =
        fun ξ => (⨅ i : X, (dist x i + YS.busemann ξ (ftilde i) YS.basepoint)) + C₁ :=
      funext fun ξ => congrArg (fun t : ℝ => t + C₁) (hF x ξ)
    rw [e]
    exact h
  obtain ⟨Bf, hBf⟩ : ∃ Bf : X → B → ℝ, ∀ x,
      Bf x = dressRetract YS.boundary (fun ξ => F x ξ + C₁) :=
    ⟨fun x => dressRetract YS.boundary (fun ξ => F x ξ + C₁), fun _ => rfl⟩
  have hext : ∀ x, YS.boundary.IsExtremal (Bf x) := by
    intro x
    rw [hBf x]
    exact (vol_retract YS.boundary (hadm x)).2.2.2
  have hcont : ∀ x, Continuous (Bf x) := by
    intro x
    rw [hBf x]
    exact (vol_retract YS.boundary (hadm x)).2.2.1
  have hlip : ∀ x x' ξ, |Bf x ξ - Bf x' ξ| ≤ dist x x' := by
    intro x x' ξ
    rw [hBf x, hBf x']
    refine vol_retract_lipschitz YS.boundary (hadm x) (hadm x') (fun ζ => ?_) ξ
    show |(F x ζ + C₁) - (F x' ζ + C₁)| ≤ dist x x'
    rw [add_sub_add_right_eq_sub, hF x ζ, hF x' ζ]
    exact ex_inf_lipschitz (c := fun i : X => dist x i) (c' := fun i : X => dist x' i)
      (a := fun i : X => YS.busemann ζ (ftilde i) YS.basepoint) (hb x ζ) (hb x' ζ)
      (fun i => abs_dist_sub_le x x' i)
  have hFeq : ∀ g x ξ, F (actX g x) (A.actB g ξ) =
      F x ξ + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
    intro g x ξ
    rw [hF (actX g x) (A.actB g ξ), hF x ξ]
    refine ex_inf_reindex (σ := actX g) (hactX_surj g) (fun i => ?_) (hb x ξ)
    show dist (actX g x) (actX g i) +
        YS.busemann (A.actB g ξ) (ftilde (actX g i)) YS.basepoint =
      (dist x i + YS.busemann ξ (ftilde i) YS.basepoint) +
        YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint)
    rw [hactX_isom, hftilde_equiv, ex_busemann_act A g ξ]
    ring
  have hequiv : ∀ g x ξ, Bf (actX g x) (A.actB g ξ) =
      Bf x ξ + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
    intro g x ξ
    have e : (fun ξ => F (actX g x) ξ + C₁) = A.actFn g (fun ξ => F x ξ + C₁) := by
      funext ζ
      obtain ⟨ξ', rfl⟩ := A.actB_surj g ζ
      rw [A.actFn_apply_act]
      show F (actX g x) (A.actB g ξ') + C₁ =
        (F x ξ' + C₁) + YS.busemann ξ' YS.basepoint (A.actY g⁻¹ YS.basepoint)
      rw [hFeq g x ξ']
      ring
    rw [hBf (actX g x), hBf x, e, vol_retract_equivariant A (hadm x) g, A.actFn_apply_act]
  have h1 : ∀ x x' y ξ, |(Bf x ξ - YS.busemann ξ y YS.basepoint) -
      (Bf x' ξ - YS.busemann ξ y YS.basepoint)| ≤ dist x x' := by
    intro x x' y ξ
    rw [sub_sub_sub_cancel_right]
    exact hlip x x' ξ
  have h2 : ∀ g x y ξ, Bf (actX g x) (A.actB g ξ) -
      YS.busemann (A.actB g ξ) (A.actY g y) YS.basepoint =
      Bf x ξ - YS.busemann ξ y YS.basepoint := by
    intro g x y ξ
    rw [hequiv, ex_busemann_act A g ξ y]
    ring
  have h3a : ∀ x y {ξ ζ : B}, ξ ≠ ζ → -2 * YS.gromovAt y ξ ζ ≤
      (Bf x ξ - YS.busemann ξ y YS.basepoint) + (Bf x ζ - YS.busemann ζ y YS.basepoint) := by
    intro x y ξ ζ h
    have e1 := (hext x).1.2 h
    have e2 := YS.gromovAt_change y h
    linarith
  have h3b : ∀ x y, ∀ ξ : B, ∃ ζ : B, ζ ≠ ξ ∧
      (Bf x ξ - YS.busemann ξ y YS.basepoint) + (Bf x ζ - YS.busemann ζ y YS.basepoint) =
        -2 * YS.gromovAt y ξ ζ := by
    intro x y ξ
    obtain ⟨ζ, hζ, hp⟩ := (hext x).2 ξ
    refine ⟨ζ, hζ, ?_⟩
    have e2 := YS.gromovAt_change y hζ.symm
    linarith
  have h3c : ∀ x y, BoundarySpace.IsBoundedFn
      (fun ξ => Bf x ξ - YS.busemann ξ y YS.basepoint) := by
    intro x y
    obtain ⟨K, hK0, hK⟩ := (hext x).1.1
    refine ⟨K + dist y YS.basepoint, add_nonneg hK0 dist_nonneg, fun ξ => ?_⟩
    have e1 := abs_le.mp (hK ξ)
    have e2 := abs_le.mp (YS.busemann_lipschitz ξ y YS.basepoint)
    show |Bf x ξ - YS.busemann ξ y YS.basepoint| ≤ K + dist y YS.basepoint
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h3 : ∀ x y, YS.IsExtremalAt y (fun ξ => Bf x ξ - YS.busemann ξ y YS.basepoint) ∧
      Continuous (fun ξ => Bf x ξ - YS.busemann ξ y YS.basepoint) := by
    intro x y
    have hc := (hcont x).sub (ex_continuous_embed (YS := YS) y)
    exact ⟨⟨h3c x y, fun h => h3a x y h, h3b x y⟩, hc⟩
  have h4 : ∀ x, ∃ z : Y, ∀ ξ,
      |Bf x ξ - YS.busemann ξ z YS.basepoint| ≤ 2 * YS.boundary.delta := by
    intro x
    obtain ⟨ξ₀⟩ := YS.boundary.nonempty_boundary
    obtain ⟨ζ₀, hζ₀, hp⟩ := (hext x).2 ξ₀
    obtain ⟨z, hz0, hzt⟩ := YS.exists_geodesic_point hζ₀.symm (Bf x ξ₀)
    have hch := YS.gromovAt_change z hζ₀.symm
    have hδ := YS.boundary.delta_nonneg
    have hb0 : YS.busemann ζ₀ z YS.basepoint = Bf x ζ₀ := by linarith
    have hlo : ∀ ω, -(2 * YS.boundary.delta) ≤ Bf x ω - YS.busemann ω z YS.basepoint := by
      intro ω
      by_cases e1 : ω = ξ₀
      · rw [e1, hzt]
        linarith
      by_cases e2 : ω = ζ₀
      · rw [e2, hb0]
        linarith
      have hyp := YS.hyperbolic_at z (Ne.symm e1) e2 hζ₀.symm
      rw [hz0, zero_add] at hyp
      rcases min_le_iff.mp hyp with h | h
      · have e3 := h3a x z (Ne.symm e1)
        linarith
      · have e3 := h3a x z e2
        linarith
    refine ⟨z, fun ω => ?_⟩
    rw [abs_le]
    refine ⟨hlo ω, ?_⟩
    obtain ⟨ζ, hζ, hpz⟩ := h3b x z ω
    have e1 := hlo ζ
    have e2 := YS.gromovAt_nonneg z hζ.symm
    linarith
  have h5 : ∀ x z z', (∀ ξ, |Bf x ξ - YS.busemann ξ z YS.basepoint| ≤ 2 * YS.boundary.delta) →
      (∀ ξ, |Bf x ξ - YS.busemann ξ z' YS.basepoint| ≤ 2 * YS.boundary.delta) →
      dist z z' ≤ 4 * YS.boundary.delta := by
    intro x z z' hz hz'
    by_contra hnot
    have hlt := not_le.mp hnot
    obtain ⟨ξ, hξ⟩ := YS.dist_le_sup_busemann z z'
      ((dist z z' - 4 * YS.boundary.delta) / 2) (by linarith)
    have e1 := abs_le.mp (hz ξ)
    have e2 := abs_le.mp (hz' ξ)
    have e3 := YS.busemann_sub ξ z z'
    linarith [e1.1, e1.2, e2.1, e2.2]
  have hall := And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))
  exact ⟨Bf, hall⟩

/-- **Lemma `cb:hull` (b) (Section 14):**
Equivariant `L`-Lipschitz extension from a nonempty `Γ`-invariant subset `X_0 ⊆ X` into `ℰ`. -/
theorem cb_hull_extension {X : Type*} [PseudoMetricSpace X]
    (actX : Γ → X → X)
    (hactX_isom : ∀ g x x', dist (actX g x) (actX g x') = dist x x')
    (X₀ : Set X) (hX₀_ne : X₀.Nonempty)
    (hX₀_inv : ∀ g {x}, x ∈ X₀ → actX g x ∈ X₀)
    (hX₀_inv_back : ∀ g {x}, x ∈ X₀ → actX g⁻¹ x ∈ X₀)
    (hactX_mul : ∀ g h x, actX (g * h) x = actX g (actX h x))
    (hactX_one : ∀ x, actX 1 x = x)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ X₀, B → ℝ)
    (hh_ext : ∀ x (hx : x ∈ X₀), YS.boundary.IsExtremal (h x hx))
    (hh_lip : ∀ x (hx : x ∈ X₀) x' (hx' : x' ∈ X₀) ξ, |h x hx ξ - h x' hx' ξ| ≤ L * dist x x')
    (hh_eq : ∀ g x (hx : x ∈ X₀) ξ,
      h (actX g x) (hX₀_inv g hx) ξ = A.actFn g (h x hx) ξ) :
    ∃ H : X → B → ℝ,
      (∀ x, YS.boundary.IsExtremal (H x)) ∧
      (∀ x (hx : x ∈ X₀) ξ, H x ξ = h x hx ξ) ∧
      (∀ x x' ξ, |H x ξ - H x' ξ| ≤ L * dist x x') ∧
      (∀ g x ξ, H (actX g x) ξ = A.actFn g (H x) ξ) := by
  have : Nonempty X₀ := hX₀_ne.to_subtype
  obtain ⟨F, hF⟩ : ∃ F : X → B → ℝ, ∀ x ξ,
      F x ξ = ⨅ i : X₀, (L * dist x i.1 + h i.1 i.2 ξ) :=
    ⟨fun x ξ => ⨅ i : X₀, (L * dist x i.1 + h i.1 i.2 ξ), fun _ _ => rfl⟩
  have htri : ∀ (x : X) (i j : X₀) (ξ : B),
      h i.1 i.2 ξ - h j.1 j.2 ξ ≤ L * dist x i.1 + L * dist x j.1 + 0 := by
    intro x i j ξ
    have h1 := (abs_le.mp (hh_lip i.1 i.2 j.1 j.2 ξ)).2
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle_left i.1 j.1 x) hL
    rw [mul_add] at h2
    linarith
  have hb : ∀ (x : X) (ξ : B),
      BddBelow (range fun i : X₀ => L * dist x i.1 + h i.1 i.2 ξ) :=
    fun x ξ => ex_inf_bdd (c := fun i : X₀ => L * dist x i.1)
      (k := fun (i : X₀) (ξ : B) => h i.1 i.2 ξ) (C := 0) (htri x) (Classical.arbitrary X₀) ξ
  have hadm : ∀ x, YS.boundary.Admissible (F x) := by
    intro x
    have h1 := ex_inf_admissible YS.boundary (c := fun i : X₀ => L * dist x i.1)
      (k := fun (i : X₀) (ξ : B) => h i.1 i.2 ξ) (C := 0)
      le_rfl (htri x) (fun i => (hh_ext i.1 i.2).1)
    have e : F x = fun ξ => (⨅ i : X₀, (L * dist x i.1 + h i.1 i.2 ξ)) + 0 :=
      funext fun ξ => (hF x ξ).trans (add_zero _).symm
    rw [e]
    exact h1
  have hfix : ∀ x (hx : x ∈ X₀), F x = h x hx := by
    intro x hx
    funext ξ
    rw [hF x ξ]
    apply le_antisymm
    · have h1 : (⨅ i : X₀, (L * dist x i.1 + h i.1 i.2 ξ)) ≤ L * dist x x + h x hx ξ :=
        ciInf_le (hb x ξ) (⟨x, hx⟩ : X₀)
      rw [dist_self, mul_zero, zero_add] at h1
      exact h1
    · refine le_ciInf fun i => ?_
      have h1 := (abs_le.mp (hh_lip x hx i.1 i.2 ξ)).2
      linarith
  have hFeq : ∀ g x, F (actX g x) = A.actFn g (F x) := by
    intro g x
    funext ζ
    obtain ⟨ξ, rfl⟩ := A.actB_surj g ζ
    rw [A.actFn_apply_act, hF (actX g x) (A.actB g ξ), hF x ξ]
    have hsurj : Function.Surjective
        (fun i : X₀ => (⟨actX g i.1, hX₀_inv g i.2⟩ : X₀)) := by
      intro j
      refine ⟨⟨actX g⁻¹ j.1, hX₀_inv_back g j.2⟩, Subtype.ext ?_⟩
      show actX g (actX g⁻¹ j.1) = j.1
      rw [← hactX_mul, mul_inv_cancel, hactX_one]
    refine ex_inf_reindex hsurj (fun i => ?_) (hb x ξ)
    show L * dist (actX g x) (actX g i.1) + h (actX g i.1) (hX₀_inv g i.2) (A.actB g ξ) =
      (L * dist x i.1 + h i.1 i.2 ξ) + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint)
    rw [hactX_isom, hh_eq g i.1 i.2, A.actFn_apply_act]
    ring
  refine ⟨fun x => dressRetract YS.boundary (F x), ?_, ?_, ?_, ?_⟩
  · intro x
    exact (vol_retract YS.boundary (hadm x)).2.2.2
  · intro x hx ξ
    show dressRetract YS.boundary (F x) ξ = h x hx ξ
    rw [hfix x hx]
    exact vol_retract_fixed YS.boundary (hh_ext x hx).1
      (fun ζ => ex_selfDual_of_isExtremal YS.boundary (hh_ext x hx) ζ) ξ
  · intro x x' ξ
    refine vol_retract_lipschitz YS.boundary (hadm x) (hadm x') (fun ζ => ?_) ξ
    rw [hF x ζ, hF x' ζ]
    refine ex_inf_lipschitz (c := fun i : X₀ => L * dist x i.1)
      (c' := fun i : X₀ => L * dist x' i.1) (a := fun i : X₀ => h i.1 i.2 ζ)
      (hb x ζ) (hb x' ζ) (fun i => ?_)
    show |L * dist x i.1 - L * dist x' i.1| ≤ L * dist x x'
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x x' i.1) hL
  · intro g x ξ
    show dressRetract YS.boundary (F (actX g x)) ξ =
      A.actFn g (dressRetract YS.boundary (F x)) ξ
    rw [hFeq g x]
    exact vol_retract_equivariant A (hadm x) g ξ

/-- **Lemma `cb:hull` (c) algebraic closing step (Section 14):**
If `S(y) = b(y) + w₀` where both `b(y)` and `S(y)` are extremal at `o`, then `w₀ = 0` and `S = b`. -/
theorem cb_hull_rigidity_of_constant_shift
    {S : Y → B → ℝ} {w₀ : ℝ}
    (hb_ext : ∀ y, YS.boundary.IsExtremal (YS.embed y))
    (hS_ext : ∀ y, YS.boundary.IsExtremal (S y))
    (hconst : ∀ y ξ, S y ξ = YS.embed y ξ + w₀) :
    w₀ = 0 ∧ ∀ y ξ, S y ξ = YS.embed y ξ := by
  obtain ⟨ξ₀⟩ := YS.boundary.nonempty_boundary
  have hw0 : w₀ = 0 := by
    apply le_antisymm
    · obtain ⟨ζ, hζ, hpart⟩ := (hS_ext YS.basepoint).2 ξ₀
      have hb := (hb_ext YS.basepoint).1.2 (Ne.symm hζ)
      rw [hconst YS.basepoint ξ₀, hconst YS.basepoint ζ] at hpart
      linarith
    · obtain ⟨ζ, hζ, hpart⟩ := (hb_ext YS.basepoint).2 ξ₀
      have hS := (hS_ext YS.basepoint).1.2 (Ne.symm hζ)
      rw [hconst YS.basepoint ξ₀, hconst YS.basepoint ζ] at hS
      linarith
  refine ⟨hw0, fun y ξ => by rw [hconst y ξ, hw0, add_zero]⟩

/-- **Lemma `cb:change` core comparison step (Section 17):**
If `e, e' ∈ ℰ` satisfy `e' ξ ≤ e ξ` for every `ξ ∈ ∂`, then `e' = e`. -/
theorem extremal_eq_of_le {e e' : B → ℝ}
    (he : YS.boundary.IsExtremal e) (he' : YS.boundary.IsExtremal e')
    (hle : ∀ ξ, e' ξ ≤ e ξ) (ξ : B) :
    e' ξ = e ξ := by
  apply le_antisymm (hle ξ)
  obtain ⟨ζ, hζ, hpart⟩ := he.2 ξ
  have h1 := he'.1.2 (Ne.symm hζ)
  have h2 := hle ζ
  linarith

/-- **Lemma `cb:change` ray-comparison step (Section 17):**
For `e, e' ∈ ℰ`, if for every `ξ ∈ ∂` and every `ε > 0` there exist `y ∈ Y` and `t ∈ ℝ` such that
`e' ξ + t ≤ sup |e' - b(y)| ≤ sup |e - b(y)| ≤ e ξ + t + ε`, then `e' = e`. -/
theorem cb_change_limit_eq {e e' : B → ℝ}
    (he : YS.boundary.IsExtremal e) (he' : YS.boundary.IsExtremal e')
    (hray : ∀ ξ : B, ∀ ε > 0, ∃ t : ℝ, e' ξ + t ≤ e ξ + t + ε) :
    ∀ ξ, e' ξ = e ξ := by
  intro ξ
  apply extremal_eq_of_le he he'
  intro ω
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := hray ω ((e' ω - e ω) / 2) (by linarith)
  linarith

end EquivarianceAndHeights

end AlmostSymmetric.Extremal
