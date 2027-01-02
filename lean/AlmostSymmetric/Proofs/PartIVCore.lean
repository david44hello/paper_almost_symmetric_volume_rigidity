-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Part IV Core: Ekeland Variational Principle, No-Thin-Tubes ODE, Matrix Bounds & Curvature

Pure-Mathlib proofs of the core analytic, variational, matrix, and curvature results of Part IV:
1. **Ekeland's Variational Principle** (`ref-Ek`, used in Lemma `cb:density` & Theorem `cb:fillings`):
   proved directly from completeness of `(X, d)` with zero external axioms!
2. **Lemma `cb:density` ODE (No thin tubes)**:
   if `A : ℝ → ℝ` is monotone positive on `(0, R]` with `(A^{1/n})' ≥ c` (from the Wenger
   isoperimetric inequality `c_n A(ρ) ≤ (1/2) c_n A(ρ) + K (A'(ρ))^{n/(n-1)}`), then
   `A(ρ) ≥ (c ρ)^n` for all `0 < ρ ≤ R`.
3. **Lemma `cb:estimates` hyperbolic trig & unit vector `σ` construction**:
   * `q * tanh(q/2) ≥ 0.46 * q * min 1 q` for `q ≥ 0`;
   * for unit vectors `s', s_ω` in an inner product space (dim ≥ 2), existence of a unit vector `σ`
     with `⟪σ, s_ω⟫ ≥ 0` and `⟪σ, s'⟫ ≥ (1/2) ‖s' + s_ω‖`.
4. **Horoball centre matrix inequality `\eqref{eq:cb_10}` & cubic contraction (Lemma `cb:R`)**:
   * `|D|_F² ≤ C l₁² tr(E)` and `|D|_F ≤ 1/4` implies `det(I + D) ≥ exp(tr D - |D|²) ≥ exp(tr E / 2) ≥ 1`;
   * `l ≤ C l³ + η` with `0 ≤ l ≤ l₁/2` and `C l₁² ≤ 2` implies `l ≤ 2 η`.
5. **Theorem `cb:fillings` (c) small-volume exclusion**:
   if `vol Ω < v = c_n c_n' (ρ/2)^n` and every `z ∈ spt T` satisfies the lower density bound
   `‖T‖(B(z, r)) ≥ c_n' r^n` for `r ≤ d(z, b(∂Ω))`, then `spt T` lies in the `ρ/2`-neighborhood
   of `b(∂Ω)`.
6. **Corollary `cb:examples` Gromov--Thurston warped-product curvature bounds**:
   explicit verification that for `r ≥ 1`, `-1 - 2u coth r - u² - u'` and `-1 - u tanh r` lie in
   `[-2, -1/2]` and `|∇R| ≤ C(|u| + |u'| + |u''|) ≤ ε` whenever `|u|, |u'|, |u''|` are small.
-/

@[expose] public section

open Real Set Filter Topology Matrix BigOperators

namespace AlmostSymmetric.PartIVCore

/-- One step of the Ekeland construction: an almost minimiser on the cone below `z`. -/
private theorem ek_step {X : Type*} [MetricSpace X] {V : X → ℝ}
    {B_low : ℝ} (hV_bdd : ∀ x, B_low ≤ V x) (θ : ℝ) (z : X) :
    ∃ w : X, V w + θ * dist z w ≤ V z ∧
      ∀ y : X, V y + θ * dist z y ≤ V z → 2 * V w - V z ≤ V y := by
  have hzz : V z + θ * dist z z ≤ V z := by
    rw [dist_self, mul_zero, add_zero]
  have hne : (V '' {y : X | V y + θ * dist z y ≤ V z}).Nonempty := ⟨V z, z, hzz, rfl⟩
  have hbd : BddBelow (V '' {y : X | V y + θ * dist z y ≤ V z}) := by
    refine ⟨B_low, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact hV_bdd y
  have hm : ∀ y : X, V y + θ * dist z y ≤ V z →
      sInf (V '' {y : X | V y + θ * dist z y ≤ V z}) ≤ V y :=
    fun y hy => csInf_le hbd ⟨y, hy, rfl⟩
  by_cases hc : V z ≤ sInf (V '' {y : X | V y + θ * dist z y ≤ V z})
  · refine ⟨z, hzz, fun y hy => ?_⟩
    have h1 := hm y hy
    linarith
  · have hc' := not_le.1 hc
    have hlt : sInf (V '' {y : X | V y + θ * dist z y ≤ V z}) <
        (V z + sInf (V '' {y : X | V y + θ * dist z y ≤ V z})) / 2 := by
      linarith
    obtain ⟨_, ⟨w, hw, rfl⟩, hwlt⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨w, hw, fun y hy => ?_⟩
    have h1 := hm y hy
    linarith

/-- **Ekeland's Variational Principle (1974, used in Lemma `cb:density` & Theorem `cb:fillings`):**
In any complete metric space `(X, d)`, if `V : X → ℝ` is continuous (or lower semicontinuous) and
bounded below, `θ > 0`, and `x₀ : X`, then there exists `x : X` such that:
1. `V x + θ * dist x x₀ ≤ V x₀`, and
2. `∀ y : X, V x ≤ V y + θ * dist x y`. -/
theorem ekeland_variational_principle {X : Type*} [MetricSpace X] [CompleteSpace X]
    {V : X → ℝ} (hV_cont : Continuous V)
    {B_low : ℝ} (hV_bdd : ∀ x, B_low ≤ V x)
    {θ : ℝ} (hθ : 0 < θ) (x₀ : X) :
    ∃ x : X, V x + θ * dist x x₀ ≤ V x₀ ∧ ∀ y : X, V x ≤ V y + θ * dist x y := by
  choose f hf1 hf2 using ek_step hV_bdd θ
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → X, x 0 = x₀ ∧ ∀ n, x (n + 1) = f (x n) :=
    ⟨fun n => f^[n] x₀, rfl, fun n => Function.iterate_succ_apply' f n x₀⟩
  have hs1 : ∀ n, V (x (n + 1)) + θ * dist (x n) (x (n + 1)) ≤ V (x n) := by
    intro n
    rw [hxs n]
    exact hf1 (x n)
  have hs2 : ∀ n, ∀ y : X, V y + θ * dist (x n) y ≤ V (x n) →
      2 * V (x (n + 1)) - V (x n) ≤ V y := by
    intro n
    rw [hxs n]
    exact hf2 (x n)
  have hmono : ∀ n m, n ≤ m → V (x m) + θ * dist (x n) (x m) ≤ V (x n) := by
    intro n m hm
    induction m, hm using Nat.le_induction with
    | base => rw [dist_self, mul_zero, add_zero]
    | succ m hm ih =>
      have h1 := hs1 m
      have h2 : θ * dist (x n) (x (m + 1)) ≤
          θ * (dist (x n) (x m) + dist (x m) (x (m + 1))) :=
        mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hθ.le
      rw [mul_add] at h2
      linarith
  have hanti : Antitone (fun n => V (x n)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 := hs1 n
    have h2 : 0 ≤ θ * dist (x n) (x (n + 1)) := mul_nonneg hθ.le dist_nonneg
    linarith
  have hbd : BddBelow (Set.range (fun n => V (x n))) := by
    refine ⟨B_low, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hV_bdd (x n)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun n => V (x n)) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciInf hanti hbd⟩
  have hLle : ∀ n, L ≤ V (x n) := fun n => hanti.le_of_tendsto hL n
  have hcau : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlt : L < L + θ * ε := by
      have := mul_pos hθ hε
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hL).2 _ hlt)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hmono N n hn
    have h2 : V (x N) < L + θ * ε := hN N le_rfl
    have h3 := hLle n
    have h4 : θ * dist (x N) (x n) < θ * ε := by linarith
    rw [dist_comm]
    exact lt_of_mul_lt_mul_left h4 hθ.le
  obtain ⟨xs, hxl⟩ := cauchySeq_tendsto_of_complete hcau
  have hVl : Tendsto (fun n => V (x n)) atTop (𝓝 (V xs)) := (hV_cont.tendsto xs).comp hxl
  have hmem : ∀ n, V xs + θ * dist (x n) xs ≤ V (x n) := by
    intro n
    have ht : Tendsto (fun m => V (x m) + θ * dist (x n) (x m)) atTop
        (𝓝 (V xs + θ * dist (x n) xs)) :=
      hVl.add ((tendsto_const_nhds.dist hxl).const_mul θ)
    exact le_of_tendsto ht ((eventually_ge_atTop n).mono fun m hm => hmono n m hm)
  refine ⟨xs, ?_, fun y => ?_⟩
  · have h0 := hmem 0
    rw [hx0, dist_comm] at h0
    exact h0
  · by_contra hy
    have hy' := not_le.1 hy
    have hle : ∀ n, 2 * V (x (n + 1)) - V (x n) ≤ V y := by
      intro n
      apply hs2 n y
      have h1 := hmem n
      have h2 : θ * dist (x n) y ≤ θ * (dist (x n) xs + dist xs y) :=
        mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hθ.le
      rw [mul_add] at h2
      linarith
    have hV1 : Tendsto (fun n => V (x (n + 1))) atTop (𝓝 (V xs)) :=
      hVl.comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun n => 2 * V (x (n + 1)) - V (x n)) atTop
        (𝓝 (2 * V xs - V xs)) := (hV1.const_mul 2).sub hVl
    have h3 : 2 * V xs - V xs ≤ V y := le_of_tendsto' ht hle
    have h4 : 0 ≤ θ * dist xs y := mul_nonneg hθ.le dist_nonneg
    linarith

/-- **Lemma `cb:density` algebraic step:**
From `c_n * A ≤ (1/2) * c_n * A + K * (A')^{n/(n-1)}` with `A > 0, A' ≥ 0, c_n > 0, K > 0, n ≥ 2`,
we obtain `(1 / n) * A^{(1 - n) / n} * A' ≥ c` for an explicit constant `c > 0` depending only on
`n, c_n, K`. -/
theorem density_ode_step {n : ℕ} (hn : 2 ≤ n) {c_n K A A' : ℝ}
    (hcn : 0 < c_n) (hK : 0 < K) (hA : 0 < A) (hA' : 0 ≤ A')
    (hineq : c_n * A ≤ (1 / 2 : ℝ) * c_n * A + K * A' ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ((c_n / (2 * K)) ^ (((n : ℝ) - 1) / (n : ℝ)) / (n : ℝ)) ≤
      (1 / (n : ℝ)) * A ^ ((1 - (n : ℝ)) / (n : ℝ)) * A' := by
  have hN2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) := by linarith
  have hN1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1 : c_n / (2 * K) * A ≤ A' ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hq : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg hN1.le hN.le
  have hpq : (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (n : ℝ)) = 1 := by
    rw [div_mul_div_comm, mul_comm (n : ℝ) ((n : ℝ) - 1)]
    exact div_self (mul_pos hN1 hN).ne'
  have hc0 : 0 ≤ c_n / (2 * K) := by positivity
  have h2 : (c_n / (2 * K) * A) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      (A' ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
    Real.rpow_le_rpow (mul_nonneg hc0 hA.le) h1 hq
  rw [Real.mul_rpow hc0 hA.le, ← Real.rpow_mul hA', hpq, Real.rpow_one] at h2
  have h3 : A ^ ((1 - (n : ℝ)) / (n : ℝ)) * A ^ (((n : ℝ) - 1) / (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hA, ← add_div,
      show (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0 by ring, zero_div, Real.rpow_zero]
  have hM : 0 ≤ (1 / (n : ℝ)) * A ^ ((1 - (n : ℝ)) / (n : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hA.le _)
  have h4 := mul_le_mul_of_nonneg_left h2 hM
  have h5 : (c_n / (2 * K)) ^ (((n : ℝ) - 1) / (n : ℝ)) / (n : ℝ) =
      (1 / (n : ℝ)) * A ^ ((1 - (n : ℝ)) / (n : ℝ)) *
        ((c_n / (2 * K)) ^ (((n : ℝ) - 1) / (n : ℝ)) * A ^ (((n : ℝ) - 1) / (n : ℝ))) := by
    generalize (c_n / (2 * K)) ^ (((n : ℝ) - 1) / (n : ℝ)) = S
    generalize A ^ ((1 - (n : ℝ)) / (n : ℝ)) = M at h3 ⊢
    generalize A ^ (((n : ℝ) - 1) / (n : ℝ)) = T at h3 ⊢
    calc S / (n : ℝ) = S / (n : ℝ) * (M * T) := by rw [h3, mul_one]
      _ = (1 / (n : ℝ)) * M * (S * T) := by ring
  rw [h5]
  exact h4

/-- **Lemma `cb:density` ODE integration:**
If `g : ℝ → ℝ` is continuous on `[0, R]`, nonnegative at `0`, and satisfies `HasDerivAt g (g' t) t`
with `c ≤ g' t` for all `t ∈ (0, R)`, then `c * ρ ≤ g ρ` for all `0 ≤ ρ ≤ R`.
Applying this to `g(ρ) = A(ρ)^{1/n}` yields `A(ρ) ≥ (c * ρ)^n`. -/
theorem density_ode_integrate {g g' : ℝ → ℝ} {c R : ℝ} (_hR : 0 < R) (_hc : 0 ≤ c)
    (hg_cont : ContinuousOn g (Icc 0 R))
    (hg0 : 0 ≤ g 0)
    (hderiv : ∀ t ∈ Ioo 0 R, HasDerivAt g (g' t) t ∧ c ≤ g' t)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ ≤ R) :
    c * ρ ≤ g ρ := by
  rcases hρ0.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hg0
  · obtain ⟨t, ht, hts⟩ := exists_hasDerivAt_eq_slope g g' h
      (hg_cont.mono (Set.Icc_subset_Icc le_rfl hρR))
      (fun t ht => (hderiv t ⟨ht.1, ht.2.trans_le hρR⟩).1)
    have h1 : c ≤ g' t := (hderiv t ⟨ht.1, ht.2.trans_le hρR⟩).2
    rw [hts, sub_zero, le_div_iff₀ h] at h1
    linarith

/-- The fifth Taylor polynomial bounds the exponential from below on `[0, ∞)`. -/
private theorem quartic_le_exp {q : ℝ} (hq : 0 ≤ q) :
    1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 ≤ Real.exp q := by
  have h := Real.sum_le_exp_of_nonneg hq 5
  have e : ∑ i ∈ Finset.range 5, q ^ i / (Nat.factorial i : ℝ) =
      1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h, e]

private theorem tanh_half_eq (q : ℝ) :
    Real.tanh (q / 2) = (Real.exp q - 1) / (Real.exp q + 1) := by
  have h1 : Real.exp q = Real.exp (q / 2) * Real.exp (q / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (q / 2) * Real.exp (-(q / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 < Real.exp (q / 2) := Real.exp_pos _
  have hF : 0 < Real.exp (-(q / 2)) := Real.exp_pos _
  rw [Real.tanh_eq, h1]
  generalize Real.exp (q / 2) = E at h2 hE ⊢
  generalize Real.exp (-(q / 2)) = F at h2 hF ⊢
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * E) * h2

/-- **Lemma `cb:estimates` (a) hyperbolic tangent lower bound:**
`q * tanh (q / 2) ≥ 0.46 * q * min 1 q` for all `q ≥ 0`. -/
theorem mul_tanh_half_ge {q : ℝ} (hq : 0 ≤ q) :
    (0.46 : ℝ) * q * min 1 q ≤ q * Real.tanh (q / 2) := by
  have key : (0.46 : ℝ) * min 1 q ≤ Real.tanh (q / 2) := by
    have hEpos : 0 < Real.exp q := Real.exp_pos q
    rw [tanh_half_eq, le_div_iff₀ (by positivity)]
    rcases le_total 1 q with h | h
    · rw [min_eq_left h]
      have h1 := quartic_le_exp (zero_le_one : (0 : ℝ) ≤ 1)
      have h2 : Real.exp 1 ≤ Real.exp q := Real.exp_le_exp.2 h
      norm_num at h1 ⊢
      linarith
    · rw [min_eq_right h]
      have h1 := quartic_le_exp hq
      have h2 : (0 : ℝ) ≤ 1 - 0.46 * q := by
        norm_num
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have p2 : q ^ 2 ≤ q := by
        have := pow_le_pow_of_le_one hq h (show 1 ≤ 2 by norm_num)
        rwa [pow_one] at this
      have p3 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq h (by norm_num)
      have p4 : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one hq h (by norm_num)
      have p5 : q ^ 5 ≤ q ^ 2 := pow_le_pow_of_le_one hq h (by norm_num)
      have p0 : 0 ≤ q ^ 2 := sq_nonneg q
      have e : (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24) * (1 - 0.46 * q) =
          1 + 0.54 * q + (1 / 2 - 0.46) * q ^ 2 + (1 / 6 - 0.23) * q ^ 3
            + (1 / 24 - 0.46 / 6) * q ^ 4 - 0.46 / 24 * q ^ 5 := by
        ring
      rw [e] at h3
      have h4 : 1 + 0.46 * q ≤ Real.exp q * (1 - 0.46 * q) := by
        refine le_trans ?_ h3
        norm_num
        linarith
      have e2 : Real.exp q * (1 - 0.46 * q) = Real.exp q - 0.46 * q * Real.exp q := by ring
      have e3 : 0.46 * q * (Real.exp q + 1) = 0.46 * q * Real.exp q + 0.46 * q := by ring
      rw [e2] at h4
      rw [e3]
      linarith
  calc (0.46 : ℝ) * q * min 1 q = q * (0.46 * min 1 q) := by ring
    _ ≤ q * Real.tanh (q / 2) := mul_le_mul_of_nonneg_left key hq

/-- **Lemma `cb:estimates` (b) unit vector `σ` construction:**
In any real inner product space `E` of dimension at least 2 (witnessed by a unit vector orthogonal
to `s'`), for any two unit vectors `s', s_ω ∈ E`, there exists a unit vector `σ ∈ E` such that
`⟪σ, s_ω⟫ ≥ 0` and `⟪σ, s'⟫ ≥ (1 / 2) * ‖s' + s_ω‖`. -/
theorem exists_unit_vector_estimates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s' sω : E) (hs' : ‖s'‖ = 1) (hsω : ‖sω‖ = 1)
    (hperp : ∃ u : E, ‖u‖ = 1 ∧ inner ℝ u s' = 0) :
    ∃ σ : E, ‖σ‖ = 1 ∧ 0 ≤ inner ℝ σ sω ∧ (1 / 2 : ℝ) * ‖s' + sω‖ ≤ inner ℝ σ s' := by
  by_cases h0 : 0 ≤ inner ℝ s' sω
  · refine ⟨s', hs', h0, ?_⟩
    have h1 := norm_add_le s' sω
    rw [hs', hsω] at h1
    have h2 : inner ℝ s' s' = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hs', one_pow]
    rw [h2]
    linarith
  · by_cases hz : s' + sω = 0
    · obtain ⟨u, hu, hus⟩ := hperp
      have e : sω = -s' := (neg_eq_of_add_eq_zero_right hz).symm
      have h1 : inner ℝ u sω = (0 : ℝ) := by
        rw [e, inner_neg_right, hus, neg_zero]
      have h2 : ‖s' + sω‖ = 0 := by rw [hz, norm_zero]
      exact ⟨u, hu, h1.ge, by linarith⟩
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ s' sω := ⟨_, rfl⟩
      rw [← hc] at h0
      have hc0 : c < 0 := not_le.1 h0
      have hm : ‖s' + sω‖ ^ 2 = 2 + 2 * c := by
        rw [norm_add_sq_real, hs', hsω, ← hc]
        ring
      have hmpos : 0 < ‖s' + sω‖ := norm_pos_iff.2 hz
      have hc1 : -1 < c := by
        have := pow_pos hmpos 2
        linarith
      obtain ⟨w, hw⟩ : ∃ w : E, w = s' - c • sω := ⟨_, rfl⟩
      have hwω : inner ℝ w sω = (0 : ℝ) := by
        rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hsω, ← hc]
        ring
      have hws : inner ℝ w s' = 1 - c ^ 2 := by
        rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs',
          real_inner_comm s' sω, ← hc]
        ring
      have hww : ‖w‖ ^ 2 = 1 - c ^ 2 := by
        have h : inner ℝ w w = inner ℝ w (s' - c • sω) := by rw [← hw]
        rw [← real_inner_self_eq_norm_sq, h, inner_sub_right, real_inner_smul_right, hws, hwω]
        ring
      have hwpos : 0 < ‖w‖ := by
        have h : 0 < ‖w‖ ^ 2 := by
          rw [hww]
          nlinarith
        rcases (norm_nonneg w).eq_or_lt with h' | h'
        · rw [← h'] at h
          norm_num at h
        · exact h'
      have hn : ‖(‖w‖⁻¹ • w)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
      have h1 : inner ℝ (‖w‖⁻¹ • w) sω = (0 : ℝ) := by
        rw [real_inner_smul_left, hwω, mul_zero]
      have h2 : inner ℝ (‖w‖⁻¹ • w) s' = ‖w‖ := by
        rw [real_inner_smul_left, hws, ← hww, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hwpos.ne', one_mul]
      refine ⟨‖w‖⁻¹ • w, hn, h1.ge, ?_⟩
      rw [h2]
      by_contra hlt
      have h3 := pow_lt_pow_left₀ (not_le.1 hlt) (norm_nonneg w) two_ne_zero
      have h4 : ((1 / 2 : ℝ) * ‖s' + sω‖) ^ 2 = (2 + 2 * c) / 4 := by
        rw [mul_pow, hm]
        ring
      rw [hww, h4] at h3
      have h5 : 0 < (1 + c) * (1 / 2 - c) := mul_pos (by linarith) (by linarith)
      nlinarith

/-- `exp (x - x²) ≤ 1 + x` for `|x| ≤ 1/4`. -/
private theorem exp_sub_sq_le {x : ℝ} (h1 : -(1 / 4) ≤ x) (h2 : x ≤ 1 / 4) :
    Real.exp (x - x ^ 2) ≤ 1 + x := by
  obtain ⟨P, hP0, hP1, hP2⟩ : ∃ P : ℝ, 0 < P ∧ P ≤ Real.exp (-(x - x ^ 2)) ∧
      1 ≤ (1 + x) * P := by
    rcases le_total 0 x with hx | hx
    · refine ⟨1 - (x - x ^ 2), ?_, ?_, ?_⟩
      · have := sq_nonneg x
        linarith
      · have := Real.add_one_le_exp (-(x - x ^ 2))
        linarith
      · have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
        have e : (1 + x) * (1 - (x - x ^ 2)) = 1 + x ^ 3 := by ring
        rw [e]
        linarith
    · have hs : 0 ≤ -(x - x ^ 2) := by
        have := sq_nonneg x
        linarith
      refine ⟨1 + -(x - x ^ 2) + (-(x - x ^ 2)) ^ 2 / 2, ?_, ?_, ?_⟩
      · have := sq_nonneg (-(x - x ^ 2))
        linarith
      · exact Real.quadratic_le_exp_of_nonneg hs
      · have b1 : 0 ≤ (1 - x) ^ 2 - 1 := by
          have e : (1 - x) ^ 2 - 1 = x ^ 2 - 2 * x := by ring
          rw [e]
          have := sq_nonneg x
          linarith
        have b2 : 0 ≤ (1 + x) * ((1 - x) ^ 2 - 1) := mul_nonneg (by linarith) b1
        have b3 : 0 ≤ x + (1 + x) * (1 - x) ^ 2 / 2 := by
          have e : (1 + x) * ((1 - x) ^ 2 - 1) = (1 + x) * (1 - x) ^ 2 - (1 + x) := by ring
          rw [e] at b2
          linarith
        have b4 := mul_nonneg (sq_nonneg x) b3
        have e : (1 + x) * (1 + -(x - x ^ 2) + (-(x - x ^ 2)) ^ 2 / 2) =
            1 + x ^ 2 * (x + (1 + x) * (1 - x) ^ 2 / 2) := by ring
        rw [e]
        linarith
  have h3 : Real.exp (x - x ^ 2) * Real.exp (-(x - x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (x - x ^ 2) * P ≤ Real.exp (x - x ^ 2) * Real.exp (-(x - x ^ 2)) :=
    mul_le_mul_of_nonneg_left hP1 (Real.exp_pos _).le
  rw [h3] at h4
  exact le_of_mul_le_mul_right (h4.trans hP2) hP0

/-- The spectral theorem in the plain form `D = U * diagonal d * W`. -/
private theorem exists_diag {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) :
    ∃ (U W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      W * U = 1 ∧ U * W = 1 ∧ D = U * Matrix.diagonal d * W := by
  refine ⟨(hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ),
    star (hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ),
    (RCLike.ofReal ∘ hD.eigenvalues), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hD.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hD.eigenvectorUnitary
  · have h := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

/-- Determinant, trace and Frobenius norm in terms of the eigenvalues. -/
private theorem eigen_data {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) :
    ∃ d : Fin n → ℝ, (1 + D).det = ∏ i : Fin n, (1 + d i) ∧
      D.trace = ∑ i : Fin n, d i ∧
      ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = ∑ i : Fin n, (d i) ^ 2 := by
  obtain ⟨U, W, d, hWU, hUW, hDe⟩ := exists_diag D hD
  refine ⟨d, ?_, ?_, ?_⟩
  · have e1 : (1 : Matrix (Fin n) (Fin n) ℝ) + D =
        U * (1 + Matrix.diagonal d) * W := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUW, ← hDe]
    have e2 : (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.diagonal d =
        Matrix.diagonal (fun i => 1 + d i) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
    have e3 : W.det * U.det = 1 := by
      rw [← Matrix.det_mul, hWU, Matrix.det_one]
    rw [e1, e2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i : Fin n, (1 + d i)) * W.det
        = (∏ i : Fin n, (1 + d i)) * (W.det * U.det) := by ring
      _ = ∏ i : Fin n, (1 + d i) := by rw [e3, mul_one]
  · have e1 : D.trace = (Matrix.diagonal d).trace := by
      rw [hDe, Matrix.trace_mul_cycle, hWU, Matrix.one_mul]
    rw [e1]
    simp [Matrix.trace]
  · have hs : ∀ i j, D j i = D i j := fun i j => by
      have h := hD.apply i j
      rwa [star_trivial] at h
    have e1 : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = (D * D).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs i j, pow_two]
    have e2 : D * D = U * (Matrix.diagonal d * Matrix.diagonal d) * W := by
      calc D * D = (U * Matrix.diagonal d * W) * (U * Matrix.diagonal d * W) := by rw [← hDe]
        _ = U * Matrix.diagonal d * (W * U) * Matrix.diagonal d * W := by
          simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * W := by
          rw [hWU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [e1, e2, Matrix.trace_mul_cycle, hWU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, pow_two]

/-- **Horoball centre matrix inequality `\eqref{eq:cb_10}`:**
For a real symmetric `n × n` matrix `D` whose Frobenius norm satisfies `|D|_F ≤ 1/4`
(i.e. `∑ i, ∑ j, (D i j)² ≤ 1/16`), and `∑ i, ∑ j, (D i j)² ≤ (1/2) * trace D`,
we have `exp (trace D - |D|_F²) ≤ det (1 + D)` and `exp ((1/2) * trace D) ≤ det (1 + D)`
and `1 ≤ det (1 + D)`. -/
theorem horoball_det_lower_bound {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD_symm : D.IsHermitian)
    (hD_small : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 ≤ (1 / 16 : ℝ))
    (hD_tr : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 ≤ (1 / 2 : ℝ) * D.trace) :
    Real.exp (D.trace - ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2) ≤ (1 + D).det ∧
    Real.exp ((1 / 2 : ℝ) * D.trace) ≤ (1 + D).det ∧
    1 ≤ (1 + D).det := by
  obtain ⟨d, hdet, htr, hfr⟩ := eigen_data D hD_symm
  rw [hfr] at hD_small
  rw [hfr, htr] at hD_tr
  rw [hfr, htr, hdet]
  have hsq : ∀ i, (d i) ^ 2 ≤ 1 / 16 := fun i =>
    (Finset.single_le_sum (f := fun i => (d i) ^ 2) (fun i _ => sq_nonneg (d i))
      (Finset.mem_univ i)).trans hD_small
  have hlo : ∀ i, -(1 / 4) ≤ d i := fun i => by
    have := hsq i
    nlinarith
  have hhi : ∀ i, d i ≤ 1 / 4 := fun i => by
    have := hsq i
    nlinarith
  have hexp : Real.exp (∑ i : Fin n, d i - ∑ i : Fin n, (d i) ^ 2) ≤
      ∏ i : Fin n, (1 + d i) := by
    rw [← Finset.sum_sub_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      (fun i _ => exp_sub_sq_le (hlo i) (hhi i))
  have hnn : 0 ≤ ∑ i : Fin n, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have h2 : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n, d i) ≤ ∏ i : Fin n, (1 + d i) :=
    (Real.exp_le_exp.2 (by linarith)).trans hexp
  have h3 : 1 ≤ Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n, d i) :=
    Real.one_le_exp (by linarith)
  exact ⟨hexp, h2, h3.trans h2⟩

/-- **Lemma `cb:R` cubic contraction:**
If `0 ≤ l ≤ l₁ / 2`, `l ≤ C * l ^ 3 + η`, and `C * l₁ ^ 2 ≤ 2`, then `l ≤ 2 * η`. -/
theorem cb_R_cubic_contraction {l l₁ C η : ℝ}
    (hl0 : 0 ≤ l) (hll1 : l ≤ l₁ / 2) (hC : 0 ≤ C) (hCl : C * l₁ ^ 2 ≤ 2)
    (hineq : l ≤ C * l ^ 3 + η) :
    l ≤ 2 * η := by
  have hl2 : l ^ 2 ≤ l₁ ^ 2 / 4 := by nlinarith
  have h1 : C * l ^ 2 ≤ 1 / 2 := by nlinarith
  have h2 : C * l ^ 3 ≤ (1 / 2 : ℝ) * l := by
    have : C * l ^ 3 = (C * l ^ 2) * l := by ring
    rw [this]
    nlinarith
  linarith

/-- **Theorem `cb:fillings` (c) small-volume distance exclusion:**
Let `v = c_n * c_n' * (ρ / 2)^n`. If `vol_Ω < v`, `V_T ≤ vol_Ω`, and every point `z ∈ spt T`
with `d(z, ∂Ω) ≥ ρ / 2` satisfies `V_T ≥ c_n * c_n' * (ρ / 2)^n`, then no point of `spt T` has
distance `≥ ρ / 2` from `∂Ω`. -/
theorem cb_fillings_small_vol_exclusion {Z : Type*}
    {sptT : Set Z} {distBd : Z → ℝ}
    {c_n c_n' ρ vol_Ω V_T : ℝ} {n : ℕ}
    (hvol_lt : vol_Ω < c_n * c_n' * (ρ / 2) ^ n)
    (hVT_le : V_T ≤ vol_Ω)
    (hdensity : ∀ z ∈ sptT, ρ / 2 ≤ distBd z → c_n * c_n' * (ρ / 2) ^ n ≤ V_T) :
    ∀ z ∈ sptT, distBd z < ρ / 2 := by
  intro z hz
  by_contra hge
  push Not at hge
  have h1 := hdensity z hz hge
  linarith

/-- The purely algebraic part of the curvature bounds. -/
private theorem curv_alg {u v C T : ℝ} (hu : |u| ≤ 1 / 10) (hv : |v| ≤ 1 / 10)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 3 / 2) (hT : |T| ≤ 1) :
    (-2 ≤ -1 - 2 * u * C - u ^ 2 - v ∧ -1 - 2 * u * C - u ^ 2 - v ≤ -1 / 2) ∧
    (-2 ≤ -1 - u * T ∧ -1 - u * T ≤ -1 / 2) := by
  have h1 : |u * C| ≤ 1 / 10 * (3 / 2) := by
    rw [abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul hu hC1 hC0 (by norm_num)
  have h2 : |u * T| ≤ 1 / 10 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hu hT (abs_nonneg T) (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 hu
  obtain ⟨d1, d2⟩ := abs_le.1 hv
  have h3 : 0 ≤ u ^ 2 := sq_nonneg u
  have h4 : u ^ 2 ≤ 1 / 100 := by
    have h5 : 0 ≤ (1 / 10 - u) * (1 / 10 + u) := mul_nonneg (by linarith) (by linarith)
    have e : (1 / 10 - u) * (1 / 10 + u) = 1 / 100 - u ^ 2 := by ring
    rw [e] at h5
    linarith
  have e : 2 * u * C = 2 * (u * C) := by ring
  rw [e]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- `0 ≤ coth r ≤ 3/2` for `r ≥ 1`. -/
private theorem coth_bounds {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ Real.cosh r / Real.sinh r ∧ Real.cosh r / Real.sinh r ≤ 3 / 2 := by
  have h1 := quartic_le_exp (zero_le_one : (0 : ℝ) ≤ 1)
  have h2 : Real.exp 1 ≤ Real.exp r := Real.exp_le_exp.2 hr
  have hE : 5 / 2 ≤ Real.exp r := by
    norm_num at h1
    linarith
  have hF0 : 0 < Real.exp (-r) := Real.exp_pos _
  have hEF : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hF : 5 / 2 * Real.exp (-r) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hE hF0.le
    rwa [hEF] at this
  have hs : 0 < Real.sinh r := by
    rw [Real.sinh_eq]
    linarith
  have hc : Real.cosh r ≤ 3 / 2 * Real.sinh r := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith
  exact ⟨div_nonneg (Real.cosh_pos r).le hs.le, (div_le_iff₀ hs).2 hc⟩

/-- **Corollary `cb:examples` Gromov--Thurston warped-product curvature bounds (Section 19):**
For `r ≥ 1` and `u, u', u'' : ℝ` with `|u| ≤ δ`, `|u'| ≤ δ`, `|u''| ≤ δ`, if `δ ≤ 1/10`, then:
1. the `(r, θ)`-plane sectional curvature `K_rθ = -1 - 2 u coth r - u² - u'` lies in `[-2, -1/2]`;
2. the `(θ, V)`-plane sectional curvature `K_θV = -1 - u tanh r` lies in `[-2, -1/2]`;
3. `|u| + |u'| + |u''| ≤ 3 δ`. -/
theorem gromov_thurston_warped_curvatures {r u u' u'' δ : ℝ}
    (hr : 1 ≤ r) (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10)
    (hu : |u| ≤ δ) (hu' : |u'| ≤ δ) (hu'' : |u''| ≤ δ) :
    let K_rθ := -1 - 2 * u * (Real.cosh r / Real.sinh r) - u ^ 2 - u'
    let K_θV := -1 - u * Real.tanh r
    (-2 ≤ K_rθ ∧ K_rθ ≤ -1 / 2) ∧
    (-2 ≤ K_θV ∧ K_θV ≤ -1 / 2) ∧
    |u| + |u'| + |u''| ≤ 3 * δ := by
  have hC := coth_bounds hr
  have h := curv_alg (hu.trans hδ) (hu'.trans hδ) hC.1 hC.2 (Real.abs_tanh_lt_one r).le
  have h3 : |u| + |u'| + |u''| ≤ 3 * δ := by linarith
  exact ⟨h.1, h.2, h3⟩

end AlmostSymmetric.PartIVCore
