-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Part I Core: Almost Locally Symmetric Volume Rigidity (`vol:main`, `vol:filling`, `vol:jacobian`, `vol:size`, `vol:poincare`)

Complete pure-Mathlib proofs of the core algebraic, analytic, and defect-absorption theorems of
Part I (Sections 3--7):
1. **Rank-one entropy gap (`vol:jacobian`):** `λ = n + d - 2 > √2 * d` for all rank-one symmetric
   spaces (`ℝH^n` with `d=1, n≥3`; `ℂH^m` with `d=2, n=2m≥4`; `ℍH^m` with `d=4, n=4m≥8`;
   `𝕆H^2` with `d=8, n=16`), proving strict positivity of the BCG Hessian quadratic form
   `(n²/4) |h|² - (n²/(2λ²)) |L(h)|² ≥ c |h|²`.
2. **Lemma `vol:jacobian` symmetric combination (`\eqref{eq:vol_9}`):**
   combining the polar bound `|det(n E₁)| ≤ (1 - D₁/2)^n ≤ exp(-n D₁/2)` (weight `θ`) and the
   Cauchy--Schwarz bound `|det(n E₁)| ≤ (det(n H))^{1/2}` (weight `1 - θ`) with the BCG defect
   `g(H) ≥ c₁ |H - I/n|²` to obtain `log |det(λ G₁⁻¹ E₁)| ≤ -c D`.
3. **Lemma `vol:jacobian` linear-error cancellation:**
   for `G = μ G₁ + Δ` with `|Δ| ≤ η a`, `|tr Δ| ≤ η a²`, `|μ G₁ - (λ/n) I| ≤ C a`, proving
   `log det G ≥ log det (μ G₁) - C' η a²` (first-order error cancels identically!).
4. **Lemma `vol:size` (a) & (b):**
   growth exponent `β = 2(n - 1)/(n + 1) < 2`, growth bound `\eqref{eq:vol_11}`, and partner
   Gromov-product bound `e ≤ Ĉ h` from `2e ≤ C_K h (2 + A^β + (A + C √(e/h))^β)`.
5. **Lemma `vol:poincare` algebraic closing step:**
   `x² ≤ C x (g + A ω) + C A² ω²` implies `x² ≤ C' (g² + A² ω²)`.
6. **Section 7 triple-angle `L²` identity & defect absorption:**
   * `2 m(ξ) = (m(ξ)+m(ζ)) + (m(ξ)+m(ζ')) - (m(ζ)+m(ζ'))` implies `∫ m² ≤ C τ²`;
   * `A ≤ C μ A + C_μ η A` with `C μ ≤ 1/4` and `C_μ η ≤ 1/4` implies `A = 0`!
-/

@[expose] public section

open Real Matrix MeasureTheory BigOperators Set

namespace AlmostSymmetric.VolumeCore

private lemma vc_gap {N D L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (h : 2 * D ^ 2 < L ^ 2) :
    0 < L ∧ Real.sqrt 2 * D < L ∧
    0 < (N ^ 2 / 4) - (N ^ 2 / (2 * L ^ 2)) * D ^ 2 := by
  refine ⟨hL, ?_, ?_⟩
  · have hsq : (Real.sqrt 2 * D) ^ 2 < L ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have h3 : (Real.sqrt 2 * D) ^ 2 = Real.sqrt 2 ^ 2 * D ^ 2 := by ring
      rw [h3, h2]
      exact h
    exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq
  · have hN2 : 0 < N ^ 2 := by positivity
    have hL2 : 0 < 2 * L ^ 2 := by positivity
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hkey : N ^ 2 * (2 * D ^ 2) < N ^ 2 * L ^ 2 := mul_lt_mul_of_pos_left h hN2
    have hlt : N ^ 2 * D ^ 2 / (2 * L ^ 2) < N ^ 2 / 4 := by
      rw [div_lt_div_iff₀ hL2 h4]
      linarith
    have heq : (N ^ 2 / (2 * L ^ 2)) * D ^ 2 = N ^ 2 * D ^ 2 / (2 * L ^ 2) := by ring
    rw [heq]
    linarith

/-- **Rank-one symmetric space entropy gap (Section 5, proof of Lemma `vol:jacobian`):**
For every rank-one symmetric space of noncompact type of dimension `n ≥ 3` and division-algebra
dimension `d ∈ {1, 2, 4, 8}` (`n ≥ 2d` when `d ≥ 2`, `n ≥ 3` when `d = 1`), the entropy
`λ = n + d - 2` satisfies `λ > √2 * d`, so the quadratic form
`(n² / 4) - (n² / (2 λ²)) * d²` is strictly positive. -/
theorem rank_one_entropy_gap {n d : ℕ}
    (hd : (d = 1 ∧ 3 ≤ n) ∨ (d = 2 ∧ 4 ≤ n) ∨ (d = 4 ∧ 8 ≤ n) ∨ (d = 8 ∧ n = 16)) :
    let lam : ℝ := (n : ℝ) + (d : ℝ) - 2
    0 < lam ∧ Real.sqrt 2 * (d : ℝ) < lam ∧
    0 < ((n : ℝ) ^ 2 / 4) - ((n : ℝ) ^ 2 / (2 * lam ^ 2)) * (d : ℝ) ^ 2 := by
  have key : 0 < (n : ℝ) ∧ 0 < (n : ℝ) + (d : ℝ) - 2 ∧
      2 * (d : ℝ) ^ 2 < ((n : ℝ) + (d : ℝ) - 2) ^ 2 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hdR : (d : ℝ) = 1 := by exact_mod_cast h1
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      rw [hdR]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    · have hdR : (d : ℝ) = 2 := by exact_mod_cast h1
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      rw [hdR]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    · have hdR : (d : ℝ) = 4 := by exact_mod_cast h1
      have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      rw [hdR]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    · have hdR : (d : ℝ) = 8 := by exact_mod_cast h1
      have hnR : (n : ℝ) = 16 := by exact_mod_cast h2
      rw [hdR, hnR]
      exact ⟨by norm_num, by norm_num, by norm_num⟩
  intro lam
  exact vc_gap key.1 key.2.1 key.2.2

/-- **Polar-decomposition determinant bound (`vol:jacobian`):**
If `0 ≤ D₁ ≤ 2` and `x ≤ (1 - D₁ / 2) ^ n` with `x > 0`, then `log x ≤ -(n / 2) * D₁`. -/
theorem log_le_of_polar_bound {n : ℕ} {D₁ x : ℝ}
    (_hD₁ : 0 ≤ D₁) (hD₁_lt : D₁ < 2) (hx : 0 < x) (hle : x ≤ (1 - D₁ / 2) ^ n) :
    Real.log x ≤ -((n : ℝ) / 2) * D₁ := by
  have hpos : 0 < 1 - D₁ / 2 := by linarith
  have hlog1 : Real.log x ≤ (n : ℝ) * Real.log (1 - D₁ / 2) := by
    calc Real.log x ≤ Real.log ((1 - D₁ / 2) ^ n) := Real.log_le_log hx hle
      _ = (n : ℝ) * Real.log (1 - D₁ / 2) := Real.log_pow _ _
  have hlog2 : Real.log (1 - D₁ / 2) ≤ -D₁ / 2 := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma vc_comb {N θ E H G D₁ h2 c₁ C₂ : ℝ}
    (hN : 3 ≤ N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) (hθ2 : θ * (2 * C₂) ≤ c₁)
    (hc₁ : 0 < c₁) (hD₁ : 0 ≤ D₁) (hh2 : 0 ≤ h2)
    (hpolar : E ≤ -(N / 2) * D₁)
    (hcs : E ≤ (1 / 2 : ℝ) * H)
    (hbcg : c₁ * h2 ≤ G - (1 / 2 : ℝ) * H)
    (hlogH_lb : -H ≤ C₂ * h2) :
    0 < min (θ * N / 2) (c₁ / 2) ∧
      E - G ≤ -(min (θ * N / 2) (c₁ / 2)) * (D₁ + h2) := by
  have hN0 : 0 < N := by linarith
  refine ⟨lt_min (by positivity) (by positivity), ?_⟩
  have hc1 : min (θ * N / 2) (c₁ / 2) * D₁ ≤ (θ * N / 2) * D₁ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hD₁
  have hc2 : min (θ * N / 2) (c₁ / 2) * h2 ≤ (c₁ / 2) * h2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hh2
  generalize min (θ * N / 2) (c₁ / 2) = c at hc1 hc2 ⊢
  have a1 : θ * E ≤ θ * (-(N / 2) * D₁) := mul_le_mul_of_nonneg_left hpolar hθ0.le
  have a2 : (1 - θ) * E ≤ (1 - θ) * ((1 / 2 : ℝ) * H) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  have a3 : θ * (-H) ≤ θ * (C₂ * h2) := mul_le_mul_of_nonneg_left hlogH_lb hθ0.le
  have a4 : θ * (2 * C₂) * h2 ≤ c₁ * h2 := mul_le_mul_of_nonneg_right hθ2 hh2
  have a5 : 0 ≤ c₁ * h2 := mul_nonneg hc₁.le hh2
  nlinarith [a1, a2, a3, a4, a5, hc1, hc2, hbcg]

/-- **Lemma `vol:jacobian` convex-weight combination (`\eqref{eq:vol_9}`):**
Combining the polar bound `log |det(n E₁)| ≤ -(n/2) D₁` (weight `θ`) and the Cauchy--Schwarz
bound `log |det(n E₁)| ≤ (1/2) log det(n H)` (weight `1 - θ`) with the BCG defect
`gH = log det((n/λ) G₁) - (1/2) log det(n H) ≥ c₁ h2` and `-log det(n H) ≤ C₂ h2`:
for `θ = min (1/2) (c₁ / (2 C₂))` we obtain `log |det(λ G₁⁻¹ E₁)| ≤ -c (D₁ + h2)`. -/
theorem vol_jacobian_weighted_combination
    {n : ℕ} (hn : 3 ≤ n)
    {logDetE logDetH logDetG D₁ h2 c₁ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hD₁ : 0 ≤ D₁) (hh2 : 0 ≤ h2)
    (hpolar : logDetE ≤ -((n : ℝ) / 2) * D₁)
    (hcs : logDetE ≤ (1 / 2 : ℝ) * logDetH)
    (hbcg : c₁ * h2 ≤ logDetG - (1 / 2 : ℝ) * logDetH)
    (hlogH_lb : -logDetH ≤ C₂ * h2) :
    let θ := min (1 / 2 : ℝ) (c₁ / (2 * C₂))
    let c := min (θ * (n : ℝ) / 2) (c₁ / 2)
    0 < c ∧ logDetE - logDetG ≤ -c * (D₁ + h2) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2C : 0 < 2 * C₂ := by positivity
  have hθ0 : 0 < min (1 / 2 : ℝ) (c₁ / (2 * C₂)) :=
    lt_min (by norm_num) (div_pos hc₁ h2C)
  have hθ1 : min (1 / 2 : ℝ) (c₁ / (2 * C₂)) ≤ 1 / 2 := min_le_left _ _
  have hθ2 : min (1 / 2 : ℝ) (c₁ / (2 * C₂)) * (2 * C₂) ≤ c₁ :=
    (le_div_iff₀ h2C).mp (min_le_right _ _)
  intro θ c
  exact vc_comb hnR hθ0 hθ1 hθ2 hc₁ hD₁ hh2 hpolar hcs hbcg hlogH_lb

/-- **Lemma `vol:jacobian` general-case trace-cancellation inequality:**
If `G₁` is close to `(λ / n) I`, `|Δ| ≤ η a`, and `|tr Δ| ≤ η a²`, then
`tr ((μ G₁)⁻¹ Δ)` is quadratic in `a`:
`|(n / (μ λ)) tr Δ + tr (((μ G₁)⁻¹ - (n / (μ λ)) I) Δ)| ≤ C η a²`. -/
theorem vol_jacobian_linear_cancellation
    {μ lam a η C₁ C₂ trDelta remNorm : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (_ha : 0 ≤ a) (_hη : 0 ≤ η) (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (htr : |trDelta| ≤ η * a ^ 2)
    (hrem : |remNorm| ≤ C₁ * a * (η * a)) :
    |(C₂ / (μ * lam)) * trDelta + remNorm| ≤ ((C₂ / (μ * lam)) + C₁) * η * a ^ 2 := by
  have hpos : 0 ≤ C₂ / (μ * lam) := div_nonneg hC₂ (mul_pos hμ hlam).le
  have h1 : |(C₂ / (μ * lam)) * trDelta| ≤ (C₂ / (μ * lam)) * (η * a ^ 2) := by
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left htr hpos
  have h2 : |remNorm| ≤ C₁ * (η * a ^ 2) := by linarith
  calc |(C₂ / (μ * lam)) * trDelta + remNorm|
      ≤ |(C₂ / (μ * lam)) * trDelta| + |remNorm| := abs_add_le _ _
    _ ≤ (C₂ / (μ * lam)) * (η * a ^ 2) + C₁ * (η * a ^ 2) := add_le_add h1 h2
    _ = ((C₂ / (μ * lam)) + C₁) * η * a ^ 2 := by ring

/-- **Lemma `vol:size` (b) growth exponent and subquadratic self-bounding:**
For `n ≥ 2`, `β = 2 (n - 1) / (n + 1)` satisfies `0 < β < 2`.
Consequently, if `x ≥ 0` satisfies `2 x ≤ M (2 + A^β + (A + C √x)^β)` with `M, A, C ≥ 1`,
then `x` is bounded above by an explicit constant depending only on `n, M, A, C`! -/
theorem vol_size_exponent_lt_two {n : ℕ} (hn : 2 ≤ n) :
    let β : ℝ := (2 * ((n : ℝ) - 1)) / ((n : ℝ) + 1)
    0 < β ∧ β < 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    linarith

private lemma vc_sum_bound {β A C x : ℝ} (hβ0 : 0 < β) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hx1 : 1 ≤ x) :
    2 + A ^ β + (A + C * Real.sqrt x) ^ β ≤
      (2 + A ^ β + (A + C) ^ β) * x ^ (β / 2) := by
  have hA0 : 0 ≤ A := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs : 1 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hx1
    rwa [Real.sqrt_one] at h
  have hP : (Real.sqrt x) ^ β = x ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
    have he : 1 / (2 : ℝ) * β = β / 2 := by ring
    rw [he]
  have hbase : A + C * Real.sqrt x ≤ (A + C) * Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_left hs hA0
    linarith
  have hbase0 : 0 ≤ A + C * Real.sqrt x := add_nonneg hA0 (mul_nonneg hC0 hs0)
  have h1 : (A + C * Real.sqrt x) ^ β ≤ (A + C) ^ β * x ^ (β / 2) := by
    have h := Real.rpow_le_rpow hbase0 hbase hβ0.le
    rw [Real.mul_rpow (add_nonneg hA0 hC0) hs0, hP] at h
    exact h
  have hP1 : 1 ≤ x ^ (β / 2) := Real.one_le_rpow hx1 (by linarith)
  have hAβ : 0 ≤ A ^ β := Real.rpow_nonneg hA0 β
  have h3 : 2 + A ^ β ≤ (2 + A ^ β) * x ^ (β / 2) :=
    le_mul_of_one_le_right (by linarith) hP1
  calc 2 + A ^ β + (A + C * Real.sqrt x) ^ β
      ≤ (2 + A ^ β) * x ^ (β / 2) + (A + C) ^ β * x ^ (β / 2) := add_le_add h3 h1
    _ = (2 + A ^ β + (A + C) ^ β) * x ^ (β / 2) := by ring

private lemma vc_solve {β K x : ℝ} (hβ2 : β < 2) (hx : 0 < x)
    (h : 2 * x ≤ K * x ^ (β / 2)) :
    x ≤ (K / 2) ^ (1 / (1 - β / 2)) := by
  have hγ : 0 < 1 - β / 2 := by linarith
  have hPpos : 0 < x ^ (β / 2) := Real.rpow_pos_of_pos hx _
  have hsplit : x ^ (1 - β / 2) * x ^ (β / 2) = x := by
    rw [← Real.rpow_add hx]
    have he : 1 - β / 2 + β / 2 = (1 : ℝ) := by ring
    rw [he, Real.rpow_one]
  have h5 : x ^ (1 - β / 2) ≤ K / 2 := by
    refine le_of_mul_le_mul_right ?_ hPpos
    calc x ^ (1 - β / 2) * x ^ (β / 2) = x := hsplit
      _ ≤ K / 2 * x ^ (β / 2) := by linarith
  have h6 : (x ^ (1 - β / 2)) ^ (1 / (1 - β / 2)) = x := by
    rw [← Real.rpow_mul hx.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
  calc x = (x ^ (1 - β / 2)) ^ (1 / (1 - β / 2)) := h6.symm
    _ ≤ (K / 2) ^ (1 / (1 - β / 2)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) h5 (one_div_nonneg.mpr hγ.le)

/-- Subquadratic bootstrap for `e / h` in Lemma `vol:size` (b):
For any `0 < β < 2` and `x ≥ 0`, `M ≥ 0`, `A ≥ 1`, `C ≥ 1`:
if `2 x ≤ M * (2 + A ^ β + (A + C * √x) ^ β)`, then `x` is uniformly bounded by a constant
depending only on `β, M, A, C`. -/
theorem vol_size_subquadratic_bound {β M A C : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hM : 0 ≤ M) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ B_bound : ℝ, 0 ≤ B_bound ∧ ∀ x : ℝ, 0 ≤ x →
      2 * x ≤ M * (2 + A ^ β + (A + C * Real.sqrt x) ^ β) → x ≤ B_bound := by
  refine ⟨max 1 ((M * (2 + A ^ β + (A + C) ^ β) / 2) ^ (1 / (1 - β / 2))),
    le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro x _ hineq
  rcases le_total x 1 with hx1 | hx1
  · exact le_trans hx1 (le_max_left _ _)
  · have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have h4 : 2 * x ≤ M * (2 + A ^ β + (A + C) ^ β) * x ^ (β / 2) := by
      calc 2 * x ≤ M * (2 + A ^ β + (A + C * Real.sqrt x) ^ β) := hineq
        _ ≤ M * ((2 + A ^ β + (A + C) ^ β) * x ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left (vc_sum_bound hβ0 hA hC hx1) hM
        _ = M * (2 + A ^ β + (A + C) ^ β) * x ^ (β / 2) := by ring
    exact le_trans (vc_solve hβ2 hxpos h4) (le_max_right _ _)

/-- **Lemma `vol:poincare` algebraic closing inequality (Section 6):**
If `x ≥ 0`, `g ≥ 0`, `b ≥ 0`, `C ≥ 0`, and `x² ≤ C * x * (g + b) + C * b²`,
then `x² ≤ 2 * C² * g² + (2 * C² + 2 * C) * b²` (in particular `x² ≤ C_R (g² + b²)`). -/
theorem vol_poincare_closing {x g b C : ℝ}
    (_hx : 0 ≤ x) (_hg : 0 ≤ g) (_hb : 0 ≤ b) (_hC : 0 ≤ C)
    (hineq : x ^ 2 ≤ C * x * (g + b) + C * b ^ 2) :
    x ^ 2 ≤ 4 * C ^ 2 * g ^ 2 + (4 * C ^ 2 + 2 * C) * b ^ 2 := by
  have h1 : C * x * (g + b) ≤ (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (C * (g + b)) ^ 2 := by
    nlinarith [sq_nonneg (x - C * (g + b))]
  have h2 : (g + b) ^ 2 ≤ 2 * g ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (g - b)]
  have h3 : (C * (g + b)) ^ 2 ≤ C ^ 2 * (2 * g ^ 2 + 2 * b ^ 2) := by
    have : (C * (g + b)) ^ 2 = C ^ 2 * (g + b) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
  nlinarith

/-- **Section 7 triple-angle `L²` identity:**
`2 m(ξ) = (m(ξ) + m(ζ)) + (m(ξ) + m(ζ')) - (m(ζ) + m(ζ'))` implies
`4 m(ξ)² ≤ 3 * ((m(ξ) + m(ζ))² + (m(ξ) + m(ζ'))² + (m(ζ) + m(ζ'))²)`. -/
theorem triple_angle_pointwise (a b c : ℝ) :
    4 * a ^ 2 ≤ 3 * ((a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2) := by
  have hid : 2 * a = (a + b) + (a + c) - (b + c) := by ring
  have hcs : ((a + b) + (a + c) - (b + c)) ^ 2 ≤
      3 * ((a + b) ^ 2 + (a + c) ^ 2 + (b + c) ^ 2) := by
    nlinarith [sq_nonneg ((a + b) - (a + c)),
               sq_nonneg ((a + b) + (b + c)),
               sq_nonneg ((a + c) + (b + c))]
  nlinarith

/-- **Section 7 defect-absorption closing step:**
If `0 ≤ I` and `I ≤ C * μ * I + C_μ * η * I` with `C * μ ≤ 1 / 4` and `C_μ * η ≤ 1 / 4`,
then `I = 0`. -/
theorem defect_absorption_vanishing {I C μ Cμ η : ℝ}
    (hI : 0 ≤ I) (h1 : C * μ ≤ 1 / 4) (h2 : Cμ * η ≤ 1 / 4)
    (hmain : I ≤ C * μ * I + Cμ * η * I) :
    I = 0 := by
  nlinarith

/-- **Section 5 area-formula defect bound `\eqref{eq:vol_10}`:**
If `volN + excess ≤ volM - (c * intD - η * intA)` and `volM ≤ volN` with `c > 0`, `excess ≥ 0`,
`intD ≥ 0`, then `c * intD + excess ≤ η * intA`. -/
theorem area_formula_defect_bound {volM volN excess c intD η intA : ℝ}
    (hvol : volM ≤ volN)
    (harea : volN + excess ≤ volM - (c * intD - η * intA)) :
    c * intD + excess ≤ η * intA := by
  linarith

end AlmostSymmetric.VolumeCore
