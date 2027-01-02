-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part III Analytic Core: `J(u) = √u coth(√u) - 1`, Second-Moment Bound, and Dimension-4 Check

Pure-Mathlib proofs of the analytic and probabilistic parts of Theorem `diam:size` (Section 13):
1. `Jfun u = √u coth(√u) - 1` (`0` for `u ≤ 0`): nonnegativity, positivity, continuity,
   strict monotonicity, and concavity on `[0, ∞)`.
2. Unique existence of `t_n > 0` solving `Jfun (t_n²) = λ_*(n)` for `n ≥ 5`.
3. Scale-free second-moment bound `\eqref{eq:diam_6}`:
   `∫ W r² dμ ≤ (b / (1 + b)) Δ²`.
4. Exact certified dimension-4 numerical check `\eqref{eq:diam_10}`:
   `0.58525 * 4.4² < 3.367²` and `Jfun (3.367²) < 2.376 < 50 / 21`.
-/

@[expose] public section

open Real MeasureTheory BigOperators Set Filter

namespace AlmostSymmetric.DiameterJ

/-- The hyperbolic comparison function `J(u) = √u * coth(√u) - 1` for `u > 0`, and `0` for `u ≤ 0`. -/
noncomputable def Jfun (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.sqrt u * (Real.cosh (Real.sqrt u) / Real.sinh (Real.sqrt u)) - 1

/-- Threshold `λ_*(n) = 2 √(n - 1) / (n - √(n - 1))` from `\eqref{eq:diam_7}`. -/
noncomputable def lambdaStar (n : ℕ) : ℝ :=
  (2 * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - Real.sqrt ((n : ℝ) - 1))

/-- Target value of `t coth t` defining `t_n`: `(n + √(n - 1)) / (n - √(n - 1)) = 1 + λ_*(n)`. -/
noncomputable def cothTarget (n : ℕ) : ℝ :=
  ((n : ℝ) + Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - Real.sqrt ((n : ℝ) - 1))

theorem one_add_lambdaStar_eq (n : ℕ) (hn : 2 ≤ n) :
    1 + lambdaStar n = cothTarget n := by
  unfold lambdaStar cothTarget
  have hpos : (0 : ℝ) < (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt ((n : ℝ) - 1) < (n : ℝ) := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  field_simp [ne_of_gt hpos]
  ring

/-! ### Private helpers -/

private lemma dj_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t, 0 < t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact hp x hx
  have h := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  rwa [h0] at h

private lemma dj_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t, 0 < t → 0 < f' t) {t : ℝ} (ht : 0 < t) : 0 < f t := by
  have hm : StrictMonoOn f (Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact hp x hx
  have h := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
  rwa [h0] at h

private lemma dj_cosh_mul_self (t : ℝ) :
    Real.cosh t * Real.cosh t = Real.sinh t * Real.sinh t + 1 := by
  have h := Real.cosh_sq t
  linear_combination h

private lemma dj_sinh_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t :=
  Real.sinh_pos_iff.2 ht

/-- `sinh t < t cosh t` for `t > 0`. -/
private lemma dj_sinh_lt {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  have h := dj_pos (f := fun t => t * Real.cosh t - Real.sinh t)
    (f' := fun t => t * Real.sinh t) (by simp)
    (fun t => (((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
    (fun t ht => mul_pos ht (dj_sinh_pos ht)) ht
  have h' : 0 < t * Real.cosh t - Real.sinh t := h
  linarith

/-- `t cosh t - sinh t ≤ t² sinh t` for `t ≥ 0`. -/
private lemma dj_upper {t : ℝ} (ht : 0 ≤ t) :
    t * Real.cosh t - Real.sinh t ≤ t * t * Real.sinh t := by
  have h := dj_nonneg (f := fun t => t * t * Real.sinh t + Real.sinh t - t * Real.cosh t)
    (f' := fun t => t * Real.sinh t + t * t * Real.cosh t) (by simp)
    (fun t => (((((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).fun_mul
      (Real.hasDerivAt_sinh t)).fun_add (Real.hasDerivAt_sinh t)).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv (by ring))
    (fun t ht => add_nonneg (mul_nonneg ht.le (dj_sinh_pos ht).le)
      (mul_nonneg (mul_nonneg ht.le ht.le) (Real.cosh_pos t).le)) ht
  have h' : 0 ≤ t * t * Real.sinh t + Real.sinh t - t * Real.cosh t := h
  linarith

private lemma dj_cosh_ge {t : ℝ} (ht : 0 ≤ t) : 1 + t * t / 2 ≤ Real.cosh t := by
  have h := dj_nonneg (f := fun t => Real.cosh t - t * t / 2 - 1)
    (f' := fun t => Real.sinh t - t) (by simp)
    (fun t => (((Real.hasDerivAt_cosh t).fun_sub
      (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2)).sub_const 1).congr_deriv
      (by ring))
    (fun t ht => sub_nonneg.2 (Real.self_le_sinh_iff.2 ht.le)) ht
  have h' : 0 ≤ Real.cosh t - t * t / 2 - 1 := h
  linarith

private lemma dj_sinh_ge {t : ℝ} (ht : 0 ≤ t) : t + t * t * t / 6 ≤ Real.sinh t := by
  have h := dj_nonneg (f := fun t => Real.sinh t - t - t * t * t / 6)
    (f' := fun t => Real.cosh t - (1 + t * t / 2)) (by simp)
    (fun t => (((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).fun_sub
      ((((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).fun_mul
        (hasDerivAt_id' t)).div_const 6)).congr_deriv (by ring))
    (fun t ht => sub_nonneg.2 (dj_cosh_ge ht.le)) ht
  have h' : 0 ≤ Real.sinh t - t - t * t * t / 6 := h
  linarith

private lemma dj_mix {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.sinh t - t * Real.cosh t + t * t * t * Real.cosh t / 3 := by
  have h := dj_nonneg
    (f := fun t => Real.sinh t - t * Real.cosh t + t * t * t * Real.cosh t / 3)
    (f' := fun t => t * (t * Real.cosh t - Real.sinh t) + t * t * t * Real.sinh t / 3) (by simp)
    (fun t => (((Real.hasDerivAt_sinh t).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t))).fun_add
      (((((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).fun_mul
        (hasDerivAt_id' t)).fun_mul (Real.hasDerivAt_cosh t)).div_const 3)).congr_deriv
      (by ring))
    (fun t ht => by
      have h1 := dj_sinh_lt ht
      have h2 := dj_sinh_pos ht
      have h3 : 0 ≤ t * (t * Real.cosh t - Real.sinh t) :=
        mul_nonneg ht.le (by linarith)
      have h4 : 0 ≤ t * t * t * Real.sinh t :=
        mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) ht.le) h2.le
      show 0 ≤ t * (t * Real.cosh t - Real.sinh t) + t * t * t * Real.sinh t / 3
      linarith) ht
  exact h

/-- The inequality behind concavity: `2 t² cosh t ≤ sinh² t cosh t + t sinh t`. -/
private lemma dj_key {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.sinh t * Real.sinh t * Real.cosh t + t * Real.sinh t
      - 2 * (t * t) * Real.cosh t := by
  have hs := dj_sinh_ge ht
  have hm := dj_mix ht
  have h3 : 0 ≤ t * t * t := mul_nonneg (mul_nonneg ht ht) ht
  have h0 : 0 ≤ t + t * t * t / 6 := by linarith
  have h1 := mul_self_le_mul_self h0 hs
  have h2 := mul_self_nonneg (t * t * t)
  have hsq : t * t + t * t * t * t / 3 ≤ Real.sinh t * Real.sinh t := by
    have e : (t + t * t * t / 6) * (t + t * t * t / 6)
        = t * t + t * t * t * t / 3 + t * t * t * (t * t * t) / 36 := by ring
    rw [e] at h1
    linarith
  have a := mul_nonneg (Real.cosh_pos t).le (sub_nonneg.2 hsq)
  have b := mul_nonneg ht hm
  have e : Real.sinh t * Real.sinh t * Real.cosh t + t * Real.sinh t
      - 2 * (t * t) * Real.cosh t
      = Real.cosh t * (Real.sinh t * Real.sinh t - (t * t + t * t * t * t / 3))
        + t * (Real.sinh t - t * Real.cosh t + t * t * t * Real.cosh t / 3) := by ring
  rw [e]
  exact add_nonneg a b

private lemma dj_g_eq {t : ℝ} (ht : 0 < t) :
    t * (Real.cosh t / Real.sinh t) - 1 = (t * Real.cosh t - Real.sinh t) / Real.sinh t := by
  have hS := (dj_sinh_pos ht).ne'
  rw [sub_div, div_self hS, mul_div_assoc]

private lemma dj_g_pos {t : ℝ} (ht : 0 < t) :
    0 < t * (Real.cosh t / Real.sinh t) - 1 := by
  rw [dj_g_eq ht]
  exact div_pos (sub_pos.2 (dj_sinh_lt ht)) (dj_sinh_pos ht)

private lemma dj_g_le {t : ℝ} (ht : 0 < t) :
    t * (Real.cosh t / Real.sinh t) - 1 ≤ t * t := by
  rw [dj_g_eq ht, div_le_iff₀ (dj_sinh_pos ht)]
  exact dj_upper ht.le

private lemma dj_deriv_alg {t S C : ℝ} (hS : S ≠ 0) (hc : C * C = S * S + 1) :
    1 * (C / S) + t * ((S * S - C * C) / S ^ 2) = (S * C - t) / (S * S) := by
  rw [hc]
  field_simp
  ring

private lemma dj_g_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => t * (Real.cosh t / Real.sinh t) - 1)
      ((Real.sinh t * Real.cosh t - t) / (Real.sinh t * Real.sinh t)) t := by
  have hS := (dj_sinh_pos ht).ne'
  have h := ((hasDerivAt_id' t).fun_mul
    ((Real.hasDerivAt_cosh t).fun_div (Real.hasDerivAt_sinh t) hS)).sub_const 1
  exact h.congr_deriv (dj_deriv_alg hS (dj_cosh_mul_self t))

private lemma dj_num_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t * Real.cosh t - t := by
  have h1 : t < Real.sinh t := Real.self_lt_sinh_iff.2 ht
  have h2 := Real.one_le_cosh t
  have h3 := mul_le_mul_of_nonneg_left h2 (dj_sinh_pos ht).le
  linarith

private lemma dj_q_deriv {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun t => (Real.sinh t * Real.cosh t - t)
      / (Real.sinh t * Real.sinh t * (2 * t))) d t := by
  have hS := dj_sinh_pos ht
  have hne : Real.sinh t * Real.sinh t * (2 * t) ≠ 0 :=
    (mul_pos (mul_pos hS hS) (mul_pos two_pos ht)).ne'
  have h := (((Real.hasDerivAt_sinh t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
    (hasDerivAt_id' t)).fun_div
    (((Real.hasDerivAt_sinh t).fun_mul (Real.hasDerivAt_sinh t)).fun_mul
      ((hasDerivAt_id' t).const_mul 2)) hne
  refine ⟨_, ?_, h⟩
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hc := dj_cosh_mul_self t
  have m := mul_nonneg hS.le (dj_key ht.le)
  have key : (Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1)
        * (Real.sinh t * Real.sinh t * (2 * t))
      - (Real.sinh t * Real.cosh t - t)
        * ((Real.cosh t * Real.sinh t + Real.sinh t * Real.cosh t) * (2 * t)
          + Real.sinh t * Real.sinh t * (2 * 1))
      = -2 * (Real.sinh t * (Real.sinh t * Real.sinh t * Real.cosh t + t * Real.sinh t
        - 2 * (t * t) * Real.cosh t)) := by
    linear_combination (-2 * t * Real.sinh t * Real.sinh t) * hc
  linarith [key, m]

private lemma dj_q_anti : AntitoneOn (fun t => (Real.sinh t * Real.cosh t - t)
      / (Real.sinh t * Real.sinh t * (2 * t))) (Ioi (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    obtain ⟨d, _, h⟩ := dj_q_deriv (mem_Ioi.1 hx)
    exact h.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    obtain ⟨d, _, h⟩ := dj_q_deriv (mem_Ioi.1 hx)
    exact h.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    obtain ⟨d, hd, h⟩ := dj_q_deriv (mem_Ioi.1 hx)
    rw [h.deriv]
    exact hd

private lemma dj_Jfun_zero : Jfun 0 = 0 := by
  simp [Jfun]

private lemma dj_Jfun_of_pos {u : ℝ} (hu : 0 < u) :
    Jfun u = Real.sqrt u * (Real.cosh (Real.sqrt u) / Real.sinh (Real.sqrt u)) - 1 := by
  simp [Jfun, not_le.2 hu]

private lemma dj_Jfun_le {u : ℝ} (hu : 0 ≤ u) : Jfun u ≤ u := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h, dj_Jfun_zero]
  · rw [dj_Jfun_of_pos h]
    have h1 := dj_g_le (Real.sqrt_pos.2 h)
    rwa [Real.mul_self_sqrt hu] at h1

private lemma dj_Jfun_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt Jfun ((Real.sinh (Real.sqrt u) * Real.cosh (Real.sqrt u) - Real.sqrt u)
      / (Real.sinh (Real.sqrt u) * Real.sinh (Real.sqrt u) * (2 * Real.sqrt u))) u := by
  have h1 := HasDerivAt.comp u (dj_g_deriv (Real.sqrt_pos.2 hu)) (Real.hasDerivAt_sqrt hu.ne')
  rw [div_mul_div_comm, mul_one] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact dj_Jfun_of_pos hv

private lemma dj_lambdaStar_pos (n : ℕ) (hn : 5 ≤ n) : 0 < lambdaStar n := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
    have hsq : Real.sqrt ((n : ℝ) - 1) < (n : ℝ) := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  have hs : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  unfold lambdaStar
  exact div_pos (mul_pos two_pos hs) hpos

/-- Final algebra of the second-moment bound, with `P = R²`, `D = Δ²`. -/
private lemma dj_moment_alg {b I P m D : ℝ} (hb : 1 ≤ b) (hI : 0 ≤ I) (hP : 0 ≤ P)
    (hm : 0 ≤ m) (hIP : I ≤ P) (hCS : I * I ≤ b * (P * m)) (hD : P + m ≤ D) :
    I ≤ (b / (1 + b)) * D := by
  have hb0 : 0 < b := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hD0 : 0 ≤ D := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1b]
  by_cases hcase : P * (1 + b) ≤ b * D
  · exact le_trans (mul_le_mul_of_nonneg_right hIP h1b.le) hcase
  · have hcase' : 0 ≤ P * (1 + b) - b * D := by linarith [not_le.1 hcase]
    have hbD : D ≤ b * D := by
      have := mul_le_mul_of_nonneg_right hb hD0
      linarith
    have hcase2 : 0 ≤ P * (1 + b) - D := by linarith
    rw [mul_self_le_mul_self_iff (mul_nonneg hI h1b.le) (mul_nonneg hb0.le hD0)]
    have hmD : b * (P * m) ≤ b * (P * (D - P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hP) hb0.le
    have h2 : I * I * ((1 + b) * (1 + b)) ≤ b * (P * (D - P)) * ((1 + b) * (1 + b)) :=
      mul_le_mul_of_nonneg_right (le_trans hCS hmD) (mul_pos h1b h1b).le
    have h3 := mul_nonneg hb0.le (mul_nonneg hcase' hcase2)
    have e : b * D * (b * D) - b * (P * (D - P)) * ((1 + b) * (1 + b))
        = b * ((P * (1 + b) - b * D) * (P * (1 + b) - D)) := by ring
    have e2 : I * (1 + b) * (I * (1 + b)) = I * I * ((1 + b) * (1 + b)) := by ring
    rw [e2]
    linarith

private lemma dj_exp_ge : (28 : ℝ) ≤ Real.exp 3.367 := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (1.434 : ℝ) ≤ Real.exp 0.367 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 0.367) (by norm_num)
    norm_num at this ⊢
    linarith
  have e : Real.exp 3.367 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 0.367) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    norm_num
  have h3 : (2.718 : ℝ) * 2.718 ≤ Real.exp 1 * Real.exp 1 :=
    mul_le_mul h1 h1 (by norm_num) (by linarith)
  have h4 : (2.718 : ℝ) * 1.434 ≤ Real.exp 1 * Real.exp 0.367 :=
    mul_le_mul h1 h2 (by norm_num) (by linarith)
  have h5 : (2.718 : ℝ) * 2.718 * (2.718 * 1.434)
      ≤ Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 0.367) :=
    mul_le_mul h3 h4 (by norm_num) (mul_nonneg (by linarith) (by linarith))
  rw [e]
  refine le_trans ?_ h5
  norm_num

private lemma dj_num_check : 3.367 * Real.cosh 3.367 < 3.376 * Real.sinh 3.367 := by
  have hE := dj_exp_ge
  have he : 0 < Real.exp (-3.367) := Real.exp_pos _
  have hm : Real.exp 3.367 * Real.exp (-3.367) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 := mul_le_mul_of_nonneg_right hE he.le
  rw [hm] at h1
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

/-- `J(u) ≥ 0` for all `u : ℝ`, and `J(u) > 0` for `u > 0`. -/
theorem Jfun_nonneg (u : ℝ) : 0 ≤ Jfun u := by
  rcases le_or_gt u 0 with h | h
  · simp [Jfun, h]
  · rw [dj_Jfun_of_pos h]
    exact (dj_g_pos (Real.sqrt_pos.2 h)).le

theorem Jfun_pos {u : ℝ} (hu : 0 < u) : 0 < Jfun u := by
  rw [dj_Jfun_of_pos hu]
  exact dj_g_pos (Real.sqrt_pos.2 hu)

/-- `J` is continuous on `[0, ∞)`. -/
theorem Jfun_continuousOn : ContinuousOn Jfun (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.1 hx) with h | h
  · subst h
    have ht : Tendsto Jfun (nhdsWithin (0 : ℝ) (Ici 0)) (nhds 0) := by
      refine squeeze_zero' (g := fun u : ℝ => u) (Eventually.of_forall Jfun_nonneg) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact dj_Jfun_le hu
      · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    show Tendsto Jfun (nhdsWithin (0 : ℝ) (Ici 0)) (nhds (Jfun 0))
    rw [dj_Jfun_zero]
    exact ht
  · exact (dj_Jfun_deriv h).continuousAt.continuousWithinAt

/-- `J` is strictly increasing on `[0, ∞)`. -/
theorem Jfun_strictMonoOn : StrictMonoOn Jfun (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) Jfun_continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have ht := Real.sqrt_pos.2 hx0
  have hS := dj_sinh_pos ht
  rw [(dj_Jfun_deriv hx0).deriv]
  exact div_pos (dj_num_pos ht) (mul_pos (mul_pos hS hS) (mul_pos two_pos ht))

/-- `J` is concave on `[0, ∞)`. -/
theorem Jfun_concaveOn : ConcaveOn ℝ (Ici 0) Jfun := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Jfun_continuousOn ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    exact (dj_Jfun_deriv hx0).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    rw [(dj_Jfun_deriv hx0).deriv, (dj_Jfun_deriv hy0).deriv]
    exact dj_q_anti (mem_Ioi.2 (Real.sqrt_pos.2 hx0)) (mem_Ioi.2 (Real.sqrt_pos.2 hy0))
      (Real.sqrt_le_sqrt hxy)

/-- Unique existence of `t_n > 0` solving `t_n coth t_n = (n + √(n-1)) / (n - √(n-1))` for `n ≥ 5`. -/
theorem existsUnique_tn (n : ℕ) (hn : 5 ≤ n) :
    ∃! t : ℝ, 0 < t ∧ Jfun (t ^ 2) = lambdaStar n := by
  have hL := dj_lambdaStar_pos n hn
  have hT : 0 < lambdaStar n + 2 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => Jfun (t ^ 2)) (Icc 0 (lambdaStar n + 2)) :=
    Jfun_continuousOn.comp (continuous_pow 2).continuousOn
      (fun t _ => mem_Ici.2 (sq_nonneg t))
  have hz : Jfun ((0 : ℝ) ^ 2) = 0 := by
    rw [zero_pow two_ne_zero, dj_Jfun_zero]
  have hlow : Jfun ((0 : ℝ) ^ 2) ≤ lambdaStar n := by
    rw [hz]
    exact hL.le
  have hhigh : lambdaStar n ≤ Jfun ((lambdaStar n + 2) ^ 2) := by
    rw [dj_Jfun_of_pos (pow_pos hT 2), Real.sqrt_sq hT.le]
    have hS := dj_sinh_pos hT
    have h1 : 1 ≤ Real.cosh (lambdaStar n + 2) / Real.sinh (lambdaStar n + 2) := by
      rw [le_div_iff₀ hS, one_mul]
      exact (Real.sinh_lt_cosh _).le
    have h2 := mul_le_mul_of_nonneg_left h1 hT.le
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT.le hcont (mem_Icc.2 ⟨hlow, hhigh⟩)
  have hft' : Jfun (t ^ 2) = lambdaStar n := hft
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le (mem_Icc.1 ht).1 with h | h
    · exfalso
      rw [← h, hz] at hft'
      linarith
    · exact h
  refine ⟨t, ⟨ht0, hft'⟩, ?_⟩
  rintro s ⟨hs, hJs⟩
  have hsq : s ^ 2 = t ^ 2 :=
    Jfun_strictMonoOn.injOn (mem_Ici.2 (sq_nonneg s)) (mem_Ici.2 (sq_nonneg t))
      (hJs.trans hft'.symm)
  have hprod : (s - t) * (s + t) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hprod with h | h
  · linarith
  · linarith

/-- **Scale-free second-moment bound `\eqref{eq:diam_6}`:**
For any probability measure `μ`, nonnegative weight `W` with `∫ W dμ = 1` and `∫ W² dμ = b ≥ 1`,
and nonnegative measurable `r` bounded by `R` with `R² + ∫ r² dμ ≤ Δ²`:
`∫ W r² dμ ≤ (b / (1 + b)) Δ²`. -/
theorem second_moment_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ]
    {W r : α → ℝ} {b R Δ : ℝ}
    (hW_nonneg : ∀ s, 0 ≤ W s)
    (hW_int : Integrable W μ)
    (hW_sq_int : Integrable (fun s => W s ^ 2) μ)
    (hW_one : ∫ s, W s ∂μ = 1)
    (hW_sq : ∫ s, W s ^ 2 ∂μ = b)
    (hb : 1 ≤ b)
    (hr_nonneg : ∀ s, 0 ≤ r s)
    (hr_le : ∀ s, r s ≤ R)
    (hr_sq_int : Integrable (fun s => r s ^ 2) μ)
    (hr_fourth_int : Integrable (fun s => r s ^ 4) μ)
    (hWr_int : Integrable (fun s => W s * r s ^ 2) μ)
    (_hR_nonneg : 0 ≤ R)
    (_hΔ_nonneg : 0 ≤ Δ)
    (hRm : R ^ 2 + ∫ s, r s ^ 2 ∂μ ≤ Δ ^ 2) :
    ∫ s, W s * r s ^ 2 ∂μ ≤ (b / (1 + b)) * Δ ^ 2 := by
  have hr2 : ∀ s, r s ^ 2 ≤ R ^ 2 := fun s => pow_le_pow_left₀ (hr_nonneg s) (hr_le s) 2
  have hI0 : 0 ≤ ∫ s, W s * r s ^ 2 ∂μ :=
    integral_nonneg (fun s => mul_nonneg (hW_nonneg s) (sq_nonneg (r s)))
  have hm0 : 0 ≤ ∫ s, r s ^ 2 ∂μ := integral_nonneg (fun s => sq_nonneg (r s))
  have hIR : ∫ s, W s * r s ^ 2 ∂μ ≤ R ^ 2 := by
    have h : ∫ s, W s * r s ^ 2 ∂μ ≤ ∫ s, W s * R ^ 2 ∂μ :=
      integral_mono hWr_int (hW_int.mul_const (R ^ 2))
        (fun s => mul_le_mul_of_nonneg_left (hr2 s) (hW_nonneg s))
    rwa [integral_mul_const, hW_one, one_mul] at h
  have h4 : ∫ s, r s ^ 4 ∂μ ≤ R ^ 2 * ∫ s, r s ^ 2 ∂μ := by
    have h : ∫ s, r s ^ 4 ∂μ ≤ ∫ s, R ^ 2 * r s ^ 2 ∂μ :=
      integral_mono hr_fourth_int (hr_sq_int.const_mul (R ^ 2)) (fun s => by
        have h1 := mul_le_mul_of_nonneg_right (hr2 s) (sq_nonneg (r s))
        have e : r s ^ 4 = r s ^ 2 * r s ^ 2 := by ring
        show r s ^ 4 ≤ R ^ 2 * r s ^ 2
        rw [e]
        exact h1)
    rwa [integral_const_mul] at h
  have hb0 : 0 < b := by linarith
  have hCS : ∀ I : ℝ, ∫ s, W s * r s ^ 2 ∂μ = I → I * I ≤ b * ∫ s, r s ^ 4 ∂μ := by
    intro I hI
    have i1 : Integrable (fun s => I ^ 2 * W s ^ 2) μ := hW_sq_int.const_mul (I ^ 2)
    have i2 : Integrable (fun s => (2 * I * b) * (W s * r s ^ 2)) μ :=
      hWr_int.const_mul (2 * I * b)
    have i3 : Integrable (fun s => b ^ 2 * r s ^ 4) μ := hr_fourth_int.const_mul (b ^ 2)
    have i12 : Integrable (fun s => I ^ 2 * W s ^ 2 - (2 * I * b) * (W s * r s ^ 2)) μ :=
      i1.sub i2
    have hnn : 0 ≤ ∫ s, (I ^ 2 * W s ^ 2 - (2 * I * b) * (W s * r s ^ 2)
        + b ^ 2 * r s ^ 4) ∂μ := by
      refine integral_nonneg (fun s => ?_)
      have e : I ^ 2 * W s ^ 2 - (2 * I * b) * (W s * r s ^ 2) + b ^ 2 * r s ^ 4
          = (I * W s - b * r s ^ 2) ^ 2 := by ring
      show 0 ≤ I ^ 2 * W s ^ 2 - (2 * I * b) * (W s * r s ^ 2) + b ^ 2 * r s ^ 4
      rw [e]
      exact sq_nonneg _
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hW_sq, hI] at hnn
    have h0 : 0 ≤ b * (b * ∫ s, r s ^ 4 ∂μ - I * I) := by
      refine le_trans hnn (le_of_eq ?_)
      ring
    have h1 := nonneg_of_mul_nonneg_right h0 hb0
    linarith
  exact dj_moment_alg hb hI0 (sq_nonneg R) hm0 hIR
    (le_trans (hCS _ rfl) (mul_le_mul_of_nonneg_left h4 hb0.le)) hRm

/-- For `b = 3n / (n + 2)` (`n ≥ 1`), `1 ≤ b` and `b / (1 + b) = 3n / (4n + 2)`. -/
theorem second_moment_ratio (n : ℕ) (hn : 1 ≤ n) :
    let b : ℝ := (3 * (n : ℝ)) / ((n : ℝ) + 2)
    1 ≤ b ∧ b / (1 + b) = (3 * (n : ℝ)) / (4 * (n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · rw [one_le_div (by linarith)]
    linarith
  · field_simp [show (n : ℝ) + 2 ≠ 0 by linarith, show 4 * (n : ℝ) + 2 ≠ 0 by linarith]
    ring

/-- **Dimension 4 certified numerical check (`\eqref{eq:diam_10}`):**
With `c_4 = 4.4` and `a_* = 50/21`:
1. `(1 - 1 / (50/21)) ^ 2 = (29 / 50) ^ 2`,
2. `0.58525 * (4.4 : ℝ) ^ 2 < (3.367 : ℝ) ^ 2`,
3. `Jfun ((3.367 : ℝ) ^ 2) < 2.376`,
4. `(2.376 : ℝ) < 50 / 21`. -/
theorem dim4_numeric_check :
    (1 - 1 / ((50 : ℝ) / 21)) ^ 2 = ((29 : ℝ) / 50) ^ 2 ∧
    (0.58525 : ℝ) * (4.4 : ℝ) ^ 2 < (3.367 : ℝ) ^ 2 ∧
    Jfun ((3.367 : ℝ) ^ 2) < (2.376 : ℝ) ∧
    (2.376 : ℝ) < (50 : ℝ) / 21 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  have ht : (0 : ℝ) < 3.367 := by norm_num
  rw [dj_Jfun_of_pos (pow_pos ht 2), Real.sqrt_sq ht.le, dj_g_eq ht,
    div_lt_iff₀ (dj_sinh_pos ht)]
  have h := dj_num_check
  linarith

end AlmostSymmetric.DiameterJ
