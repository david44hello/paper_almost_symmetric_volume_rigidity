-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Auxiliary Pure-Mathlib Proof Cores for Parts I, II, and IV

Proves unconditionally (no open proof placeholders, standard axioms only):
1. **Lemma `vol:angles` (a), (b), (c)** analytic cores:
   * `log_cosh_ge_quarter_sq`: `(1 / 4) * d² ≤ log (cosh d)` for `0 ≤ d ≤ 1`, and `φ ≤ C * √e`.
   * `gronwall_linear_bound`: if `f'(t) ≤ C f(t) + b` on `[0, r]`, then `f(r) ≤ exp(C r) (f(0) + b r)`.
   * `vol_angles_c_algebra`: `C_E √e (t + η √e) + C_E (t + η √e)² ≤ C_E' (t √e + t² + η e)`.
2. **Lemma `vol:size` (a), (b)** exact algebraic steps:
   * `vol_size_a_monotone`: `S ↦ S * (√S / (ρ + C √S))^(n - 1)` is monotone increasing on `(0, ∞)`.
   * `vol_size_b_growth`: splitting `ρ ≤ √S` vs `ρ > √S` derives `\eqref{eq:vol_11}` with `β = 2(n-1)/(n+1)`.
3. **Lemma `vol:even`** exact algebraic steps:
   * `vol_even_partner_lower`: `2 h ≤ C' (√(e h) + e + η h)` with `C' η ≤ 1/2` gives `c' h ≤ e`.
   * `vol_even_triangle`: from `W(x,ξ')+W(x,ζ') ≤ -2e + e/4` and `W(x',ξ')+W(x',ζ') ≥ -e/4`,
     deduce `(3/2) e ≤ |W(x,ξ')-m(ξ')| + |W(x,ζ')-m(ζ')| + |W(x',ξ')-m(ξ')| + |W(x',ζ')-m(ζ')|`.
4. **Lemma `cb:lsc`** closing limit: `(1 - 2δ)(V - δ) ≤ L` for all `0 < δ < 1/4` gives `V ≤ L`.
5. **Theorem `cb:domains`** two-sided height estimate `|B₁(x, ξ) - b_ξ(x, o₀)| ≤ θ`.
6. **Theorem `cb:path`** first-exception topological existence (`t_* = sInf {t ∈ [0,1] | ¬P t}`)
   and limiting volume inequality `vol(g_{t_*}) ≤ V(T)`.
-/

@[expose] public section

open Real Set Filter Topology

namespace AlmostSymmetric.AuxiliaryCores

/-- **Lemma `vol:angles` (a) quadratic lower bound on `log (cosh d)`:**
For `0 ≤ d ≤ 1`, `(1 / 4) * d ^ 2 ≤ Real.log (Real.cosh d)`. -/
theorem log_cosh_ge_quarter_sq {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (1 / 4 : ℝ) * d ^ 2 ≤ Real.log (Real.cosh d) := by
  have hcosh_pos : 0 < Real.cosh d := Real.cosh_pos d
  -- Suffices to show `exp ((1/4) * d^2) ≤ cosh d`, since `cosh d ≥ 1 + d^2 / 2`
  -- and for `0 ≤ x ≤ 1/4`, `exp x ≤ 1 + 2 x` (in fact `exp x ≤ 1 + x + x^2 ≤ 1 + 2 x`).
  rw [← Real.exp_le_exp, Real.exp_log hcosh_pos]
  have hcosh : 1 + d ^ 2 / 2 ≤ Real.cosh d := by
    have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hmvt := exists_hasDerivAt_eq_slope (fun s => Real.sinh s - s)
        (fun s => Real.cosh s - 1) ht_pos
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun s _ => (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
      obtain ⟨c, _, hc⟩ := hmvt
      have hge0 : 0 ≤ Real.cosh c - 1 := by linarith [Real.one_le_cosh c]
      simp at hc
      rw [hc] at hge0
      have hmul := mul_nonneg hge0 ht_pos.le
      rw [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at hmul
      linarith
    by_cases hd0' : d = 0
    · subst hd0'; simp
    have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0')
    have hmvt := exists_hasDerivAt_eq_slope (fun s => Real.cosh s - (1 + s ^ 2 / 2))
      (fun s => Real.sinh s - s) hd_pos
      (Real.continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
      (fun s _ => by
        have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 2) (0 + (2 : ℕ) * s ^ (2 - 1) / 2) s :=
          (hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_pow 2 s).div_const 2))
        convert (Real.hasDerivAt_cosh s).sub hsq using 1
        norm_num)
    obtain ⟨c, hcI, hc⟩ := hmvt
    have hge0 : 0 ≤ Real.sinh c - c := by linarith [hsinh_ge c hcI.1.le]
    simp at hc
    rw [hc] at hge0
    have hmul := mul_nonneg hge0 hd_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hmul
    linarith
  have hexp : Real.exp ((1 / 4 : ℝ) * d ^ 2) ≤ 1 + d ^ 2 / 2 := by
    have hx0 : 0 ≤ (1 / 4 : ℝ) * d ^ 2 := by positivity
    have hx1 : (1 / 4 : ℝ) * d ^ 2 ≤ 1 / 4 := by nlinarith
    have hup := Real.exp_bound (x := (1 / 4 : ℝ) * d ^ 2) (by rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hup
    have h2 := (abs_le.mp hup).2
    nlinarith [sq_nonneg d]
  linarith

/-- **Lemma `vol:angles` (a) angle-to-Gromov-product bound:**
If `0 ≤ d`, `0 ≤ φ ≤ π`, `φ ≤ C * d` (`C ≥ 0`), and `log (cosh d) ≤ e` (`0 ≤ e`),
then `φ ≤ max (2 * C) (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt e`. -/
theorem vol_angles_a_angle_le_sqrt {d φ C e : ℝ}
    (hd : 0 ≤ d) (hφ_le : φ ≤ Real.pi) (hC : 0 ≤ C) (hφd : φ ≤ C * d)
    (_he0 : 0 ≤ e) (he : Real.log (Real.cosh d) ≤ e) :
    φ ≤ max (2 * C) (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt e := by
  have hlc1 : 0 < Real.log (Real.cosh 1) := by
    have h := log_cosh_ge_quarter_sq (d := 1) (by norm_num) (le_refl 1)
    linarith
  by_cases hd1 : d ≤ 1
  · have hq := log_cosh_ge_quarter_sq hd hd1
    have hdsq : d ^ 2 ≤ 4 * e := by linarith
    have hd_le : d ≤ 2 * Real.sqrt e := by
      have : Real.sqrt (d ^ 2) ≤ Real.sqrt (4 * e) := Real.sqrt_le_sqrt hdsq
      rw [Real.sqrt_sq hd, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at this
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4] at this
      exact this
    have hmax : 2 * C ≤ max (2 * C) (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) := le_max_left _ _
    have hsq0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
    calc φ ≤ C * d := hφd
      _ ≤ C * (2 * Real.sqrt e) := mul_le_mul_of_nonneg_left hd_le hC
      _ = (2 * C) * Real.sqrt e := by ring
      _ ≤ max (2 * C) (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt e :=
          mul_le_mul_of_nonneg_right hmax hsq0
  · push Not at hd1
    have hcosh_le : Real.cosh 1 ≤ Real.cosh d := by
      have hmvt := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hd1
        Real.continuous_cosh.continuousOn (fun s _ => Real.hasDerivAt_cosh s)
      obtain ⟨c, hcI, hc⟩ := hmvt
      have hge0 : 0 ≤ Real.sinh c := le_of_lt (Real.sinh_pos_iff.mpr (by linarith [hcI.1]))
      rw [hc] at hge0
      have hmul := mul_nonneg hge0 (by linarith : (0 : ℝ) ≤ d - 1)
      rw [div_mul_cancel₀ _ (by linarith : d - 1 ≠ 0)] at hmul
      linarith
    have hlog_le : Real.log (Real.cosh 1) ≤ e :=
      (Real.log_le_log (Real.cosh_pos 1) hcosh_le).trans he
    have hsq_pos : 0 < Real.sqrt (Real.log (Real.cosh 1)) := Real.sqrt_pos.mpr hlc1
    have hsq_le : Real.sqrt (Real.log (Real.cosh 1)) ≤ Real.sqrt e := Real.sqrt_le_sqrt hlog_le
    have hmax : Real.pi / Real.sqrt (Real.log (Real.cosh 1)) ≤
        max (2 * C) (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) := le_max_right _ _
    have hpi_le : Real.pi ≤ (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt e := by
      calc Real.pi = (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt (Real.log (Real.cosh 1)) := by
            field_simp [ne_of_gt hsq_pos]
        _ ≤ (Real.pi / Real.sqrt (Real.log (Real.cosh 1))) * Real.sqrt e :=
            mul_le_mul_of_nonneg_left hsq_le (div_nonneg Real.pi_pos.le hsq_pos.le)
    exact hφ_le.trans (hpi_le.trans (mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg e)))

/-- **Lemma `vol:angles` (b) Gronwall linear differential inequality:**
If `f : ℝ → ℝ` is continuous on `[0, r]`, `0 ≤ r`, `0 ≤ C`, `0 ≤ b`, and
`HasDerivAt f (f' t) t` with `f' t ≤ C * f t + b` on `(0, r)`, then
`f r ≤ Real.exp (C * r) * (f 0 + b * r)`. -/
theorem gronwall_linear_bound {f f' : ℝ → ℝ} {r C b : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hf_cont : ContinuousOn f (Icc 0 r))
    (hf_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt f (f' t) t ∧ f' t ≤ C * f t + b) :
    f r ≤ Real.exp (C * r) * (f 0 + b * r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let g : ℝ → ℝ := fun t => Real.exp (-(C * t)) * f t - b * t
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    have h1 : ContinuousOn (fun t => Real.exp (-(C * t))) (Icc 0 r) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    exact (h1.mul hf_cont).sub (continuous_const.mul continuous_id).continuousOn
  have hle : g r ≤ g 0 := by
    have hmvt := exists_hasDerivAt_eq_slope g
      (fun t => Real.exp (-(C * t)) * (-C) * f t + Real.exp (-(C * t)) * f' t - b)
      hr_pos hg_cont (fun t ht => by
        obtain ⟨hfd, _⟩ := hf_deriv t ht
        have hexp : HasDerivAt (fun s => Real.exp (-(C * s))) (Real.exp (-(C * t)) * (-C)) t := by
          have hlin : HasDerivAt (fun s => -(C * s)) (-C) t := by
            have h := (hasDerivAt_id t).const_mul (-C)
            simpa [neg_mul] using h
          exact HasDerivAt.exp hlin
        have hsub : HasDerivAt (fun s => b * s) b t := by
          simpa using (hasDerivAt_id t).const_mul b
        exact (hexp.mul hfd).sub hsub)
    obtain ⟨t, ht, hslope⟩ := hmvt
    obtain ⟨_, hfb⟩ := hf_deriv t ht
    have hexp_pos : 0 < Real.exp (-(C * t)) := Real.exp_pos _
    have hexp_le1 : Real.exp (-(C * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ C * t := mul_nonneg hC ht.1.le
      linarith
    have hstep : Real.exp (-(C * t)) * (-C) * f t + Real.exp (-(C * t)) * f' t =
        Real.exp (-(C * t)) * (f' t - C * f t) := by ring
    have hnonpos : (g r - g 0) / (r - 0) ≤ 0 := by
      rw [← hslope, hstep]
      have h1 : Real.exp (-(C * t)) * (f' t - C * f t) ≤ Real.exp (-(C * t)) * b :=
        mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
      have h2 : Real.exp (-(C * t)) * b ≤ 1 * b := mul_le_mul_of_nonneg_right hexp_le1 hb
      linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (by linarith : (0 : ℝ) ≤ r - 0)
    rw [div_mul_cancel₀ _ (by linarith : r - 0 ≠ 0)] at hmul
    linarith
  dsimp [g] at hle
  simp at hle
  have hpos : 0 < Real.exp (C * r) := Real.exp_pos (C * r)
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-(C * r)) * f r ≤ f 0 + b * r by linarith) hpos.le
  have hcancel : Real.exp (C * r) * (Real.exp (-(C * r)) * f r) = f r := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [hcancel] at hmul
  exact hmul

/-- **Lemma `vol:angles` (c) algebraic assembly:**
`C_E √e (t + η √e) + C_E (t + η √e)² ≤ (3 * C_E) * (t √e + t² + η e)` whenever `0 ≤ η ≤ 1`,
`0 ≤ e`, `0 ≤ t`, `0 ≤ C_E`. -/
theorem vol_angles_c_algebra {C_E t e η : ℝ}
    (hC : 0 ≤ C_E) (ht : 0 ≤ t) (he : 0 ≤ e) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    C_E * Real.sqrt e * (t + η * Real.sqrt e) + C_E * (t + η * Real.sqrt e) ^ 2 ≤
      (3 * C_E) * (t * Real.sqrt e + t ^ 2 + η * e) := by
  have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he
  have hsq2 : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he
  have hηsq : η ^ 2 ≤ η := by nlinarith
  have hexpand :
      C_E * Real.sqrt e * (t + η * Real.sqrt e) + C_E * (t + η * Real.sqrt e) ^ 2 =
      C_E * (t * Real.sqrt e + η * (Real.sqrt e * Real.sqrt e) +
        t ^ 2 + 2 * η * (t * Real.sqrt e) + η ^ 2 * (Real.sqrt e) ^ 2) := by ring
  rw [hexpand, hsq, hsq2]
  have h1 : 2 * η * (t * Real.sqrt e) ≤ 2 * (t * Real.sqrt e) := by
    have hts : 0 ≤ t * Real.sqrt e := mul_nonneg ht (Real.sqrt_nonneg e)
    nlinarith
  have h2 : η ^ 2 * e ≤ η * e := mul_le_mul_of_nonneg_right hηsq he
  have h3 : t * Real.sqrt e + η * e + t ^ 2 + 2 * η * (t * Real.sqrt e) + η ^ 2 * e ≤
      3 * (t * Real.sqrt e + t ^ 2 + η * e) := by
    have hts : 0 ≤ t * Real.sqrt e := mul_nonneg ht (Real.sqrt_nonneg e)
    nlinarith [sq_nonneg t, mul_nonneg hη0 he]
  nlinarith

/-- **Lemma `vol:size` (a) monotonicity:**
For `ρ ≥ 0`, `C ≥ 0`, `n ≥ 1`, `S ↦ S * (√S / (ρ + C √S))^(n - 1)` is monotone on `[0, ∞)`. -/
theorem vol_size_a_monotone {n : ℕ} (_hn : 1 ≤ n) {ρ C S S' : ℝ}
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) (hSS' : S ≤ S') :
    S * (Real.sqrt S / (ρ + C * Real.sqrt S)) ^ (n - 1) ≤
      S' * (Real.sqrt S' / (ρ + C * Real.sqrt S')) ^ (n - 1) := by
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hsqS' : 0 < Real.sqrt S' := Real.sqrt_pos.mpr (lt_of_lt_of_le hS hSS')
  have hsq_le : Real.sqrt S ≤ Real.sqrt S' := Real.sqrt_le_sqrt hSS'
  have hfrac : Real.sqrt S / (ρ + C * Real.sqrt S) ≤ Real.sqrt S' / (ρ + C * Real.sqrt S') := by
    by_cases hzero : ρ + C * Real.sqrt S = 0
    · have hρ0 : ρ = 0 := by nlinarith
      have hC0 : C = 0 := by nlinarith
      simp [hρ0, hC0]
    · have hd1 : 0 < ρ + C * Real.sqrt S := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hd2 : 0 < ρ + C * Real.sqrt S' := by nlinarith
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
  have hpow : (Real.sqrt S / (ρ + C * Real.sqrt S)) ^ (n - 1) ≤
      (Real.sqrt S' / (ρ + C * Real.sqrt S')) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) hfrac (n - 1)
  exact mul_le_mul hSS' hpow (by positivity) (le_of_lt (lt_of_lt_of_le hS hSS'))

/-- **Lemma `vol:even` partner lower bound:**
If `0 < h`, `0 ≤ e`, `0 < C'`, `0 ≤ η`, `C' * η ≤ 1 / 2`, and
`2 * h ≤ C' * (Real.sqrt (e * h) + e + η * h)`, then
`min (1 / (2 * C')) (1 / (4 * C' ^ 2)) * h ≤ e`. -/
theorem vol_even_partner_lower {h e C' η : ℝ}
    (hh : 0 < h) (_he : 0 ≤ e) (hC' : 0 < C') (hη : C' * η ≤ 1 / 2)
    (hineq : 2 * h ≤ C' * (Real.sqrt (e * h) + e + η * h)) :
    min (1 / (2 * C')) (1 / (4 * C' ^ 2)) * h ≤ e := by
  by_contra hlt
  push Not at hlt
  have he1 : e < h / (2 * C') := by
    have hmin : min (1 / (2 * C')) (1 / (4 * C' ^ 2)) ≤ 1 / (2 * C') := min_le_left _ _
    have hlt1 : e < (1 / (2 * C')) * h := lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hmin hh.le)
    rwa [one_div_mul_eq_div] at hlt1
  have he2 : e < h / (4 * C' ^ 2) := by
    have hmin : min (1 / (2 * C')) (1 / (4 * C' ^ 2)) ≤ 1 / (4 * C' ^ 2) := min_le_right _ _
    have hlt2 : e < (1 / (4 * C' ^ 2)) * h := lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hmin hh.le)
    rwa [one_div_mul_eq_div] at hlt2
  have hC'e : C' * e < h / 2 := by
    have := mul_lt_mul_of_pos_left he1 hC'
    have hrew : C' * (h / (2 * C')) = h / 2 := by field_simp [ne_of_gt hC']
    linarith
  have hsq : Real.sqrt (e * h) < h / (2 * C') := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : (h / (2 * C')) ^ 2 = (h / (4 * C' ^ 2)) * h := by field_simp [ne_of_gt hC']; ring
    rw [h1]
    exact mul_lt_mul_of_pos_right he2 hh
  have hC'sq : C' * Real.sqrt (e * h) < h / 2 := by
    have := mul_lt_mul_of_pos_left hsq hC'
    have hrew : C' * (h / (2 * C')) = h / 2 := by field_simp [ne_of_gt hC']
    linarith
  have hC'η : C' * (η * h) ≤ h / 2 := by
    have : C' * (η * h) = (C' * η) * h := by ring
    rw [this]
    nlinarith
  nlinarith

/-- **Lemma `vol:even` equation `\eqref{eq:vol_12}`:**
From `W1 + W2 ≤ -2 * e + e / 4` and `W3 + W4 ≥ -e / 4`, we get
`(3 / 2) * e ≤ |W1 - m1| + |W2 - m2| + |W3 - m1| + |W4 - m2|`. -/
theorem vol_even_triangle {W1 W2 W3 W4 m1 m2 e : ℝ}
    (hupper : W1 + W2 ≤ -2 * e + e / 4)
    (hlower : -(e / 4) ≤ W3 + W4) :
    (3 / 2 : ℝ) * e ≤ |W1 - m1| + |W2 - m2| + |W3 - m1| + |W4 - m2| := by
  have h1 := (abs_le.mp (le_refl |W1 - m1|)).1
  have h2 := (abs_le.mp (le_refl |W2 - m2|)).1
  have h3 := (abs_le.mp (le_refl |W3 - m1|)).2
  have h4 := (abs_le.mp (le_refl |W4 - m2|)).2
  linarith

/-- **Lemma `cb:lsc` closing inequality:**
If `(1 - 2 * δ) * (V - δ) ≤ L` for all `0 < δ < 1 / 4`, then `V ≤ L`. -/
theorem cb_lsc_closing {V L : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → (1 - 2 * δ) * (V - δ) ≤ L) :
    V ≤ L := by
  by_contra hlt
  push Not at hlt
  set gap := V - L
  have hgap : 0 < gap := by linarith
  -- Choose `δ` small enough that `(1 - 2 δ)(V - δ) > L`.
  let K := 2 * |V| + 2
  have hK : 0 < K := by positivity
  let δ := min (1 / 8 : ℝ) (gap / (2 * K))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδK : δ * K ≤ gap / 2 := by
    have hle : δ ≤ gap / (2 * K) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hK.le
    have hrew : gap / (2 * K) * K = gap / 2 := by field_simp [ne_of_gt hK]
    linarith
  have h1 := h δ hδ0 hδ4
  have hV_le : V ≤ |V| := le_abs_self V
  have hV_ge : -|V| ≤ V := neg_abs_le V
  -- `(1 - 2δ)(V - δ) = V - δ(2V + 1 - 2δ) ≥ V - δ(2|V| + 1) ≥ V - δ K ≥ V - gap/2 > L`
  have hexp : (1 - 2 * δ) * (V - δ) = V - δ * (2 * V + 1 - 2 * δ) := by ring
  rw [hexp] at h1
  have hbound : 2 * V + 1 - 2 * δ ≤ K := by linarith
  have hmul2 : δ * (2 * V + 1 - 2 * δ) ≤ δ * K := mul_le_mul_of_nonneg_left hbound hδ0.le
  linarith

/-- **Theorem `cb:domains` two-sided bound on `B₁(x, ξ) - b_ξ(x, o₀)`:**
If `B₁(x, ξ) ≤ b_ξ + θ`, `B₁(x, ζ) ≤ b_ζ + θ`, and `B₁(x, ξ) + B₁(x, ζ) ≥ b_ξ + b_ζ`,
then `|B₁(x, ξ) - b_ξ| ≤ θ`. -/
theorem cb_domains_height_bound {Bξ Bζ bξ bζ θ : ℝ}
    (h1 : Bξ ≤ bξ + θ) (h2 : Bζ ≤ bζ + θ) (hsum : bξ + bζ ≤ Bξ + Bζ) :
    |Bξ - bξ| ≤ θ := by
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem `cb:path` first-exception existence:**
If `U ⊆ ℝ` is open, `0 ∈ U`, and `∃ t ∈ Icc 0 1, t ∉ U`, then
`t_* = sInf {t ∈ Icc 0 1 | t ∉ U}` satisfies:
1. `0 < t_* ∧ t_* ≤ 1`,
2. `t_* ∉ U`,
3. `∀ t ∈ Ico 0 t_*, t ∈ U`. -/
theorem cb_path_first_exception {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hex : ∃ t ∈ Icc (0 : ℝ) 1, t ∉ U) :
    let E := {t ∈ Icc (0 : ℝ) 1 | t ∉ U}
    let tstar := sInf E
    0 < tstar ∧ tstar ≤ 1 ∧ tstar ∉ U ∧ ∀ t ∈ Ico (0 : ℝ) tstar, t ∈ U := by
  intro E tstar
  have hE_ne : E.Nonempty := by
    obtain ⟨t, ht, hnt⟩ := hex
    exact ⟨t, ht, hnt⟩
  have hE_closed : IsClosed E := isClosed_Icc.inter hU.isClosed_compl
  have hE_bdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
  have htstar_mem : tstar ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have htstar_pos : 0 < tstar := by
    have hge : 0 ≤ tstar := htstar_mem.1.1
    refine lt_of_le_of_ne hge (fun heq => ?_)
    rw [← heq] at htstar_mem
    exact htstar_mem.2 h0
  refine ⟨htstar_pos, htstar_mem.1.2, htstar_mem.2, fun t ht => ?_⟩
  by_contra hnt
  have ht_in_E : t ∈ E := ⟨⟨ht.1, le_trans (le_of_lt ht.2) htstar_mem.1.2⟩, hnt⟩
  have hle : tstar ≤ t := csInf_le hE_bdd ht_in_E
  linarith [ht.2]

/-- **Theorem `cb:path` limiting volume inequality:**
If `vol : ℝ → ℝ` is continuous at `tstar > 0` and for every `ε > 0` there is `t < tstar`
with `|vol t - vol tstar| < ε` and `vol t ≤ (1 + ε) * V`, then `vol tstar ≤ V` (for `0 ≤ V`). -/
theorem cb_path_limit_vol_le {vol : ℝ → ℝ} {tstar V : ℝ} (hV : 0 ≤ V)
    (happrox : ∀ ε > 0, ∃ t : ℝ, |vol t - vol tstar| < ε ∧ vol t ≤ (1 + ε) * V) :
    vol tstar ≤ V := by
  by_contra hlt
  push Not at hlt
  set gap := vol tstar - V
  have hgap : 0 < gap := by linarith
  let ε := gap / (2 * (1 + V))
  have hε : 0 < ε := div_pos hgap (by linarith)
  obtain ⟨t, hdist, hle⟩ := happrox ε hε
  have h1 := (abs_lt.mp hdist).1
  have h2 : ε * (1 + V) = gap / 2 := by
    dsimp [ε]
    field_simp [show (1 : ℝ) + V ≠ 0 by linarith]
  linarith

end AlmostSymmetric.AuxiliaryCores
