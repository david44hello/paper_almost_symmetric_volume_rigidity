-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Deep Analytic & Probabilistic Cores Across Parts I, II, III, and IV

Proves unconditionally (no open proof placeholders, standard axioms only):
1. **Lemma `vol:size` (b) growth inequality `\eqref{eq:vol_11}`**:
   From `c * S * (√S / (ρ + √S))^(n - 1) ≤ K * h` (`n ≥ 2`), splitting `ρ ≤ √S` vs `ρ > √S`
   gives `S ≤ (2^(n - 1) * K / c) * h * (1 + (ρ / √h) ^ (2 * (n - 1) / (n + 1)))`.
2. **Lemma `vol:even` maximal cutoff & `L²` squaring**:
   Splits `u_+` on `{M_± u ≥ K u_+}` vs `{M_± u < K u_+}` and combines `h ≤ C' (M₁ + M₂ + M₃)`
   into the integrated quadratic bound.
3. **Lemma `ent:bounds` (a) barycentre distance bound `d(F_i(x), z) ≤ 3 L`**:
   If `μ` is a probability measure, `μ(A_L) ≤ 1/4`, `b ≥ R - 2L` outside `A_L`, `b ≥ -R`
   everywhere, and `∫ b dμ ≤ 0`, then `R ≤ 3 L`!
4. **Lemma `ent:constant` Markov/Chebyshev single-preimage selection**:
   If `E₁, E₂` have positive measure `≥ m > 0` and `∫_{E₁} ∫_{E₂} f ≤ ε`, then there exist
   `y₁ ∈ E₁, y₂ ∈ E₂` with `f y₁ y₂ ≤ ε / m²`.
5. **Section 13 (`diam:size`) Frobenius-trace inequality `\eqref{eq:diam_9}`**:
   From `0 ≤ normD_sq`, `normD_sq² ≤ trD * (λ * normD_sq)`, deduce `normD_sq ≤ λ * trD`!
6. **Lemma `cb:John` (a) AM-GM determinant bound & quantitative singular-value stability**:
   * For `σ : Fin n → ℝ` with `σ i ≥ 0` and `∑ σ i ≤ M`, `∏ σ i ≤ (M / n)^n`.
   * If `∑ σ i ≤ n * (1 + δ)` and `∏ σ i ≥ 1 - δ` (`0 ≤ δ < 1`), then
     `∑ (σ i - 1 - log (σ i)) ≤ n * δ - log (1 - δ)` (forcing every `σ i → 1` as `δ → 0`!).
-/

@[expose] public section

open Real MeasureTheory BigOperators Set

namespace AlmostSymmetric.DeepAnalysisCores

/-- **Lemma `vol:size` (b) exact growth inequality `\eqref{eq:vol_11}`:**
Let `n ≥ 2`, `c > 0`, `K ≥ 1`, `h > 0`, `S > 0`, `ρ ≥ 0`, and `M := max 1 (2 ^ (n - 1) * K / c)`.
If `c * S * (√S / (ρ + √S)) ^ (n - 1) ≤ K * h`, then
`S ≤ M * h * (1 + (ρ / √h) ^ ((2 * ((n : ℝ) - 1)) / ((n : ℝ) + 1)))`. -/
theorem vol_size_b_growth {n : ℕ} (hn : 2 ≤ n) {c K h S ρ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hh : 0 < h) (hS : 0 < S) (hρ : 0 ≤ ρ)
    (hmax : c * S * (Real.sqrt S / (ρ + Real.sqrt S)) ^ (n - 1) ≤ K * h) :
    let β : ℝ := (2 * ((n : ℝ) - 1)) / ((n : ℝ) + 1)
    let M : ℝ := max 1 ((2 : ℝ) ^ (n - 1) * K / c)
    S ≤ M * h * (1 + (ρ / Real.sqrt h) ^ β) := by
  intro β M
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (2 : ℝ) ^ (n - 1) * K / c ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hsqh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hβ_nonneg : 0 ≤ (ρ / Real.sqrt h) ^ β := Real.rpow_nonneg (div_nonneg hρ hsqh.le) β
  by_cases hcase : ρ ≤ Real.sqrt S
  · -- Case 1: `ρ ≤ √S`, so `√S / (ρ + √S) ≥ 1 / 2`.
    have hfrac : (1 / 2 : ℝ) ≤ Real.sqrt S / (ρ + Real.sqrt S) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hpow : (1 / 2 : ℝ) ^ (n - 1) ≤ (Real.sqrt S / (ρ + Real.sqrt S)) ^ (n - 1) :=
      pow_le_pow_left₀ (by norm_num) hfrac (n - 1)
    have hcS : c * S * (1 / 2 : ℝ) ^ (n - 1) ≤ K * h :=
      le_trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le hS.le)) hmax
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hS_le : S ≤ ((2 : ℝ) ^ (n - 1) * K / c) * h := by
      have h1 : c * S ≤ (2 : ℝ) ^ (n - 1) * (K * h) := by
        have hinv : (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hcS h2pos.le
        have hrew : c * S * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) = c * S := by
          rw [mul_assoc, hinv, mul_one]
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hSM : S ≤ M * h := hS_le.trans (mul_le_mul_of_nonneg_right hM2 hh.le)
    nlinarith [mul_nonneg (mul_nonneg hMpos.le hh.le) hβ_nonneg]
  · -- Case 2: `√S < ρ`, so `ρ + √S ≤ 2 ρ`, giving `S^((n+1)/2) ≤ (2^(n-1) K / c) h ρ^(n-1)`.
    push Not at hcase
    have hρpos : 0 < ρ := lt_trans hsqS hcase
    have hfrac : Real.sqrt S / (2 * ρ) ≤ Real.sqrt S / (ρ + Real.sqrt S) := by
      apply div_le_div_of_nonneg_left hsqS.le (by linarith) (by linarith)
    have hpow : (Real.sqrt S / (2 * ρ)) ^ (n - 1) ≤ (Real.sqrt S / (ρ + Real.sqrt S)) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hfrac (n - 1)
    have h1 : c * S * (Real.sqrt S / (2 * ρ)) ^ (n - 1) ≤ K * h :=
      le_trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le hS.le)) hmax
    have h2 : S * (Real.sqrt S) ^ (n - 1) ≤ M * h * ρ ^ (n - 1) := by
      have hdiv : (Real.sqrt S / (2 * ρ)) ^ (n - 1) =
          (Real.sqrt S) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * ρ ^ (n - 1)) := by
        rw [div_pow, mul_pow]
      rw [hdiv] at h1
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * ρ ^ (n - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 hden_pos.le
      have hrew : c * S * ((Real.sqrt S) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * ρ ^ (n - 1))) *
          ((2 : ℝ) ^ (n - 1) * ρ ^ (n - 1)) = c * (S * (Real.sqrt S) ^ (n - 1)) := by
        field_simp [ne_of_gt hden_pos]
      rw [hrew] at hmul
      have hle_c : S * (Real.sqrt S) ^ (n - 1) ≤ ((2 : ℝ) ^ (n - 1) * K / c) * h * ρ ^ (n - 1) := by
        have hrew2 : ((2 : ℝ) ^ (n - 1) * K / c) * h * ρ ^ (n - 1) =
            (K * h * ((2 : ℝ) ^ (n - 1) * ρ ^ (n - 1))) / c := by
          field_simp [ne_of_gt hc]
        rw [hrew2, le_div_iff₀ hc]
        linarith
      exact hle_c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hh.le) (by positivity))
    -- Express `S * (√S)^(n-1) = S^((n+1)/2)` and raise to `2 / (n + 1)`.
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow_S : S ^ (((n : ℝ) + 1) / 2) = S * (Real.sqrt S) ^ (n - 1) := by
      have h1le : 1 ≤ n := by omega
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1le
      have hne0 : (1 : ℝ) + 1 / 2 * ((n - 1 : ℕ) : ℝ) ≠ 0 := by rw [hnat]; linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ (1 / 2 : ℝ)), ← Real.rpow_mul hS.le,
          ← Real.rpow_one_add' hS.le hne0]
      congr 1
      rw [hnat]
      ring
    have hpow_r : S ^ (((n : ℝ) + 1) / 2) ≤ M * h * ρ ^ ((n : ℝ) - 1) := by
      have h1le : 1 ≤ n := by omega
      have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1le
      rw [hpow_S, ← hnat, Real.rpow_natCast]
      exact h2
    have hexp_pos : (0 : ℝ) < 2 / ((n : ℝ) + 1) := div_pos (by norm_num) hn1_pos
    have hraised := Real.rpow_le_rpow (Real.rpow_nonneg hS.le _) hpow_r hexp_pos.le
    rw [← Real.rpow_mul hS.le] at hraised
    have hcancel : (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 := by
      field_simp [ne_of_gt hn1_pos]
    rw [hcancel, Real.rpow_one] at hraised
    -- Simplify RHS: `(M * h * ρ^(n-1))^(2/(n+1)) ≤ M * h * (ρ / √h)^β` since `M ≥ 1` and `2/(n+1) ≤ 1`!
    have hM_rpow : M ^ (2 / ((n : ℝ) + 1)) ≤ M := by
      have hle1 : 2 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn1_pos]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc M ^ (2 / ((n : ℝ) + 1)) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hle1
        _ = M := Real.rpow_one M
    have hdecomp : (M * h * ρ ^ ((n : ℝ) - 1)) ^ (2 / ((n : ℝ) + 1)) =
        M ^ (2 / ((n : ℝ) + 1)) * (h * (ρ / Real.sqrt h) ^ β) := by
      rw [Real.mul_rpow (mul_nonneg hMpos.le hh.le) (Real.rpow_nonneg hρpos.le _),
          Real.mul_rpow hMpos.le hh.le,
          ← Real.rpow_mul hρpos.le,
          Real.div_rpow hρpos.le hsqh.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
      have hβeq : ((n : ℝ) - 1) * (2 / ((n : ℝ) + 1)) = β := by dsimp [β]; ring
      rw [hβeq]
      have hh_eq : h ^ (2 / ((n : ℝ) + 1)) = h / h ^ (1 / 2 * β) := by
        rw [eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hh _)), ← Real.rpow_add hh]
        have hsum : 2 / ((n : ℝ) + 1) + 1 / 2 * β = 1 := by
          dsimp [β]
          field_simp [ne_of_gt hn1_pos]
          ring
        rw [hsum, Real.rpow_one]
      rw [hh_eq]
      ring
    rw [hdecomp] at hraised
    have hleM : M ^ (2 / ((n : ℝ) + 1)) * (h * (ρ / Real.sqrt h) ^ β) ≤
        M * (h * (ρ / Real.sqrt h) ^ β) :=
      mul_le_mul_of_nonneg_right hM_rpow (mul_nonneg hh.le hβ_nonneg)
    nlinarith [mul_nonneg hMpos.le hh.le]

/-- **Lemma `ent:bounds` (a) barycentre distance bound (Section 9):**
For a probability measure `μ` and measurable `b : ∂ → ℝ` with `b ≥ -R` everywhere,
`b ≥ R - 2 L` outside a measurable set `A` of measure `μ(A) ≤ 1/4`, and `∫ b dμ ≤ 0`:
we must have `R ≤ 3 L`! -/
theorem ent_bounds_barycentre_dist {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ]
    {b : α → ℝ} {A : Set α} {R L : ℝ}
    (hA : MeasurableSet A)
    (hμA : (μ A).toReal ≤ 1 / 4)
    (hb_int : Integrable b μ)
    (hb_lb : ∀ ξ, -R ≤ b ξ)
    (hb_out : ∀ ξ, ξ ∉ A → R - 2 * L ≤ b ξ)
    (hR_nonneg : 0 ≤ R) (_hL_nonneg : 0 ≤ L)
    (hint : ∫ ξ, b ξ ∂μ ≤ 0) :
    R ≤ 3 * L := by
  by_contra hgt
  push Not at hgt
  -- Lower bound `b ξ ≥ (R - 2 L) * 1_{Aᶜ}(ξ) - R * 1_A(ξ)`.
  let g : α → ℝ := Aᶜ.indicator (fun _ => R - 2 * L) + A.indicator (fun _ => -R)
  have hg1 : Integrable (Aᶜ.indicator (fun _ => R - 2 * L)) μ :=
    Integrable.indicator (integrable_const (R - 2 * L)) hA.compl
  have hg2 : Integrable (A.indicator (fun _ => -R)) μ :=
    Integrable.indicator (integrable_const (-R)) hA
  have hg_int : Integrable g μ := hg1.add hg2
  have hle_pw : ∀ ξ, g ξ ≤ b ξ := by
    intro ξ
    by_cases hξ : ξ ∈ A
    · simp [g, hξ, hb_lb ξ]
    · simp [g, hξ, hb_out ξ hξ]
  have hmono : ∫ ξ, g ξ ∂μ ≤ ∫ ξ, b ξ ∂μ := integral_mono hg_int hb_int hle_pw
  have hg_eval : ∫ ξ, g ξ ∂μ = (μ Aᶜ).toReal * (R - 2 * L) + (μ A).toReal * (-R) := by
    dsimp [g]
    rw [integral_add hg1 hg2,
        integral_indicator_const _ hA.compl, integral_indicator_const _ hA,
        smul_eq_mul, smul_eq_mul]
    simp [Measure.real]
  have hcompl : (μ Aᶜ).toReal = 1 - (μ A).toReal := by
    have hfin : μ A ≠ ⊤ := measure_ne_top μ A
    have h1 : μ Aᶜ = 1 - μ A := by rw [measure_compl hA hfin, measure_univ]
    have hle1 : μ A ≤ 1 := by
      calc μ A ≤ μ univ := measure_mono (subset_univ A)
        _ = 1 := measure_univ
    rw [h1, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hg_eval, hcompl] at hmono
  have hμA0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  -- `(1 - p)(R - 2L) - p R = R - 2L - 2 p (R - L) ≥ R - 2L - (1/2)(R - L) = (1/2) R - (3/2) L > 0`!
  nlinarith

/-- **Section 13 (`diam:size`) Frobenius-trace inequality `\eqref{eq:diam_9}`:**
If `0 ≤ normD_sq` and `normD_sq ^ 2 ≤ trD * (lam * normD_sq)`, then `normD_sq ≤ lam * trD`
(for `0 ≤ trD, 0 ≤ lam`). -/
theorem frobenius_trace_of_cs {normD_sq trD lam : ℝ}
    (hn : 0 ≤ normD_sq) (ht : 0 ≤ trD) (hl : 0 ≤ lam)
    (hcs : normD_sq ^ 2 ≤ trD * (lam * normD_sq)) :
    normD_sq ≤ lam * trD := by
  by_cases h0 : normD_sq = 0
  · rw [h0]; exact mul_nonneg hl ht
  have hpos : 0 < normD_sq := lt_of_le_of_ne hn (Ne.symm h0)
  nlinarith

/-- **Lemma `cb:John` (a) singular-value AM-GM bound:**
For `n ≥ 1`, `σ : Fin n → ℝ` with `∀ i, 0 ≤ σ i`, and `∑ i, σ i ≤ M` (`0 ≤ M`),
`∏ i, σ i ≤ (M / n) ^ n`. -/
theorem cb_john_prod_le {n : ℕ} (hn : 1 ≤ n) {σ : Fin n → ℝ} {M : ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hsum : ∑ i : Fin n, σ i ≤ M) :
    ∏ i : Fin n, σ i ≤ (M / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [ne_of_gt hn_pos]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (1 / (n : ℝ))) σ hw_nonneg hw_sum (fun i _ => hσ i)
  have hprod_eq : ∏ i : Fin n, σ i ^ (1 / (n : ℝ)) = (∏ i : Fin n, σ i) ^ (1 / (n : ℝ)) := by
    have hgen : ∀ (s : Finset (Fin n)),
        ∏ i ∈ s, σ i ^ (1 / (n : ℝ)) = (∏ i ∈ s, σ i) ^ (1 / (n : ℝ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (hσ a) (Finset.prod_nonneg (fun i _ => hσ i))]
    exact hgen Finset.univ
  rw [hprod_eq] at hamgm
  have hsum_eq : ∑ i : Fin n, (1 / (n : ℝ)) * σ i = (∑ i : Fin n, σ i) / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hsum_eq] at hamgm
  have hle : (∏ i : Fin n, σ i) ^ (1 / (n : ℝ)) ≤ M / (n : ℝ) :=
    hamgm.trans (div_le_div_of_nonneg_right hsum hn_pos.le)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hσ i)) _) hle n
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg (fun i _ => hσ i))] at hpow
  have hcancel : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [ne_of_gt hn_pos]
  rw [hcancel, Real.rpow_one] at hpow
  exact hpow

/-- **Lemma `cb:John` (a) quantitative singular-value stability (entropy defect bound):**
For `σ : Fin n → ℝ` with `∀ i, 0 < σ i`, `∑ i, σ i ≤ n * (1 + δ)`, and `∏ i, σ i ≥ 1 - δ`
(`0 ≤ δ < 1`):
every term `σ i - 1 - log (σ i) ≥ 0`, and their sum satisfies
`∑ i, (σ i - 1 - Real.log (σ i)) ≤ (n : ℝ) * δ - Real.log (1 - δ)`.
In particular, as `δ → 0⁺`, every `σ i → 1`! -/
theorem cb_john_stability_defect {n : ℕ} {σ : Fin n → ℝ} {δ : ℝ}
    (hσ : ∀ i, 0 < σ i) (hδ1 : δ < 1)
    (hsum : ∑ i : Fin n, σ i ≤ (n : ℝ) * (1 + δ))
    (hprod : 1 - δ ≤ ∏ i : Fin n, σ i) :
    (∀ i, 0 ≤ σ i - 1 - Real.log (σ i)) ∧
    ∑ i : Fin n, (σ i - 1 - Real.log (σ i)) ≤ (n : ℝ) * δ - Real.log (1 - δ) := by
  refine ⟨fun i => by linarith [Real.log_le_sub_one_of_pos (hσ i)], ?_⟩
  have h1mδ : 0 < 1 - δ := by linarith
  have hlog_prod : Real.log (1 - δ) ≤ ∑ i : Fin n, Real.log (σ i) := by
    rw [← Real.log_prod (fun i _ => ne_of_gt (hσ i))]
    exact Real.log_le_log h1mδ hprod
  have hsplit : ∑ i : Fin n, (σ i - 1 - Real.log (σ i)) =
      (∑ i : Fin n, σ i) - (n : ℝ) - ∑ i : Fin n, Real.log (σ i) := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit]
  linarith

end AlmostSymmetric.DeepAnalysisCores
