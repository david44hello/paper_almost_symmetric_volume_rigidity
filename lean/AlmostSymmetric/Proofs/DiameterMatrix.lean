-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Proofs.DiameterJ
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities

/-!
# Part III Matrix Core: Determinant Inequalities (`\eqref{eq:diam_8}` and Singular-Value AM-GM)

Pure-Mathlib proofs of the matrix inequalities in Section 13 (proof of Theorem `diam:size`):
1. `eigenvalue_product_min`: for `n ≥ 5`, `a > n / √(n-1)`, `∑ q_i² ≤ n`,
   `∏ (a - q_i) ≥ (a - 1)^n` with equality iff `q_i = 1` for all `i`.
2. `det_symm_add_skew_ge`: for real symmetric positive definite `S` and skew-symmetric `A`,
   `det S ≤ det (S + A)`.
3. `det_one_add_symm_ge_one` and `det_one_add_ge_one`:
   for `n ≥ 5`, `0 < λ < λ_*(n)`, and `‖D‖_F² ≤ λ tr(D)` (`D = (E + Eᵀ)/2`),
   `1 ≤ det (1 + E)` with equality forcing `D = 0`.
4. `abs_det_le_one_of_frobenius_le`: for `n ≥ 1` and `trace (Aᵀ * A) ≤ n`,
   `|det A| ≤ 1` with equality forcing `Aᵀ * A = 1`.
-/

@[expose] public section

open Real Matrix BigOperators Set AlmostSymmetric.DiameterJ

namespace AlmostSymmetric.DiameterMatrix

/-! ### Scalar helpers -/

/-- Two different numbers whose sum is not `a` can be replaced, with the same sum of squares,
by two numbers with a smaller product `(a - u) (a - v)`. -/
private lemma dm_pair {a u v : ℝ} (hne : u ≠ v) (hs : u + v ≠ a) (ha : 0 < a) :
    ∃ u' v' : ℝ, u' ^ 2 + v' ^ 2 = u ^ 2 + v ^ 2 ∧
      (a - u') * (a - v') < (a - u) * (a - v) := by
  have h1 : 0 < (u - v) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  have h2 : 0 < (u + v - a) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hs)))
  by_cases hc : a ^ 2 ≤ 2 * (u ^ 2 + v ^ 2)
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = 2 * (u ^ 2 + v ^ 2) - a ^ 2 :=
      ⟨_, Real.sq_sqrt (sub_nonneg.mpr hc)⟩
    refine ⟨(a + r) / 2, (a - r) / 2, by linear_combination hr / 2, ?_⟩
    nlinarith [h2, hr]
  · have hc' : 2 * (u ^ 2 + v ^ 2) < a ^ 2 := not_le.mp hc
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ^ 2 = (u ^ 2 + v ^ 2) / 2 :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
    have hwa : 2 * w < a := by
      have h3 : (2 * w) ^ 2 < a ^ 2 := by nlinarith
      exact (abs_lt_of_sq_lt_sq' h3 ha.le).2
    have hsw : u + v < 2 * w := by
      have h3 : (u + v) ^ 2 < (2 * w) ^ 2 := by nlinarith
      exact (abs_lt_of_sq_lt_sq' h3 (by linarith)).2
    refine ⟨w, w, by linarith, ?_⟩
    have h5 : 0 < (2 * w - (u + v)) * (2 * a - (u + v) - 2 * w) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h5, hw]

private lemma dm_prod_split {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∏ k, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
  have h1 : f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k = ∏ k ∈ Finset.univ.erase i, f k :=
    Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have h2 : f i * ∏ k ∈ Finset.univ.erase i, f k = ∏ k, f k :=
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  rw [h1, h2]

private lemma dm_sum_split {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
  have h1 : f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k = ∑ k ∈ Finset.univ.erase i, f k :=
    Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have h2 : f i + ∑ k ∈ Finset.univ.erase i, f k = ∑ k, f k :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [h1, h2]

/-- At a minimizer two different values add up to `a`. -/
private lemma dm_min_key {n : ℕ} {a : ℝ} (ha0 : 0 < a)
    (hpos : ∀ x : Fin n → ℝ, ∑ k, x k ^ 2 ≤ (n : ℝ) → ∀ i, 0 < a - x i)
    (x : Fin n → ℝ) (hx : ∑ k, x k ^ 2 ≤ (n : ℝ))
    (hmin : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 ≤ (n : ℝ) → ∏ k, (a - x k) ≤ ∏ k, (a - y k))
    (k l : Fin n) (hkl : x k ≠ x l) : x k + x l = a := by
  by_contra hs
  have hne : k ≠ l := fun h => hkl (by rw [h])
  obtain ⟨u', v', h1, h2⟩ := dm_pair hkl hs ha0
  obtain ⟨y, yk, yl, yo⟩ : ∃ y : Fin n → ℝ, y k = u' ∧ y l = v' ∧
      ∀ m, m ≠ k → m ≠ l → y m = x m := by
    refine ⟨fun m => if m = k then u' else if m = l then v' else x m, ?_, ?_, ?_⟩
    · simp
    · simp [hne.symm]
    · intro m hm1 hm2
      simp [hm1, hm2]
  have yo' : ∀ m ∈ (Finset.univ.erase k).erase l, y m = x m := by
    intro m hm
    have hm1 := Finset.mem_erase.mp hm
    exact yo m (Finset.mem_erase.mp hm1.2).1 hm1.1
  have hysum : ∑ m, y m ^ 2 = ∑ m, x m ^ 2 := by
    have e1 : ∑ m, y m ^ 2
        = y k ^ 2 + (y l ^ 2 + ∑ m ∈ (Finset.univ.erase k).erase l, y m ^ 2) :=
      dm_sum_split hne (fun m => y m ^ 2)
    have e2 : ∑ m, x m ^ 2
        = x k ^ 2 + (x l ^ 2 + ∑ m ∈ (Finset.univ.erase k).erase l, x m ^ 2) :=
      dm_sum_split hne (fun m => x m ^ 2)
    have e3 : ∑ m ∈ (Finset.univ.erase k).erase l, y m ^ 2
        = ∑ m ∈ (Finset.univ.erase k).erase l, x m ^ 2 :=
      Finset.sum_congr rfl (fun m hm => by rw [yo' m hm])
    rw [e1, e2, e3, yk, yl]
    linarith
  have hR : 0 < ∏ m ∈ (Finset.univ.erase k).erase l, (a - x m) :=
    Finset.prod_pos (fun m _ => hpos x hx m)
  have h3 := hmin y (by rw [hysum]; exact hx)
  have p1 : ∏ m, (a - x m)
      = (a - x k) * ((a - x l) * ∏ m ∈ (Finset.univ.erase k).erase l, (a - x m)) :=
    dm_prod_split hne (fun m => a - x m)
  have p2 : ∏ m, (a - y m)
      = (a - y k) * ((a - y l) * ∏ m ∈ (Finset.univ.erase k).erase l, (a - y m)) :=
    dm_prod_split hne (fun m => a - y m)
  have p3 : ∏ m ∈ (Finset.univ.erase k).erase l, (a - y m)
      = ∏ m ∈ (Finset.univ.erase k).erase l, (a - x m) :=
    Finset.prod_congr rfl (fun m hm => by rw [yo' m hm])
  rw [p1, p2, p3, yk, yl, ← mul_assoc, ← mul_assoc] at h3
  have h4 := mul_lt_mul_of_pos_right h2 hR
  linarith

/-- All coordinates of a minimizer are equal. -/
private lemma dm_min_const {n : ℕ} {a : ℝ} (ha0 : 0 < a)
    (hn2 : (n : ℝ) ^ 2 < a ^ 2 * ((n : ℝ) - 1))
    (hpos : ∀ x : Fin n → ℝ, ∑ k, x k ^ 2 ≤ (n : ℝ) → ∀ i, 0 < a - x i)
    (x : Fin n → ℝ) (hx : ∑ k, x k ^ 2 ≤ (n : ℝ))
    (hmin : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 ≤ (n : ℝ) → ∏ k, (a - x k) ≤ ∏ k, (a - y k))
    (i j : Fin n) : x i = x j := by
  by_contra hne
  have key := dm_min_key ha0 hpos x hx hmin
  have hab := key i j hne
  have hval : ∀ k, x k ^ 2 = (if x k = x i then (1 : ℝ) else 0) * x i ^ 2
      + (if x k = x i then (0 : ℝ) else 1) * x j ^ 2 := by
    intro k
    by_cases h : x k = x i
    · simp [h]
    · have h1 := key k i h
      have e : x k = x j := by linarith
      simp [h]
      rw [e]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ k, (if x k = x i then (1 : ℝ) else 0) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ k, (if x k = x i then (0 : ℝ) else 1) := ⟨_, rfl⟩
  have hsum : ∑ k, x k ^ 2 = K * x i ^ 2 + M * x j ^ 2 := by
    rw [hK, hM, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hval k)
  have hKM : K + M = (n : ℝ) := by
    rw [hK, hM, ← Finset.sum_add_distrib]
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ((if x k = x i then (1 : ℝ) else 0) + (if x k = x i then (0 : ℝ) else 1)) = 1 := by
      intro k _
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl h1]
    simp
  have hK1 : 1 ≤ K := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => if x k = x i then (1 : ℝ) else 0)
      (fun k _ => by
        show (0 : ℝ) ≤ if x k = x i then (1 : ℝ) else 0
        split_ifs <;> norm_num) (Finset.mem_univ i)
    rw [hK]
    calc (1 : ℝ) = (if x i = x i then (1 : ℝ) else 0) := by simp
      _ ≤ _ := h
  have hM1 : 1 ≤ M := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => if x k = x i then (0 : ℝ) else 1)
      (fun k _ => by
        show (0 : ℝ) ≤ if x k = x i then (0 : ℝ) else 1
        split_ifs <;> norm_num) (Finset.mem_univ j)
    have hji : ¬ x j = x i := fun h => hne h.symm
    rw [hM]
    calc (1 : ℝ) = (if x j = x i then (0 : ℝ) else 1) := by simp [hji]
      _ ≤ _ := h
  have hKM1 : (n : ℝ) - 1 ≤ K * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK1) (sub_nonneg.mpr hM1), hKM]
  have h3 : a ^ 2 * ((n : ℝ) - 1) ≤ a ^ 2 * (K * M) :=
    mul_le_mul_of_nonneg_left hKM1 (sq_nonneg a)
  have h4 : (n : ℝ) * (K * x i ^ 2 + M * x j ^ 2) ≤ (n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by rw [← hsum]; exact hx) (Nat.cast_nonneg n)
  have h5 : (n : ℝ) * (K * x i ^ 2 + M * x j ^ 2)
      = a ^ 2 * (K * M) + (K * x i - M * x j) ^ 2 := by
    rw [← hKM, ← hab]
    ring
  have h6 := sq_nonneg (K * x i - M * x j)
  have h7 : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
  linarith

private lemma dm_prod_const {n : ℕ} (a c : ℝ) (x : Fin n → ℝ) (hc : ∀ i, x i = c) :
    ∏ k, (a - x k) = (a - c) ^ n := by
  calc ∏ k, (a - x k) = ∏ _k : Fin n, (a - c) :=
        Finset.prod_congr rfl (fun k _ => by rw [hc k])
    _ = (a - c) ^ n := by simp

/-- **Eigenvalue product minimization (`\eqref{eq:diam_8}` for `n ≥ 5`):**
For `n ≥ 5`, `a > n / √(n - 1)`, and `q : Fin n → ℝ` with `∑ i, q i ^ 2 ≤ n`:
1. `0 < a - q i` for all `i`,
2. `(a - 1) ^ n ≤ ∏ i, (a - q i)`,
3. equality holds if and only if `q i = 1` for all `i`. -/
theorem eigenvalue_product_min {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : (n : ℝ) / Real.sqrt ((n : ℝ) - 1) < a)
    (q : Fin n → ℝ) (hq : ∑ i : Fin n, q i ^ 2 ≤ (n : ℝ)) :
    (∀ i, 0 < a - q i) ∧
    (a - 1) ^ n ≤ ∏ i : Fin n, (a - q i) ∧
    (∏ i : Fin n, (a - q i) = (a - 1) ^ n ↔ ∀ i, q i = 1) := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : 0 < (n : ℝ) - 1 := by linarith
  have hs := Real.sqrt_pos.mpr hs0
  have hss := Real.sq_sqrt hs0.le
  have h1 := (div_lt_iff₀ hs).mp ha
  have ha0 : 0 < a := lt_trans (div_pos (by linarith) hs) ha
  have hn2 : (n : ℝ) ^ 2 < a ^ 2 * ((n : ℝ) - 1) := by
    have h2 : (n : ℝ) ^ 2 < (a * Real.sqrt ((n : ℝ) - 1)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by linarith) two_ne_zero
    rw [mul_pow, hss] at h2
    exact h2
  have hna : (n : ℝ) < a ^ 2 := by
    by_contra h
    have h2 := mul_le_mul_of_nonneg_right (not_lt.mp h) hs0.le
    nlinarith
  have ha1 : 1 < a := by
    by_contra h
    have h2 : a ≤ 1 := not_lt.mp h
    nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr h2)]
  have hb : ∀ x : Fin n → ℝ, ∑ k, x k ^ 2 ≤ (n : ℝ) → ∀ i, -a < x i ∧ x i < a := by
    intro x hx i
    have h : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k))
        (Finset.mem_univ i)
    exact abs_lt_of_sq_lt_sq' (lt_of_le_of_lt (le_trans h hx) hna) ha0.le
  have hpos : ∀ x : Fin n → ℝ, ∑ k, x k ^ 2 ≤ (n : ℝ) → ∀ i, 0 < a - x i := by
    intro x hx i
    linarith [(hb x hx i).2]
  have hmain : ∀ x : Fin n → ℝ, ∑ k, x k ^ 2 ≤ (n : ℝ) →
      (∀ y : Fin n → ℝ, ∑ k, y k ^ 2 ≤ (n : ℝ) → ∏ k, (a - x k) ≤ ∏ k, (a - y k)) →
      ∃ c : ℝ, (∀ i, x i = c) ∧ c ≤ 1 := by
    intro x hx hmin
    have hi0 : 0 < n := by omega
    have hc : ∀ i, x i = x ⟨0, hi0⟩ :=
      fun i => dm_min_const ha0 hn2 hpos x hx hmin i ⟨0, hi0⟩
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = x ⟨0, hi0⟩ := ⟨_, rfl⟩
    have hc' : ∀ i, x i = c := fun i => (hc i).trans hcdef.symm
    refine ⟨c, hc', ?_⟩
    have h2 : ∑ k, x k ^ 2 = (n : ℝ) * c ^ 2 := by
      calc ∑ k, x k ^ 2 = ∑ _k : Fin n, c ^ 2 :=
            Finset.sum_congr rfl (fun k _ => by rw [hc' k])
        _ = (n : ℝ) * c ^ 2 := by simp
    by_contra h3
    have h4 : 1 < c := not_le.mp h3
    have h5 : 0 < c ^ 2 - 1 := by nlinarith
    have h6 : 0 < (n : ℝ) * (c ^ 2 - 1) := mul_pos (by linarith) h5
    rw [h2] at hx
    linarith
  obtain ⟨z, hzK, hz⟩ : ∃ z : Fin n → ℝ, ∑ k, z k ^ 2 ≤ (n : ℝ) ∧
      ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 ≤ (n : ℝ) → ∏ k, (a - z k) ≤ ∏ k, (a - y k) := by
    have hclosed : IsClosed {x : Fin n → ℝ | ∑ k, x k ^ 2 ≤ (n : ℝ)} :=
      isClosed_le (continuous_finsetSum _ (fun k _ => (continuous_apply k).pow 2))
        continuous_const
    have hsub : {x : Fin n → ℝ | ∑ k, x k ^ 2 ≤ (n : ℝ)} ⊆
        Set.Icc (fun _ : Fin n => -a) (fun _ : Fin n => a) := by
      intro x hx
      exact ⟨fun i => (hb x hx i).1.le, fun i => (hb x hx i).2.le⟩
    have hcomp : IsCompact {x : Fin n → ℝ | ∑ k, x k ^ 2 ≤ (n : ℝ)} :=
      isCompact_Icc.of_isClosed_subset hclosed hsub
    have hcont : Continuous (fun x : Fin n → ℝ => ∏ k, (a - x k)) :=
      continuous_finsetProd _ (fun k _ => continuous_const.sub (continuous_apply k))
    have hnonempty : {x : Fin n → ℝ | ∑ k, x k ^ 2 ≤ (n : ℝ)}.Nonempty :=
      ⟨fun _ => 0, by simp⟩
    obtain ⟨z, hz, hmin⟩ := hcomp.exists_isMinOn hnonempty hcont.continuousOn
    exact ⟨z, hz, fun y hy => isMinOn_iff.mp hmin y hy⟩
  obtain ⟨c, hc, hc1⟩ := hmain z hzK hz
  have hgen : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 ≤ (n : ℝ) → (a - 1) ^ n ≤ ∏ k, (a - y k) := by
    intro y hy
    have h2 := hz y hy
    rw [dm_prod_const a c z hc] at h2
    exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) n) h2
  refine ⟨hpos q hq, hgen q hq, fun h => ?_, fun h => dm_prod_const a 1 q h⟩
  obtain ⟨b, hqb, hb1⟩ := hmain q hq (fun y hy => by rw [h]; exact hgen y hy)
  have hp := dm_prod_const a b q hqb
  have hbe : b = 1 := by
    by_contra hne
    have hlt : b < 1 := lt_of_le_of_ne hb1 hne
    have hnz : n ≠ 0 := by omega
    have h2 : (a - 1) ^ n < (a - b) ^ n :=
      pow_lt_pow_left₀ (by linarith) (by linarith) hnz
    rw [← hp, h] at h2
    exact lt_irrefl _ h2
  intro i
  rw [hqb i, hbe]
/-! ### Spectral helpers -/

private lemma dm_spec {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ D = U * Matrix.diagonal d * Uᵀ ∧
      ∀ i, d i = hD.eigenvalues i := by
  have hst : star (hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      = (hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hD.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hD.eigenvalues, ?_, ?_, ?_,
    fun _ => rfl⟩
  · rw [← hst]
    exact Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
  · rw [← hst]
    exact Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
  · have h := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hst] at h
    exact h

private lemma dm_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1)
    (d : Fin n → ℝ) : (U * Matrix.diagonal d * Uᵀ).det = ∏ i, d i := by
  have h : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  linear_combination (∏ i, d i) * h

private lemma dm_one_add {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1)
    (d : Fin n → ℝ) :
    1 + U * Matrix.diagonal d * Uᵀ = U * Matrix.diagonal (fun i => 1 + d i) * Uᵀ := by
  have h : Matrix.diagonal (fun i => 1 + d i)
      = (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.diagonal d := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  rw [h, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hU]

private lemma dm_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (d : Fin n → ℝ) : (U * Matrix.diagonal d * Uᵀ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma dm_sumsq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (d : Fin n → ℝ) :
    ∑ i, ∑ j, ((U * Matrix.diagonal d * Uᵀ) i j) ^ 2 = ∑ i, d i ^ 2 := by
  have h1 : ∀ M : Matrix (Fin n) (Fin n) ℝ, ∑ i, ∑ j, (M i j) ^ 2 = (M * Mᵀ).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h2 : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)ᵀ
      = U * Matrix.diagonal (fun i => d i ^ 2) * Uᵀ := by
    have hdd : Matrix.diagonal d * Matrix.diagonal d
        = Matrix.diagonal (fun i => d i ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      ring
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc U * Matrix.diagonal d * Uᵀ * (U * (Matrix.diagonal d * Uᵀ))
        = U * Matrix.diagonal d * (Uᵀ * U) * (Matrix.diagonal d * Uᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => d i ^ 2) * Uᵀ := by rw [hdd]
  rw [h1, h2, dm_trace hU]

private lemma dm_gram_hermitian {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Bᵀ * B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma dm_gram_nonneg {n : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (h : Bᵀ * B = U * Matrix.diagonal d * Uᵀ) (i : Fin n) : 0 ≤ d i := by
  have h1 : (B * U)ᵀ * (B * U) = Matrix.diagonal d := by
    calc (B * U)ᵀ * (B * U) = Uᵀ * (Bᵀ * B) * U := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
          rw [h]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have h2 := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h2
  rw [← h2]
  refine Finset.sum_nonneg (fun k _ => ?_)
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg _

/-! ### Skew-symmetric perturbations -/

private lemma dm_det_one_add_gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ (1 + Bᵀ * B).det := by
  obtain ⟨U, d, h1, h2, h3, -⟩ := dm_spec (Bᵀ * B) (dm_gram_hermitian B)
  have hd := dm_gram_nonneg h1 h3
  rw [h3, dm_one_add h2, dm_det h2]
  calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ ∏ i, (1 + d i) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => by linarith [hd i])

private lemma dm_skew_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = -B) :
    1 ≤ (1 + B).det ^ 2 := by
  have e : (1 + B)ᵀ * (1 + B) = 1 + Bᵀ * B := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hB]
    noncomm_ring
  have h := dm_det_one_add_gram B
  rw [← e, Matrix.det_mul, Matrix.det_transpose] at h
  rw [sq]
  exact h

private lemma dm_skew_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = -B) :
    1 ≤ (1 + B).det := by
  by_contra hlt
  have hlt' : (1 + B).det < 1 := not_le.mp hlt
  have hsq := dm_skew_sq B hB
  have hneg : (1 + B).det < 0 := by
    by_contra h
    have h0 : 0 ≤ (1 + B).det := not_lt.mp h
    nlinarith
  have hcont : Continuous
      (fun t : ℝ => ((1 : Matrix (Fin n) (Fin n) ℝ) + t • B).det) :=
    Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : ((1 : Matrix (Fin n) (Fin n) ℝ) + (0 : ℝ) • B).det = 1 := by
    rw [zero_smul, add_zero, Matrix.det_one]
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • B).det = (1 + B).det := by
    rw [one_smul]
  have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • B).det
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (0 : ℝ) • B).det := by
    rw [h0, h1]
    exact ⟨hneg.le, zero_le_one⟩
  obtain ⟨t, -, ht⟩ := hivt hmem
  have ht' : ((1 : Matrix (Fin n) (Fin n) ℝ) + t • B).det = 0 := ht
  have hsk : (t • B)ᵀ = -(t • B) := by
    rw [Matrix.transpose_smul, hB, smul_neg]
  have h2 := dm_skew_sq (t • B) hsk
  rw [ht'] at h2
  norm_num at h2

private lemma dm_skew_core {n : ℕ} (C A : Matrix (Fin n) (Fin n) ℝ) (hC : C.det ≠ 0)
    (hA : Aᵀ = -A) : (Cᵀ * C).det ≤ (Cᵀ * C + A).det := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y * C = 1 :=
    ⟨C⁻¹, Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC)⟩
  have hY' : Cᵀ * Yᵀ = 1 := by
    rw [← Matrix.transpose_mul, hY, Matrix.transpose_one]
  have hB : (Yᵀ * A * Y)ᵀ = -(Yᵀ * A * Y) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hdec : Cᵀ * C + A = Cᵀ * (1 + Yᵀ * A * Y) * C := by
    symm
    calc Cᵀ * (1 + Yᵀ * A * Y) * C = Cᵀ * C + (Cᵀ * Yᵀ) * A * (Y * C) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = Cᵀ * C + A := by rw [hY, hY', Matrix.one_mul, Matrix.mul_one]
  have h := dm_skew_one _ hB
  have e1 : (Cᵀ * C).det = C.det * C.det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
  have e2 : (Cᵀ * C + A).det = C.det * (1 + Yᵀ * A * Y).det * C.det := by
    rw [hdec, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_self_nonneg C.det)]

private lemma dm_skew_of_spec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hU : U * Uᵀ = 1) (hd : ∀ i, 0 < d i) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (U * Matrix.diagonal d * Uᵀ).det ≤ (U * Matrix.diagonal d * Uᵀ + A).det := by
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℝ, ∀ i, r i * r i = d i :=
    ⟨fun i => Real.sqrt (d i), fun i => Real.mul_self_sqrt (hd i).le⟩
  have hdd : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact hr i
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, C = Matrix.diagonal r * Uᵀ := ⟨_, rfl⟩
  have e : Cᵀ * C = U * Matrix.diagonal d * Uᵀ := by
    rw [hCdef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      ← hdd]
    simp only [Matrix.mul_assoc]
  have hne : C.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det e
    rw [Matrix.det_mul, h0, mul_zero, dm_det hU] at h
    exact (Finset.prod_pos (fun i _ => hd i)).ne h
  have h := dm_skew_core C A hne hA
  rw [e] at h
  exact h

/-- **Symmetric-plus-skew determinant inequality:**
If `S` is a real symmetric positive definite `n × n` matrix and `A` is skew-symmetric (`Aᵀ = -A`),
then `det S ≤ det (S + A)`. -/
theorem det_symm_add_skew_ge {n : ℕ} (S A : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hA : Aᵀ = -A) :
    S.det ≤ (S + A).det := by
  obtain ⟨U, d, _, h2, h3, h4⟩ := dm_spec S hS.1
  have hd : ∀ i, 0 < d i := by
    intro i
    rw [h4 i]
    exact hS.eigenvalues_pos i
  have h := dm_skew_of_spec U d h2 hd A hA
  rw [← h3] at h
  exact h

/-! ### The symmetric bound -/

private lemma dm_threshold {n : ℕ} (hn : 5 ≤ n) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < lambdaStar n) :
    (n : ℝ) / Real.sqrt ((n : ℝ) - 1) < 1 + 2 / lam := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : 0 < (n : ℝ) - 1 := by linarith
  have h4 := hlam_lt
  unfold lambdaStar at h4
  have hs := Real.sqrt_pos.mpr hs0
  have hss := Real.sq_sqrt hs0.le
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt ((n : ℝ) - 1) := ⟨_, rfl⟩
  rw [← hsdef] at h4 hs hss ⊢
  have hsn : s < (n : ℝ) := by
    by_contra h
    have h5 : (n : ℝ) ≤ s := not_lt.mp h
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ (n : ℝ)) h5]
  rw [lt_div_iff₀ (by linarith)] at h4
  rw [div_lt_iff₀ hs]
  have h6 : 0 < (2 * s - lam * ((n : ℝ) - s)) / lam := div_pos (by linarith) hlam_pos
  have h7 : (1 + 2 / lam) * s - (n : ℝ) = (2 * s - lam * ((n : ℝ) - s)) / lam := by
    have hl : lam ≠ 0 := hlam_pos.ne'
    rw [eq_div_iff hl]
    have h8 : 2 / lam * lam = 2 := div_mul_cancel₀ 2 hl
    linear_combination s * h8
  linarith

private lemma dm_q_sum {n : ℕ} (c : ℝ) (d : Fin n → ℝ) :
    ∑ i, (1 - c * d i) ^ 2 = (n : ℝ) - 2 * c * ∑ i, d i + c ^ 2 * ∑ i, d i ^ 2 := by
  have h1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  calc ∑ i, (1 - c * d i) ^ 2
      = ∑ i, ((1 + (-(2 * c)) * d i) + c ^ 2 * d i ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ _i : Fin n, (1 : ℝ) + (-(2 * c)) * ∑ i, d i) + c ^ 2 * ∑ i, d i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (n : ℝ) - 2 * c * ∑ i, d i + c ^ 2 * ∑ i, d i ^ 2 := by
        rw [h1]
        ring

private lemma dm_core {n : ℕ} (hn : 5 ≤ n) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < lambdaStar n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD_symm : D.IsHermitian)
    (hD_bound : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 ≤ lam * D.trace) :
    (∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), U * Uᵀ = 1 ∧
      D = U * Matrix.diagonal d * Uᵀ ∧ ∀ i, 0 < 1 + d i) ∧
    1 ≤ (1 + D).det ∧ ((1 + D).det = 1 → D = 0) := by
  obtain ⟨U, d, h1, h2, h3, -⟩ := dm_spec D hD_symm
  have htr : D.trace = ∑ i, d i := by
    rw [h3]
    exact dm_trace h1 d
  have hsq : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 = ∑ i, d i ^ 2 := by
    rw [h3]
    exact dm_sumsq h1 d
  have hdet : (1 + D).det = ∏ i, (1 + d i) := by
    rw [h3, dm_one_add h2, dm_det h2]
  rw [hsq, htr] at hD_bound
  have hthr := dm_threshold hn hlam_pos hlam_lt
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 / lam := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact div_pos two_pos hlam_pos
  have hc : c * lam = 2 := by
    rw [hcdef]
    exact div_mul_cancel₀ 2 hlam_pos.ne'
  rw [← hcdef] at hthr
  have hq : ∑ i, (1 - c * d i) ^ 2 ≤ (n : ℝ) := by
    rw [dm_q_sum]
    have h5 := mul_le_mul_of_nonneg_left hD_bound (sq_nonneg c)
    have h6 : c ^ 2 * (lam * ∑ i, d i) = 2 * c * ∑ i, d i := by
      linear_combination (c * ∑ i, d i) * hc
    linarith
  have hmin := eigenvalue_product_min hn hthr (fun i => 1 - c * d i) hq
  have p1 : ∀ i, 0 < 1 + c - (1 - c * d i) := hmin.1
  have p2 : (1 + c - 1) ^ n ≤ ∏ i, (1 + c - (1 - c * d i)) := hmin.2.1
  have p3 : ∏ i, (1 + c - (1 - c * d i)) = (1 + c - 1) ^ n → ∀ i, 1 - c * d i = 1 :=
    hmin.2.2.mp
  have e1 : (1 + c - 1 : ℝ) = c := by ring
  have hprod : ∏ i, (1 + c - (1 - c * d i)) = c ^ n * ∏ i, (1 + d i) := by
    calc ∏ i, (1 + c - (1 - c * d i)) = ∏ i, c * (1 + d i) :=
          Finset.prod_congr rfl (fun i _ => by ring)
      _ = (∏ _i : Fin n, c) * ∏ i, (1 + d i) := Finset.prod_mul_distrib
      _ = c ^ n * ∏ i, (1 + d i) := by
          congr 1
          simp
  rw [e1, hprod] at p2 p3
  have hcn : 0 < c ^ n := pow_pos hc0 n
  refine ⟨⟨U, d, h2, h3, fun i => ?_⟩, ?_, fun h => ?_⟩
  · have h5 : 0 < c * (1 + d i) := by
      have h6 := p1 i
      have h7 : 1 + c - (1 - c * d i) = c * (1 + d i) := by ring
      rw [h7] at h6
      exact h6
    exact (mul_pos_iff_of_pos_left hc0).mp h5
  · rw [hdet]
    refine le_of_mul_le_mul_left ?_ hcn
    rw [mul_one]
    exact p2
  · rw [hdet] at h
    have h5 := p3 (by rw [h, mul_one])
    have h6 : d = fun _ => 0 := by
      funext i
      have h7 : c * d i = 0 := by linarith [h5 i]
      rcases mul_eq_zero.mp h7 with h8 | h8
      · exact absurd h8 hc0.ne'
      · exact h8
    rw [h3, h6, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Symmetric matrix determinant bound `\eqref{eq:diam_8}` from `\eqref{eq:diam_9}`:**
For `n ≥ 5`, `0 < λ < λ_*(n)`, and a real symmetric `n × n` matrix `D` satisfying
`∑ i, ∑ j, (D i j)^2 ≤ λ * trace D`:
`1 ≤ det (1 + D)`, with equality iff `D = 0`. -/
theorem det_one_add_symm_ge_one {n : ℕ} (hn : 5 ≤ n) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < lambdaStar n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD_symm : D.IsHermitian)
    (hD_bound : ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 ≤ lam * D.trace) :
    1 ≤ (1 + D).det ∧ ((1 + D).det = 1 ↔ D = 0) := by
  have h := dm_core hn hlam_pos hlam_lt D hD_symm hD_bound
  refine ⟨h.2.1, h.2.2, fun h0 => ?_⟩
  rw [h0, add_zero, Matrix.det_one]

/-- **General matrix bound `\eqref{eq:diam_8}` for `E = D + A` (`D = (E + Eᵀ)/2`):**
Under the same Frobenius-trace bound on the symmetric part `D` of `E`, `1 ≤ det (1 + E)`,
and if `det (1 + E) = 1` then `D = 0`. -/
theorem det_one_add_ge_one {n : ℕ} (hn : 5 ≤ n) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < lambdaStar n)
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hD_bound :
      let D := (1 / 2 : ℝ) • (E + Eᵀ)
      ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 ≤ lam * D.trace) :
    1 ≤ (1 + E).det ∧ ((1 + E).det = 1 → (1 / 2 : ℝ) • (E + Eᵀ) = 0) := by
  have hb : ∑ i : Fin n, ∑ j : Fin n, (((1 / 2 : ℝ) • (E + Eᵀ)) i j) ^ 2
      ≤ lam * ((1 / 2 : ℝ) • (E + Eᵀ)).trace := hD_bound
  have hH : ((1 / 2 : ℝ) • (E + Eᵀ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hA : ((1 / 2 : ℝ) • (E - Eᵀ))ᵀ = -((1 / 2 : ℝ) • (E - Eᵀ)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
      neg_sub]
  have hE : 1 + E = (1 + (1 / 2 : ℝ) • (E + Eᵀ)) + (1 / 2 : ℝ) • (E - Eᵀ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  obtain ⟨⟨U, d, u2, u3, u4⟩, c1, c2⟩ := dm_core hn hlam_pos hlam_lt _ hH hb
  have hle : (1 + (1 / 2 : ℝ) • (E + Eᵀ)).det ≤ (1 + E).det := by
    have h := dm_skew_of_spec U (fun i => 1 + d i) u2 u4 _ hA
    rw [← dm_one_add u2 d, ← u3, ← hE] at h
    exact h
  refine ⟨le_trans c1 hle, fun h => c2 (le_antisymm ?_ c1)⟩
  rw [h] at hle
  exact hle

/-- **Singular-value AM-GM bound (Section 13 & Appendix A):**
For any `n × n` real matrix `A` with `n ≥ 1`, if `trace (Aᵀ * A) ≤ n`,
then `|det A| ≤ 1`, with equality only if `Aᵀ * A = 1` (an orthogonal matrix). -/
theorem abs_det_le_one_of_frobenius_le {n : ℕ} (_hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hF : (Aᵀ * A).trace ≤ (n : ℝ)) :
    |A.det| ≤ 1 ∧ (|A.det| = 1 → Aᵀ * A = 1) := by
  obtain ⟨U, d, h1, h2, h3, -⟩ := dm_spec (Aᵀ * A) (dm_gram_hermitian A)
  have hd := dm_gram_nonneg h1 h3
  have htr : ∑ i, d i ≤ (n : ℝ) := by
    rw [h3, dm_trace h1] at hF
    exact hF
  have hdet : A.det ^ 2 = ∏ i, d i := by
    have h := dm_det h2 d
    rw [← h3, Matrix.det_mul, Matrix.det_transpose] at h
    rw [sq]
    exact h
  have hle : ∀ i, d i ≤ Real.exp (d i - 1) := by
    intro i
    linarith [Real.add_one_le_exp (d i - 1)]
  have hexp : ∏ i, Real.exp (d i - 1) ≤ 1 := by
    have hone : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
    have hs : ∑ i, (d i - 1) ≤ 0 := by
      have h5 : ∑ i, (d i - 1) + ∑ _i : Fin n, (1 : ℝ) = ∑ i, d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    calc ∏ i, Real.exp (d i - 1) = Real.exp (∑ i, (d i - 1)) :=
          (Real.exp_sum Finset.univ (fun i => d i - 1)).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hs
      _ = 1 := Real.exp_zero
  have hprod : ∏ i, d i ≤ ∏ i, Real.exp (d i - 1) :=
    Finset.prod_le_prod₀ (fun i _ => hd i) (fun i _ => hle i)
  refine ⟨?_, fun h => ?_⟩
  · refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [hdet, one_pow]
    exact le_trans hprod hexp
  · have hp1 : ∏ i, d i = 1 := by
      rw [← hdet, ← sq_abs, h, one_pow]
    have hdpos : ∀ i, 0 < d i := by
      intro i
      refine lt_of_le_of_ne (hd i) (fun h0 => ?_)
      have h5 : ∏ i, d i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
      rw [h5] at hp1
      exact zero_ne_one hp1
    have hd1 : d = fun _ => 1 := by
      funext i
      by_contra hne
      have hstrict : d i < Real.exp (d i - 1) := by
        have h5 := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
        linarith
      have h6 : ∏ i, d i < ∏ i, Real.exp (d i - 1) :=
        Finset.prod_lt_prod₀ (fun i _ => hdpos i) (fun i _ => hle i)
          ⟨i, Finset.mem_univ i, hstrict⟩
      rw [hp1] at h6
      exact absurd hexp (not_le.mpr h6)
    rw [h3, hd1, Matrix.diagonal_one, Matrix.mul_one, h2]

end AlmostSymmetric.DiameterMatrix
