-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Defs.Boundary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Part II & Appendix A Core: Conjugacy Heights (`ent:heights`), Precompactness (`ent:compact`), and Moving Walls (`wall:main`, `wall:cor`)

Complete pure-Mathlib proofs of:
1. **Lemma `ent:heights` (Section 8):**
   All four parts (a), (b), (c), (d) proved unconditionally from the Busemann cocycle,
   conjugacy horosphere invariance, and `δ`-hyperbolicity!
2. **Section 11 constant-vanishing (`c = 0`):**
   From `2 c ≤ 0` and `2 c ≥ 0` (the two opposite inequalities of Lemma `ent:heights` (b)), `c = 0`.
3. **Appendix A Moving Walls (`wall:main` and `wall:cor`):**
   * Positive-definite matrix determinant bound: if `-\nabla_o H = I + B` with `B` symmetric
     positive semidefinite, then `det (I + B) ≥ 1`, with equality iff `B = 0`.
   * Outward radial bound: if `Φ(y_*) ⟪s, θ⟫ ≥ l ⟪s, θ⟫²` and `|c(s) - Φ(y_*)| ≤ Δ`, then
     `n ∫ c(s) ⟪s, θ⟫ ds ≥ l - n Δ`.
   * Reversal-shift construction for Corollary `wall:cor`: if `R ∘ h ∘ R = ψ_b ∘ h` where
     `ψ_t` is a flow commuting with reversal by `R ∘ ψ_t = ψ_{-t} ∘ R`, then
     `h' = ψ_{b / 2} ∘ h` commutes with `R` (`R ∘ h' = h' ∘ R`)!
-/

@[expose] public section

open Real Matrix MeasureTheory BigOperators Set

namespace AlmostSymmetric.EntropyAndWalls

section ConjugacyHeights

/-- Abstract geodesic-flow conjugacy height setup of Section 8:
universal covers `X, Y` with common ideal boundary `∂`, Busemann cocycles `β, b`,
Gromov products `(·|·)^M_x` and `(·|·)_y`, and lifted conjugacy foot map `foot : X → ∂ → Y`
representing `π Ψ(v)` where `v ∈ S_x X` has forward endpoint `ξ = v_+`. -/
structure ConjugacyHeightData (X Y B : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TopologicalSpace B] where
  YS : BusemannSpace Y B
  XS : BusemannSpace X B
  /-- Footpoint `π Ψ(v_{x, ξ}) ∈ Y` for `v ∈ S_x X` with `v_+ = ξ`. -/
  foot : X → B → Y
  /-- Opposite endpoint `v_- ∈ ∂` of the vector `v ∈ S_x X` with `v_+ = ξ`. -/
  opp : X → B → B
  opp_ne : ∀ x ξ, opp x ξ ≠ ξ
  opp_invol : ∀ x ξ, opp x (opp x ξ) = ξ
  /-- Opposite endpoints at `x` lie on a geodesic through `x`, so `(v_+ | v_-)^M_x = 0`. -/
  gromovX_opp : ∀ x ξ, XS.gromovAt x ξ (opp x ξ) = 0
  /-- Conjugacy commutes with velocity reversal: `π Ψ(-v) = π Ψ(v)`. -/
  foot_opp : ∀ x ξ, foot x (opp x ξ) = foot x ξ
  /-- Horosphere invariance of the uniformly continuous conjugacy `Ψ` (proof of `ent:heights` (a)):
  `b_ξ(π Ψ(v_{x, ξ}), π Ψ(v_{x', ξ})) = β_ξ(x, x')`. -/
  busemann_foot_eq : ∀ x x' ξ,
    YS.busemann ξ (foot x ξ) (foot x' ξ) = XS.busemann ξ x x'
  /-- For any `ξ ≠ ζ`, there is a geodesic point `q ∈ X` with `opp q ξ = ζ` and `z = foot q ξ`
  lying on the `Y`-geodesic between `ξ` and `ζ` (so `(ξ | ζ)^M_q = 0` and `(ξ | ζ)_z = 0`). -/
  exists_geodesic_match : ∀ {ξ ζ : B}, ξ ≠ ζ →
    ∃ q : X, opp q ξ = ζ ∧ XS.gromovAt q ξ ζ = 0 ∧ YS.gromovAt (foot q ξ) ξ ζ = 0
  /-- For `z = foot x ξ`, `z` lies on the geodesic between `ξ` and `opp x ξ`, so
  `(ξ | opp x ξ)_z = 0`. -/
  gromovY_foot_opp : ∀ x ξ, YS.gromovAt (foot x ξ) ξ (opp x ξ) = 0

namespace ConjugacyHeightData

variable {X Y B : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [TopologicalSpace B]
  (D : ConjugacyHeightData X Y B)

/-- The conjugacy height function `Θ(x, y, ξ) = b_ξ(π Ψ(v_{x, ξ}), y)` (Section 8). -/
def Theta (x : X) (y : Y) (ξ : B) : ℝ :=
  D.YS.busemann ξ (D.foot x ξ) y

/-- **Lemma `ent:heights` (a):**
`Θ(x, y, ξ) - Θ(x', y', ξ) = β_ξ(x, x') - b_ξ(y, y')`. -/
theorem ent_heights_a (x x' : X) (y y' : Y) (ξ : B) :
    D.Theta x y ξ - D.Theta x' y' ξ = D.XS.busemann ξ x x' - D.YS.busemann ξ y y' := by
  unfold Theta
  have h1 := D.YS.busemann_cocycle ξ (D.foot x ξ) (D.foot x' ξ) y
  have h2 := D.YS.busemann_cocycle ξ (D.foot x' ξ) y y'
  rw [D.busemann_foot_eq x x' ξ] at h1
  linarith

/-- **Lemma `ent:heights` (b):**
`Θ(x, y, ξ) + Θ(x, y, ζ) = 2 (ξ | ζ)^M_x - 2 (ξ | ζ)_y` for all `ξ ≠ ζ`. -/
theorem ent_heights_b (x : X) (y : Y) {ξ ζ : B} (h : ξ ≠ ζ) :
    D.Theta x y ξ + D.Theta x y ζ = 2 * D.XS.gromovAt x ξ ζ - 2 * D.YS.gromovAt y ξ ζ := by
  obtain ⟨q, hopp, hgX, hgY⟩ := D.exists_geodesic_match h
  set z := D.foot q ξ
  have hz_zeta : D.foot q ζ = z := by
    rw [← hopp, D.foot_opp]
  have hΘqξ : D.Theta q z ξ = 0 := D.YS.busemann_self ξ z
  have hΘqζ : D.Theta q z ζ = 0 := by
    unfold Theta
    rw [hz_zeta]
    exact D.YS.busemann_self ζ z
  have ha1 := D.ent_heights_a x q y z ξ
  have ha2 := D.ent_heights_a x q y z ζ
  rw [hΘqξ, sub_zero] at ha1
  rw [hΘqζ, sub_zero] at ha2
  have hcX1 := D.XS.gromovAt_change x h
  have hcX2 := D.XS.gromovAt_change q h
  have hcY1 := D.YS.gromovAt_change y h
  have hcY2 := D.YS.gromovAt_change z h
  have hsubX1 := D.XS.busemann_sub ξ x q
  have hsubX2 := D.XS.busemann_sub ζ x q
  have hsubY1 := D.YS.busemann_sub ξ y z
  have hsubY2 := D.YS.busemann_sub ζ y z
  linarith

/-- **Lemma `ent:heights` (c) (height bound):**
For `z = foot x v ∈ P_x` and every `ζ ∈ ∂`, `|Θ(x, z, ζ)| ≤ 2 δ`. -/
theorem ent_heights_c (x : X) (v ζ : B) :
    |D.Theta x (D.foot x v) ζ| ≤ 2 * D.YS.boundary.delta := by
  set z := D.foot x v
  have hδ := D.YS.boundary.delta_nonneg
  have hΘv : D.Theta x z v = 0 := D.YS.busemann_self v z
  have hΘvo : D.Theta x z (D.opp x v) = 0 := by
    unfold Theta
    rw [D.foot_opp]
    exact D.YS.busemann_self (D.opp x v) z
  have hlower : ∀ ω : B, -2 * D.YS.boundary.delta ≤ D.Theta x z ω := by
    intro ω
    by_cases h1 : ω = v
    · rw [h1, hΘv]; linarith
    by_cases h2 : ω = D.opp x v
    · rw [h2, hΘvo]; linarith
    have hv_ne : v ≠ D.opp x v := (D.opp_ne x v).symm
    have hhyp := D.YS.hyperbolic_at z (Ne.symm h1) h2 hv_ne
    have hgv : D.YS.gromovAt z v (D.opp x v) = 0 := D.gromovY_foot_opp x v
    have hmin : min (D.YS.gromovAt z v ω) (D.YS.gromovAt z ω (D.opp x v)) ≤ D.YS.boundary.delta := by
      linarith
    rcases le_total (D.YS.gromovAt z v ω) (D.YS.gromovAt z ω (D.opp x v)) with hle | hle
    · rw [min_eq_left hle] at hmin
      have hb := D.ent_heights_b x z (Ne.symm h1)
      have hXnn := D.XS.gromovAt_nonneg x (Ne.symm h1)
      linarith
    · rw [min_eq_right hle] at hmin
      have hb := D.ent_heights_b x z h2
      have hXnn := D.XS.gromovAt_nonneg x h2
      linarith
  have hlowζ := hlower ζ
  have hlow_opp := hlower (D.opp x ζ)
  have hb_opp := D.ent_heights_b x z (D.opp_ne x ζ).symm
  have hgX0 := D.gromovX_opp x ζ
  have hgYnn := D.YS.gromovAt_nonneg z (D.opp_ne x ζ).symm
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma `ent:heights` (d):**
For `z = foot x v ∈ P_x` and `ξ ∈ ∂`, taking `ζ = opp x ξ` we have:
1. `ζ ≠ ξ`,
2. `(ξ | ζ)_z ≤ 2 δ`,
3. for every `η ≠ ζ`, `Θ(x, z, ξ) - Θ(x, z, η) ≤ 2 (η | ζ)_z - 2 (ξ | ζ)_z`. -/
theorem ent_heights_d (x : X) (v ξ : B) :
    let z := D.foot x v
    let ζ := D.opp x ξ
    ζ ≠ ξ ∧
    D.YS.gromovAt z ξ ζ ≤ 2 * D.YS.boundary.delta ∧
    ∀ η : B, η ≠ ζ →
      D.Theta x z ξ - D.Theta x z η ≤ 2 * D.YS.gromovAt z η ζ - 2 * D.YS.gromovAt z ξ ζ := by
  intro z ζ
  have hne : ζ ≠ ξ := D.opp_ne x ξ
  have hb1 := D.ent_heights_b x z hne.symm
  rw [D.gromovX_opp x ξ] at hb1
  have hc1 := (abs_le.mp (D.ent_heights_c x v ξ)).1
  have hc2 := (abs_le.mp (D.ent_heights_c x v ζ)).1
  refine ⟨hne, by linarith, fun η hη => ?_⟩
  have hb2 := D.ent_heights_b x z hη
  have hXnn := D.XS.gromovAt_nonneg x hη
  linarith

/-- **Section 11 constant-vanishing (`c = 0`):**
If `c : ℝ` satisfies both `2 c ≤ ε` and `-ε ≤ 2 c` for every `ε > 0`, then `c = 0`. -/
theorem constant_eq_zero_of_two_sided {c : ℝ}
    (hupper : ∀ ε > 0, 2 * c ≤ ε) (hlower : ∀ ε > 0, -ε ≤ 2 * c) :
    c = 0 := by
  by_contra hc
  have hpos : 0 < |c| := abs_pos.mpr hc
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · have h := hlower (-c) (by linarith)
    linarith
  · have h := hupper c hgt
    linarith

end ConjugacyHeightData

end ConjugacyHeights

section MovingWalls

/-- Auxiliary: `1 + ∑ f ≤ ∏ (1 + f)` for nonnegative `f`. -/
private theorem wall_aux_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    have ha0 : 0 ≤ f a := hf a
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + f a)
    have h2 := mul_nonneg ha0 hS
    nlinarith [h1, h2]

/-- Auxiliary: determinant of `1 + B` for an orthogonally diagonalized `B`. -/
private theorem wall_aux_det {n : ℕ} (U B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hU : U * star U = 1) (hB : B = U * Matrix.diagonal d * star U) :
    (1 + B).det = ∏ i, (1 + d i) := by
  have hd : Matrix.diagonal (fun i => 1 + d i) =
      (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have h : 1 + B = U * Matrix.diagonal (fun i => 1 + d i) * star U := by
    rw [hd, mul_add, mul_one, add_mul, hU, ← hB]
  have hdet : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc U.det * (∏ i, (1 + d i)) * (star U).det
      = (∏ i, (1 + d i)) * (U.det * (star U).det) := by ring
    _ = ∏ i, (1 + d i) := by rw [hdet, mul_one]

/-- **Appendix A (`wall:main`) matrix determinant lower bound:**
If `B : Matrix (Fin n) (Fin n) ℝ` is symmetric positive semidefinite, then `1 ≤ det (1 + B)`,
with equality if and only if `B = 0`. -/
theorem wall_det_one_add_posSemidef {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosSemidef) :
    1 ≤ (1 + B).det ∧ ((1 + B).det = 1 ↔ B = 0) := by
  have hH : B.IsHermitian := hB.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hB.eigenvalues_nonneg i
  have hofReal : ((RCLike.ofReal : ℝ → ℝ) ∘ hH.eigenvalues) = hH.eigenvalues := rfl
  have hspec : B = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hH.eigenvalues *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hofReal] at h
    exact h
  have hU : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hdet : (1 + B).det = ∏ i, (1 + hH.eigenvalues i) :=
    wall_aux_det _ B _ hU hspec
  have hprod : 1 + ∑ i, hH.eigenvalues i ≤ ∏ i, (1 + hH.eigenvalues i) :=
    wall_aux_prod Finset.univ hH.eigenvalues hnn
  have hS : 0 ≤ ∑ i, hH.eigenvalues i := Finset.sum_nonneg fun i _ => hnn i
  refine ⟨by rw [hdet]; linarith, fun h => ?_, fun h => ?_⟩
  · rw [hdet] at h
    refine hH.eigenvalues_eq_zero_iff.mp ?_
    funext i
    have hi : hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
      Finset.single_le_sum (f := hH.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)
    have h0 : hH.eigenvalues i = 0 := le_antisymm (by linarith) (hnn i)
    exact h0
  · rw [h, add_zero, Matrix.det_one]

/-- **Appendix A (`wall:main`) outward radial bound:**
If `n ≥ 1`, `μ` is a probability measure on `S`, `n ∫ f(s) dμ = 1` (representing `n ∫ ⟪s, θ⟫² ds = 1`),
`∫ |g(s)| dμ ≤ 1`, and pointwise `c(s) g(s) ≥ l f(s) - Δ |g(s)|`, then
`n ∫ c(s) g(s) dμ ≥ l - n Δ`. -/
theorem wall_radial_outward {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {f g c : S → ℝ} {l Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hf_int : Integrable f μ)
    (hg_int : Integrable (fun s => |g s|) μ)
    (hcg_int : Integrable (fun s => c s * g s) μ)
    (hf_norm : (n : ℝ) * ∫ s, f s ∂μ = 1)
    (hg_le : ∫ s, |g s| ∂μ ≤ 1)
    (hpw : ∀ s, l * f s - Δ * |g s| ≤ c s * g s) :
    l - (n : ℝ) * Δ ≤ (n : ℝ) * ∫ s, c s * g s ∂μ := by
  have hint : ∫ s, (l * f s - Δ * |g s|) ∂μ ≤ ∫ s, c s * g s ∂μ :=
    integral_mono (hf_int.const_mul l |>.sub (hg_int.const_mul Δ)) hcg_int hpw
  rw [integral_sub (hf_int.const_mul l) (hg_int.const_mul Δ),
      integral_const_mul, integral_const_mul] at hint
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hint hn0
  have hΔg := mul_le_mul_of_nonneg_left hg_le hΔ
  have hmul2 := mul_le_mul_of_nonneg_left hΔg hn0
  have hrew : (n : ℝ) * (l * ∫ a, f a ∂μ - Δ * ∫ a, |g a| ∂μ) =
      l * ((n : ℝ) * ∫ a, f a ∂μ) - (n : ℝ) * (Δ * ∫ a, |g a| ∂μ) := by ring
  rw [hrew, hf_norm, mul_one] at hmul
  linarith

/-- **Appendix A (`wall:cor`) reversal-shift lemma:**
Let `ψ : ℝ → E → E` be a flow (`ψ 0 = id`, `ψ (s + t) = ψ s ∘ ψ t`) and `R : E → E` an involution
(`R ∘ R = id`) reversing the flow (`R (ψ t x) = ψ (-t) (R x)`).
If a map `h : E' → E` and an involution `R' : E' → E'` satisfy `R (h (R' x)) = ψ b (h x)`
for a constant `b : ℝ`, then the shifted map `h'(x) = ψ (b / 2) (h x)` commutes with reversal:
`R (h' (R' x)) = h' x` for all `x`. -/
theorem wall_reversal_shift {E E' : Type*}
    (ψ : ℝ → E → E) (R : E → E) (R' : E' → E') (h : E' → E) (b : ℝ)
    (hψ_add : ∀ s t y, ψ s (ψ t y) = ψ (s + t) y)
    (hR_flow : ∀ t y, R (ψ t y) = ψ (-t) (R y))
    (hshift : ∀ x, R (h (R' x)) = ψ b (h x)) :
    let h' : E' → E := fun x => ψ (b / 2) (h x)
    ∀ x, R (h' (R' x)) = h' x := by
  intro h' x
  change R (ψ (b / 2) (h (R' x))) = ψ (b / 2) (h x)
  rw [hR_flow, hshift, hψ_add]
  congr 1
  ring

end MovingWalls

end AlmostSymmetric.EntropyAndWalls
