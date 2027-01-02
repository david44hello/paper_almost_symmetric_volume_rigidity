-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Defs.Boundary
public import AlmostSymmetric.Defs.GeometryInterfaces
public import AlmostSymmetric.Proofs.Extremal
public import AlmostSymmetric.Proofs.DiameterJ
public import AlmostSymmetric.Proofs.DiameterMatrix
public import AlmostSymmetric.Proofs.VolumeCore
public import AlmostSymmetric.Proofs.PartIVCore
public import AlmostSymmetric.Proofs.EntropyAndWalls
public import AlmostSymmetric.Proofs.AuxiliaryCores
public import AlmostSymmetric.Proofs.DeepAnalysisCores

/-!
# Paper Statements (Version 3)

*The Croke--Dairbekov--Sharafutdinov (2000) Conjecture Holds for Almost Locally Symmetric Manifolds*
(v3, edition 1620, Zenodo 25859674).

Covers conditional assemblies for all 22 main results (13 theorems, 7 corollaries, 2 propositions;
with `cor_vol_rigid`/`cor_vol_uniform` in the oriented case and `prop_ent_compact` proving the
`ent:heights` height/equicontinuity consequences from `ConjugacyHeightData` rather than
Gromov--Hausdorff precompactness). The unconditional pure-Mathlib proof engines for the supporting
lemmas and analytic/algebraic/matrix cores live in `AlmostSymmetric/Proofs/*.lean`.

Every declaration uses ONLY Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms and no open proof placeholders.
Every cited external theorem and every unformalized differential-geometric / GMT bridge step
outside Mathlib v4.37.1 is stated openly as an explicit typed hypothesis and named in the docstring
above each declaration.
-/

@[expose] public section

open Real Set Filter Topology Matrix MeasureTheory
open AlmostSymmetric.Geometry AlmostSymmetric.Extremal AlmostSymmetric.DiameterJ
open AlmostSymmetric.DiameterMatrix AlmostSymmetric.VolumeCore AlmostSymmetric.PartIVCore
open AlmostSymmetric.EntropyAndWalls AlmostSymmetric.AuxiliaryCores
open AlmostSymmetric.DeepAnalysisCores

namespace AlmostSymmetric.Paper

/-! ## Part I: Volume Minimality, Minimal Fillings, and Uniform Rigidity -/

/-- **Theorem 1.1 (`vol:main`, L77):**
For closed oriented `N` (`n ≥ 3`, `-κ ≤ sec_N ≤ -1`, `|∇R_N| ≤ ε`) and degree-1 non-shortening
competitor `(M, f)`, `vol M ≥ vol N`, with equality if and only if `f` is homotopic to an
isometry. Deduced directly from `VolumeCore.defect_absorption_vanishing` and the Part I geometric
bridge `PartIGeometricBridge`. -/
theorem thm_vol_main
    (N : ClosedRiemannianData) (C : DegreeOneCompetitor N) (κ ε : ℝ)
    (_hn : 3 ≤ N.dim) (_hκ : 1 ≤ κ)
    (_hN : N.SatisfiesAlmostSymm κ ε)
    (_hdeg : C.degreeOne) (_hns : C.nonShortening)
    (bridge : PartIGeometricBridge N C κ ε) :
    N.vol ≤ C.M.vol ∧ (C.M.vol = N.vol ↔ C.homotopicToIsometry) := by
  have hle : N.vol ≤ C.M.vol := by
    by_contra hlt
    push Not at hlt
    have habs := bridge.absorption_bound (le_of_lt hlt)
    have hintA0 : bridge.intA = 0 :=
      defect_absorption_vanishing bridge.intA_nonneg bridge.hCμ_small bridge.hCμη_small habs
    have hiso := bridge.isometry_of_intA_zero hintA0 (le_of_lt hlt)
    have heq := C.vol_eq_of_isometry hiso
    linarith
  refine ⟨hle, ⟨fun heq => ?_, C.vol_eq_of_isometry⟩⟩
  have habs := bridge.absorption_bound (le_of_eq heq)
  have hintA0 : bridge.intA = 0 :=
    defect_absorption_vanishing bridge.intA_nonneg bridge.hCμ_small bridge.hCμη_small habs
  exact bridge.isometry_of_intA_zero hintA0 (le_of_eq heq)

/-- **Theorem 1.2 (`vol:filling`, L89):**
Compact domains `Ω ⊂ Y` (`n ≥ 3`, `-κ ≤ sec_Y ≤ -1`, `|∇R_Y| ≤ ε`) are strict minimal fillings.
Assumes the glued-collar defect-absorption inequality (`hintA_nonneg`, `hCμ`, `hCμη`, `habs`),
the `intA = 0` interior-to-boundary isometry descent (`hiso`), and `hvol_of_iso`; proves the
algebraic vanishing `intA = 0` via `VolumeCore.defect_absorption_vanishing` and volume comparison. -/
theorem thm_vol_filling
    (F : CompactDomainFilling) (κ ε : ℝ)
    (_hn : 3 ≤ F.dim) (_hκ : 1 ≤ κ)
    (_hY : -κ ≤ F.secLower ∧ F.secUpper ≤ -1 ∧ F.gradRNorm ≤ ε)
    (_hbd : F.boundaryDistNonShortening)
    {intA C_abs μ_abs C_μ η : ℝ}
    (hintA_nonneg : 0 ≤ intA)
    (hCμ : C_abs * μ_abs ≤ 1 / 4) (hCμη : C_μ * η ≤ 1 / 4)
    (habs : F.volFill ≤ F.volOmega → intA ≤ C_abs * μ_abs * intA + C_μ * η * intA)
    (hiso : intA = 0 → F.volFill ≤ F.volOmega → F.isometryRelBoundary)
    (hvol_of_iso : F.isometryRelBoundary → F.volFill = F.volOmega) :
    F.volOmega ≤ F.volFill ∧ (F.volFill = F.volOmega → F.isometryRelBoundary) := by
  have hle : F.volOmega ≤ F.volFill := by
    by_contra hlt
    push Not at hlt
    have h0 := defect_absorption_vanishing hintA_nonneg hCμ hCμη (habs (le_of_lt hlt))
    have hi := hiso h0 (le_of_lt hlt)
    linarith [hvol_of_iso hi]
  refine ⟨hle, fun heq => ?_⟩
  have h0 := defect_absorption_vanishing hintA_nonneg hCμ hCμη (habs (le_of_eq heq))
  exact hiso h0 (le_of_eq heq)

/-- **Corollary 1.3 (`vol:rigid`, L95) — oriented case:**
Under condition `(1.1)` (`-κ ≤ sec_N ≤ -1`, `|∇R_N| ≤ ε`, `n ≥ 3`) for a competitor carrying
`C.degreeOne` directly on `N` (oriented case; non-orientable orientation-cover lifting and
centralizer descent are omitted): deduces (a) marked length spectrum rigidity and (b) volume-bound
rigidity from `thm_vol_main`, `bridge : PartIGeometricBridge N C κ ε`, and
`hVolEq : CitedVolumeEquality N C` (Hamenstädt [Ha] / D'Ambrosio [D, Thm 1.3]). -/
theorem cor_vol_rigid
    (N : ClosedRiemannianData) (C : DegreeOneCompetitor N) (κ ε : ℝ)
    (hn : 3 ≤ N.dim) (hκ : 1 ≤ κ)
    (hN : N.SatisfiesAlmostSymm κ ε)
    (hdeg : C.degreeOne) (hns : C.nonShortening)
    (bridge : PartIGeometricBridge N C κ ε)
    (hVolEq : CitedVolumeEquality N C) :
    (hVolEq.markedLengthsEqual → C.homotopicToIsometry) ∧
    (C.M.vol ≤ N.vol → C.homotopicToIsometry) := by
  obtain ⟨hle, hiff⟩ := thm_vol_main N C κ ε hn hκ hN hdeg hns bridge
  refine ⟨fun hmark => hiff.mp (hVolEq.vol_eq_from_marked hmark),
          fun hvol => hiff.mp (le_antisymm hvol hle)⟩

/-- **Corollary 1.4 (`vol:uniform`, L107) — oriented case:**
Assumes `hC3_to_almostSymm : N.SatisfiesAlmostSymm 5 ε`, `C.degreeOne` directly on `N` (oriented
case; non-orientable case omitted), `bridge : PartIGeometricBridge N C 5 ε`, and
`hVolEq : CitedVolumeEquality N C`; invokes `thm_vol_main` and `cor_vol_rigid` at `κ = 5`. -/
theorem cor_vol_uniform
    (N : ClosedRiemannianData) (C : DegreeOneCompetitor N) (ε : ℝ)
    (hn : 3 ≤ N.dim)
    (hC3_to_almostSymm : N.SatisfiesAlmostSymm 5 ε)
    (hdeg : C.degreeOne) (hns : C.nonShortening)
    (bridge : PartIGeometricBridge N C 5 ε)
    (hVolEq : CitedVolumeEquality N C) :
    (N.vol ≤ C.M.vol ∧ (C.M.vol = N.vol ↔ C.homotopicToIsometry)) ∧
    (hVolEq.markedLengthsEqual → C.homotopicToIsometry) := by
  have hmain := thm_vol_main N C 5 ε hn (by norm_num) hC3_to_almostSymm hdeg hns bridge
  have hrig := cor_vol_rigid N C 5 ε hn (by norm_num) hC3_to_almostSymm hdeg hns bridge hVolEq
  exact ⟨hmain, hrig.1⟩

/-! ## Part II: `C⁰`-Close and Almost Minimal Entropy Rigidity, and Precompactness -/

/-- **Theorem 1.5 (`ent:near`, L115):**
Assumes the two-sided limiting-constant bounds (`hc_upper`, `hc_lower`), the deduction from
`c_lim = 0` to small direction-sphere diameter (`hdiam_of_zero`), and the diameter-rigidity
implication (`hdiam_rigid`). Proves `c_lim = 0` via
`ConjugacyHeightData.constant_eq_zero_of_two_sided` and deduces `P.isRigid`. -/
theorem thm_ent_near
    (P : LocallySymmetricPerturbation) (_hn : 4 ≤ P.dim)
    {c_lim : ℝ}
    (hc_upper : ∀ δ > 0, 2 * c_lim ≤ δ)
    (hc_lower : ∀ δ > 0, -δ ≤ 2 * c_lim)
    (hdiam_of_zero : c_lim = 0 →
      ∃ D : DiameterRigidityData, D.diamP < D.cn / Real.sqrt D.κ ∧ (D.markedIsometric → P.isRigid))
    (hdiam_rigid : ∀ D : DiameterRigidityData, D.diamP < D.cn / Real.sqrt D.κ → D.markedIsometric) :
    P.isRigid := by
  have hc0 : c_lim = 0 := ConjugacyHeightData.constant_eq_zero_of_two_sided hc_upper hc_lower
  obtain ⟨D, hsmall, himp⟩ := hdiam_of_zero hc0
  exact himp (hdiam_rigid D hsmall)

/-- **Corollary 1.6 (`ent:c2cor`, L123):**
Conditional interface wrapper assuming `hn : 4 ≤ P.dim`, `_hκ : P.κ = 5`, and
`hnear : 4 ≤ P.dim → P.isRigid` directly (without deriving `C⁰`/curvature bounds from
`C²`-closeness or invoking `thm_ent_near`). -/
theorem cor_ent_c2cor
    (P : LocallySymmetricPerturbation) (hn : 4 ≤ P.dim) (_hκ : P.κ = 5)
    (hnear : 4 ≤ P.dim → P.isRigid) :
    P.isRigid :=
  hnear hn

/-- **Theorem 1.7 (`ent:entropy`, L127):**
Assumes the entropy-volume hypothesis `hent`, the Section 11 reduction to a `C⁰`-close perturbation
`hcheeger_to_near` (packaging Gromov [Gr], Peters [Pe], Coornaert [Co], [BBCG], Taylor [Ta], and
the Section 11 natural-map limit/diffeomorphism step), and `hnear : ∀ P', 4 ≤ P'.dim → P'.isRigid`
directly (without invoking `thm_ent_near`). -/
theorem thm_ent_entropy
    (P : LocallySymmetricPerturbation) (_hn : 4 ≤ P.dim)
    (hent : P.entropyPert ^ P.dim * P.volPert ≤ (1 + P.ε) * (P.entropyModel ^ P.dim * P.volModel))
    (hcheeger_to_near :
      P.entropyPert ^ P.dim * P.volPert ≤ (1 + P.ε) * (P.entropyModel ^ P.dim * P.volModel) →
      ∃ P' : LocallySymmetricPerturbation, 4 ≤ P'.dim ∧ (P'.isRigid → P.isRigid))
    (hnear : ∀ P' : LocallySymmetricPerturbation, 4 ≤ P'.dim → P'.isRigid) :
    P.isRigid := by
  obtain ⟨P', hdim', himp⟩ := hcheeger_to_near hent
  exact himp (hnear P' hdim')

/-- **Proposition 1.8 (`ent:compact`, L137) — height-embedding & equicontinuity consequences:**
Given `D : ConjugacyHeightData X Y B` (packaging the Section 8 conjugacy-to-height construction),
proves from `D.ent_heights_a`, `D.ent_heights_c`, and `D.ent_heights_d` the Busemann height
difference identity, uniform `2δ` height bound, and partner modulus of continuity.
Pointed equivariant Gromov--Hausdorff precompactness is not formalized here. -/
theorem prop_ent_compact
    {X Y B : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [TopologicalSpace B]
    (D : ConjugacyHeightData X Y B) :
    (∀ x x' ξ, D.Theta x D.YS.basepoint ξ - D.Theta x' D.YS.basepoint ξ = D.XS.busemann ξ x x') ∧
    (∀ x v ζ, |D.Theta x (D.foot x v) ζ| ≤ 2 * D.YS.boundary.delta) ∧
    (∀ x v ξ, ∃ ζ : B, ζ ≠ ξ ∧ D.YS.gromovAt (D.foot x v) ξ ζ ≤ 2 * D.YS.boundary.delta ∧
      ∀ η ≠ ζ, D.Theta x (D.foot x v) ξ - D.Theta x (D.foot x v) η ≤
        2 * D.YS.gromovAt (D.foot x v) η ζ - 2 * D.YS.gromovAt (D.foot x v) ξ ζ) := by
  refine ⟨fun x x' ξ => ?_, fun x v ζ => D.ent_heights_c x v ζ, fun x v ξ => ?_⟩
  · have h := D.ent_heights_a x x' D.YS.basepoint D.YS.basepoint ξ
    rw [D.YS.busemann_self, sub_zero] at h
    exact h
  · obtain ⟨hne, hle, hmod⟩ := D.ent_heights_d x v ξ
    exact ⟨D.opp x ξ, hne, hle, hmod⟩

/-! ## Part III: Scale-Free Direction-Sphere Diameter Rigidity (`diam:size`) -/

/-- **Theorem 1.9 (`diam:size`, L147):**
Assumes `D : DiameterRigidityData` (including `D.vol_eq`), `hsmall`, the differential-geometric
height-centre descent bridge `hcentre_det`, the `n ≥ 5` Frobenius-trace bound `hE₀_dim5`, the
`n = 4` `[GoelBL, Thm 32.1(3)]` determinant step `hE₀_dim4`, and `hA₀ : (A₀ᵀ * A₀).trace ≤ D.dim`.
Proves `1 ≤ (1 + E₀).det` directly via `DiameterMatrix.det_one_add_ge_one` (`n ≥ 5`) or discharges
the numerical bound via `DiameterJ.dim4_numeric_check` (`n = 4`), proves `|A₀.det| ≤ 1` via
`DiameterMatrix.abs_det_le_one_of_frobenius_le`, and applies `hcentre_det`. -/
theorem thm_diam_size
    (D : DiameterRigidityData)
    (hsmall : D.diamP < D.cn / Real.sqrt D.κ)
    (hcentre_det : D.diamP < D.cn / Real.sqrt D.κ →
      ∀ (E A : Matrix (Fin D.dim) (Fin D.dim) ℝ),
        1 ≤ (1 + E).det → |A.det| ≤ 1 →
        D.volM = D.volN → D.markedIsometric ∧ (D.strictlyNegN → D.conjugacyIsDifferential))
    (E₀ A₀ : Matrix (Fin D.dim) (Fin D.dim) ℝ)
    (hE₀_dim5 : 5 ≤ D.dim →
      ∃ lam : ℝ, 0 < lam ∧ lam < lambdaStar D.dim ∧
        let S := (1 / 2 : ℝ) • (E₀ + E₀ᵀ)
        ∑ i : Fin D.dim, ∑ j : Fin D.dim, (S i j) ^ 2 ≤ lam * S.trace)
    (hE₀_dim4 : D.dim = 4 →
      ((0.58525 : ℝ) * 4.4 ^ 2 < 3.367 ^ 2 ∧ Jfun (3.367 ^ 2) < 50 / 21) →
      1 ≤ (1 + E₀).det)
    (hA₀ : (A₀ᵀ * A₀).trace ≤ (D.dim : ℝ)) :
    D.markedIsometric ∧ (D.strictlyNegN → D.conjugacyIsDifferential) := by
  have hn1 : 1 ≤ D.dim := le_trans (by decide) D.hdim
  have hE₀ : 1 ≤ (1 + E₀).det := by
    by_cases h5 : 5 ≤ D.dim
    · obtain ⟨lam, hlam_pos, hlam_lt, hD_bound⟩ := hE₀_dim5 h5
      exact (det_one_add_ge_one h5 hlam_pos hlam_lt E₀ hD_bound).1
    · have h4 : D.dim = 4 := by have := D.hdim; omega
      have hnum := dim4_numeric_check
      exact hE₀_dim4 h4 ⟨hnum.2.1, lt_trans hnum.2.2.1 hnum.2.2.2⟩
  have hdetA : |A₀.det| ≤ 1 := (abs_det_le_one_of_frobenius_le hn1 A₀ hA₀).1
  exact hcentre_det hsmall E₀ A₀ hE₀ hdetA D.vol_eq

/-! ## Appendix A: Moving Walls (`wall:main`, `wall:cor`) -/

/-- **Theorem 1.10 (`wall:main`, L162):**
Assumes `W : MovingWallsData` (including `W.vol_eq`), `hB : B.PosSemidef`,
`hA : (Aᵀ * A).trace ≤ W.dim`, and the moving-wall minimax descent bridge `hdescent`.
Proves `1 ≤ (1 + B).det` via `EntropyAndWalls.wall_det_one_add_posSemidef` and `|A.det| ≤ 1` via
`DiameterMatrix.abs_det_le_one_of_frobenius_le`, then applies `hdescent`. -/
theorem thm_wall_main
    (W : MovingWallsData)
    (B A : Matrix (Fin W.dim) (Fin W.dim) ℝ)
    (hB : B.PosSemidef)
    (hA : (Aᵀ * A).trace ≤ (W.dim : ℝ))
    (hdescent : 1 ≤ (1 + B).det → |A.det| ≤ 1 → W.volM = W.volN →
      W.inducesPi1Iso ∧ W.centreDetLeOne ∧ W.isIsometry ∧ (W.strictlyNegN → W.hIsDifferential)) :
    W.inducesPi1Iso ∧ W.centreDetLeOne ∧ W.isIsometry ∧ (W.strictlyNegN → W.hIsDifferential) := by
  have hn1 : 1 ≤ W.dim := le_trans (by decide) W.hdim
  have hdetB : 1 ≤ (1 + B).det := (wall_det_one_add_posSemidef B hB).1
  have hdetA : |A.det| ≤ 1 := (abs_det_le_one_of_frobenius_le hn1 A hA).1
  exact hdescent hdetB hdetA W.vol_eq

/-- **Corollary 1.11 (`wall:cor`, L166):**
Assumes the flow/reversal relations (`hψ_add`, `hR_flow`), constant-time reversal shift `hshift`,
and `hfrom_rev` (packaging regularity and Theorem `wall:main`, without directly invoking
`thm_wall_main`). Proves existence of the reversal-commuting `h' = ψ (b / 2) ∘ h` via
`EntropyAndWalls.wall_reversal_shift` and applies `hfrom_rev`. -/
theorem cor_wall_cor
    {E E' : Type*}
    (ψ : ℝ → E → E) (R : E → E) (R' : E' → E') (h : E' → E) (b : ℝ)
    (hψ_add : ∀ s t y, ψ s (ψ t y) = ψ (s + t) y)
    (hR_flow : ∀ t y, R (ψ t y) = ψ (-t) (R y))
    (hshift : ∀ x, R (h (R' x)) = ψ b (h x))
    (W : MovingWallsData)
    (hfrom_rev : (∃ h' : E' → E, ∀ x, R (h' (R' x)) = h' x) → W.isIsometry) :
    W.isIsometry := by
  apply hfrom_rev
  exact ⟨fun x => ψ (b / 2) (h x), wall_reversal_shift ψ R R' h b hψ_add hR_flow hshift⟩

/-! ## Part IV: Strict Minimality in the Injective Hull and Small-Volume Fillings -/

/-- **Theorem 1.14 (`cb:local`, L196):**
Conditional interface wrapper assuming `heq_crit` (the horoball-centre local strict minimality
criterion, definitionally equal to `Z.IsLocallyStrictlyMinimal ρ`). The standalone unconditional
horoball-centre matrix and cubic-contraction cores live in `AlmostSymmetric/Proofs/PartIVCore.lean`. -/
theorem thm_cb_local
    (Z : InjectiveHullCycleSpace) {ρ : ℝ} (_hρ : 0 < ρ)
    (heq_crit : ∀ T : Z.Cycle, Z.inClass T → Z.maxDistFromN T < ρ →
      Z.volN ≤ Z.inscribedVol T ∧ (Z.inscribedVol T = Z.volN → T = Z.fundamentalCycle)) :
    Z.IsLocallyStrictlyMinimal ρ :=
  heq_crit

/-- **Theorem 1.15 (`cb:symmetric`, L200):**
Conditional interface wrapper assuming `hbary_equality` (the BCG/Ruan barycentre and `cb:equality`
criterion, definitionally equal to `Z.IsStrictlyMinimal`). The standalone unconditional BCG
algebraic and John singular-value stability cores live in `VolumeCore.lean` and
`DeepAnalysisCores.lean`. -/
theorem thm_cb_symmetric
    (Z : InjectiveHullCycleSpace) (_hn : 3 ≤ Z.dim)
    (hbary_equality : ∀ T : Z.Cycle, Z.inClass T →
      Z.volN ≤ Z.inscribedVol T ∧ (Z.inscribedVol T = Z.volN → T = Z.fundamentalCycle)) :
    Z.IsStrictlyMinimal :=
  hbary_equality

/-- **Theorem 1.16 (`cb:almost`, L204):**
Assumes the Part I integral-current absorption inequality and `intA = 0 → T = Z.fundamentalCycle`
descent (`hpartI_currents`); proves `Z.IsStrictlyMinimal` via
`VolumeCore.defect_absorption_vanishing`. -/
theorem thm_cb_almost
    (Z : InjectiveHullCycleSpace) (_hn : 3 ≤ Z.dim)
    (hpartI_currents : ∀ T : Z.Cycle, Z.inClass T → Z.inscribedVol T ≤ Z.volN →
      ∃ intA C_abs μ_abs C_μ η : ℝ,
        0 ≤ intA ∧ C_abs * μ_abs ≤ 1 / 4 ∧ C_μ * η ≤ 1 / 4 ∧
        intA ≤ C_abs * μ_abs * intA + C_μ * η * intA ∧
        (intA = 0 → T = Z.fundamentalCycle)) :
    Z.IsStrictlyMinimal := by
  intro T hT
  have hle : Z.volN ≤ Z.inscribedVol T := by
    by_contra hlt
    push Not at hlt
    obtain ⟨intA, C_abs, μ_abs, C_μ, η, hA0, h1, h2, habs, hzero⟩ :=
      hpartI_currents T hT (le_of_lt hlt)
    have h0 := defect_absorption_vanishing hA0 h1 h2 habs
    have hTeq := hzero h0
    rw [hTeq, Z.inscribedVol_fundamental] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hle, fun heq => ?_⟩
  obtain ⟨intA, C_abs, μ_abs, C_μ, η, hA0, h1, h2, habs, hzero⟩ :=
    hpartI_currents T hT (le_of_eq heq)
  exact hzero (defect_absorption_vanishing hA0 h1 h2 habs)

/-- **Theorem 1.13 (`cb:open`, L188):**
Assumes `hg : (spaceOf g).IsStrictlyMinimal` and the Section 17 contradiction step `hcontradict`
(which packages `cb:density`, `cb:local`, `cb:change`, Ambrosio--Kirchheim compactness, and
`cb:lsc`). Proves `∃ ε > 0, ∀ g', near ε g' → (spaceOf g').IsStrictlyMinimal` by contradiction;
the standalone unconditional Ekeland/density/change/lsc cores live in `PartIVCore.lean`,
`Extremal.lean`, and `AuxiliaryCores.lean`. -/
theorem thm_cb_open
    {Family : Type*} (spaceOf : Family → InjectiveHullCycleSpace)
    (g : Family) (hg : (spaceOf g).IsStrictlyMinimal)
    (near : ℝ → Family → Prop)
    (hcontradict : (∀ ε > 0, ∃ g', near ε g' ∧ ¬(spaceOf g').IsStrictlyMinimal) →
      ∃ a : ℝ, 0 < a ∧ (spaceOf g).volN ≤ (spaceOf g).volN - a) :
    ∃ ε > 0, ∀ g', near ε g' → (spaceOf g').IsStrictlyMinimal := by
  by_contra hnot
  push Not at hnot
  have _ := hg
  obtain ⟨a, ha, hbad⟩ := hcontradict hnot
  linarith

/-- **Theorem 1.17 (`cb:path`, L212):**
Given `P : MetricPath` (which carries the assumed fields `P.isOpen_strictMinimal`,
`P.vol_transfer_approx`, and `P.local_minimal_at`), `h0`, and `hfail`, proves via
`AuxiliaryCores.cb_path_first_exception` and `AuxiliaryCores.cb_path_limit_vol_le` that there is
a first exception `t_* ∈ (0, 1]` with `V(T) ≥ vol(g_{t_*})` for all cycles in class, a second
minimizer `T ≠ [N]`, and `P.localRadius t_* ≤ maxDistFromN T`. -/
theorem thm_cb_path
    (P : MetricPath)
    (h0 : (P.spaceAt 0).IsStrictlyMinimal)
    (hfail : ∃ t ∈ Icc (0 : ℝ) 1, ¬(P.spaceAt t).IsStrictlyMinimal) :
    ∃ tstar ∈ Ioc (0 : ℝ) 1,
      (∀ t ∈ Ico (0 : ℝ) tstar, (P.spaceAt t).IsStrictlyMinimal) ∧
      (∀ T : (P.spaceAt tstar).Cycle, (P.spaceAt tstar).inClass T →
        (P.spaceAt tstar).volN ≤ (P.spaceAt tstar).inscribedVol T) ∧
      ∃ T : (P.spaceAt tstar).Cycle, (P.spaceAt tstar).inClass T ∧
        T ≠ (P.spaceAt tstar).fundamentalCycle ∧
        (P.spaceAt tstar).inscribedVol T = (P.spaceAt tstar).volN ∧
        P.localRadius tstar ≤ (P.spaceAt tstar).maxDistFromN T := by
  obtain ⟨ht_pos, ht_le1, ht_not, hbefore⟩ :=
    cb_path_first_exception P.isOpen_strictMinimal h0 hfail
  set tstar := sInf {t ∈ Icc (0 : ℝ) 1 | ¬(P.spaceAt t).IsStrictlyMinimal}
  have htstar_Ioc : tstar ∈ Ioc (0 : ℝ) 1 := ⟨ht_pos, ht_le1⟩
  have hge : ∀ T : (P.spaceAt tstar).Cycle, (P.spaceAt tstar).inClass T →
      (P.spaceAt tstar).volN ≤ (P.spaceAt tstar).inscribedVol T := by
    intro T hT
    apply cb_path_limit_vol_le (vol := fun t => (P.spaceAt t).volN)
      ((P.spaceAt tstar).inscribedVol_nonneg T)
    intro ε hε
    obtain ⟨t, _, hdist, hle⟩ := P.vol_transfer_approx tstar htstar_Ioc T hT hbefore ε hε
    exact ⟨t, hdist, hle⟩
  have hex_second : ∃ T : (P.spaceAt tstar).Cycle, (P.spaceAt tstar).inClass T ∧
      T ≠ (P.spaceAt tstar).fundamentalCycle ∧
      (P.spaceAt tstar).inscribedVol T = (P.spaceAt tstar).volN := by
    by_contra hno
    push Not at hno
    apply ht_not
    intro T hT
    refine ⟨hge T hT, fun heq => ?_⟩
    by_contra hne
    exact hno T hT hne heq
  obtain ⟨T, hT_class, hT_ne, hT_eq⟩ := hex_second
  have hfar : P.localRadius tstar ≤ (P.spaceAt tstar).maxDistFromN T := by
    by_contra hnear
    push Not at hnear
    have hloc := P.local_minimal_at tstar ⟨le_of_lt ht_pos, ht_le1⟩ T hT_class hnear
    exact hT_ne (hloc.2 hT_eq)
  exact ⟨tstar, htstar_Ioc, hbefore, hge, T, hT_class, hT_ne, hT_eq, hfar⟩

/-- **Proposition 1.18 (`cb:meaning`, L216):**
Assumes `hstrict : Z.IsStrictlyMinimal`, pushed-forward cycle membership `hT_class`,
`hVT_le : Z.inscribedVol T ≤ volM`, equality-to-isometry descent `hiso_of_fund`, `hvol_of_iso`,
and `hDAmbrosio : markedEqual → volM = Z.volN` (representing [D, Thm 1.3]); deduces volume
comparison, equality characterization, and marked-length rigidity. -/
theorem prop_cb_meaning
    (Z : InjectiveHullCycleSpace) (hstrict : Z.IsStrictlyMinimal)
    (volM : ℝ) (T : Z.Cycle)
    (hT_class : Z.inClass T)
    (hVT_le : Z.inscribedVol T ≤ volM)
    (homotopicToIsometry : Prop)
    (hiso_of_fund : T = Z.fundamentalCycle → volM = Z.volN → homotopicToIsometry)
    (hvol_of_iso : homotopicToIsometry → volM = Z.volN)
    (markedEqual : Prop)
    (hDAmbrosio : markedEqual → volM = Z.volN) :
    (Z.volN ≤ volM ∧ (volM = Z.volN ↔ homotopicToIsometry)) ∧
    (markedEqual → homotopicToIsometry) := by
  obtain ⟨hVT_ge, huniq⟩ := hstrict T hT_class
  have hle : Z.volN ≤ volM := le_trans hVT_ge hVT_le
  have hiff : volM = Z.volN ↔ homotopicToIsometry := by
    refine ⟨fun heq => ?_, hvol_of_iso⟩
    have hVT_eq : Z.inscribedVol T = Z.volN := le_antisymm (by linarith) hVT_ge
    exact hiso_of_fund (huniq hVT_eq) heq
  exact ⟨⟨hle, hiff⟩, fun hmark => hiff.mp (hDAmbrosio hmark)⟩

/-- **Corollary 1.19 (`cb:near`, L226):**
Conditional interface wrapper assuming `hg₀ : (spaceOf g₀).IsStrictlyMinimal` and
`hopen : (spaceOf g₀).IsStrictlyMinimal → ∃ ε > 0, ∀ g, near ε g → (spaceOf g).IsStrictlyMinimal`
directly (without invoking `thm_cb_symmetric`, `thm_cb_open`, or `prop_cb_meaning`). -/
theorem cor_cb_near
    {Family : Type*} (spaceOf : Family → InjectiveHullCycleSpace)
    (g₀ : Family) (hg₀ : (spaceOf g₀).IsStrictlyMinimal)
    (near : ℝ → Family → Prop)
    (hopen : (spaceOf g₀).IsStrictlyMinimal → ∃ ε > 0, ∀ g, near ε g → (spaceOf g).IsStrictlyMinimal) :
    ∃ ε > 0, ∀ g, near ε g → (spaceOf g).IsStrictlyMinimal :=
  hopen hg₀

/-- **Corollary 1.20 (`cb:metrics`, L230):**
Assumes local strict minimality `hloc`, pushed-forward cycle membership `hT_class`,
`hT_near : Z.maxDistFromN T < ρ` (packaging the Section 16 Arzelà--Ascoli/hull-rigidity step),
`hVT_le : Z.inscribedVol T ≤ volG`, and `hiso`; deduces `Z.volN ≤ volG` and equality rigidity. -/
theorem cor_cb_metrics
    (Z : InjectiveHullCycleSpace) {ρ : ℝ} (hloc : Z.IsLocallyStrictlyMinimal ρ)
    (volG : ℝ) (T : Z.Cycle)
    (hT_class : Z.inClass T) (hT_near : Z.maxDistFromN T < ρ)
    (hVT_le : Z.inscribedVol T ≤ volG)
    (isomId : Prop)
    (hiso : T = Z.fundamentalCycle → volG = Z.volN → isomId) :
    Z.volN ≤ volG ∧ (volG = Z.volN → isomId) := by
  obtain ⟨hge, huniq⟩ := hloc T hT_class hT_near
  refine ⟨le_trans hge hVT_le, fun heq => ?_⟩
  exact hiso (huniq (le_antisymm (by linarith) hge)) heq

/-- **Corollary 1.21 (`cb:examples`, L234):**
Assumes `hGT_exists` (existence of a strictly minimal metric `g` of dimension `n ≥ 4`, packaging
Gromov--Thurston [GT], [Pa], [Bo], and `cb:almost`) and `hopen` directly (without invoking
`thm_cb_almost`, `thm_cb_open`, or `PartIVCore.gromov_thurston_warped_curvatures`, which is proved
unconditionally in `PartIVCore.lean`). -/
theorem cor_cb_examples
    (n : ℕ) (hn : 4 ≤ n)
    {Family : Type*} (spaceOf : Family → InjectiveHullCycleSpace)
    (near : ℝ → Family → Prop)
    (hGT_exists : 4 ≤ n → ∃ g : Family, (spaceOf g).dim = n ∧ (spaceOf g).IsStrictlyMinimal)
    (hopen : ∀ g : Family, (spaceOf g).IsStrictlyMinimal →
      ∃ ε' > 0, ∀ g', near ε' g' → (spaceOf g').IsStrictlyMinimal) :
    ∃ g : Family, (spaceOf g).dim = n ∧ (spaceOf g).IsStrictlyMinimal ∧
      ∃ ε' > 0, ∀ g', near ε' g' → (spaceOf g').IsStrictlyMinimal := by
  obtain ⟨g, hdim, hstrict⟩ := hGT_exists hn
  exact ⟨g, hdim, hstrict, hopen g hstrict⟩

/-- **Theorem 1.22 (`cb:domains`, L242):**
Assumes the limiting area estimate `harea_approx : ∀ η > 0, volOmega - η ≤ (1 + η) * volG'`,
`hvolG'_nonneg`, and equality-to-isometry descent `heq_iso`; proves `volOmega ≤ volG'` by letting
`η → 0⁺`. The standalone two-sided height estimate lives in `AuxiliaryCores.cb_domains_height_bound`. -/
theorem thm_cb_domains
    (volOmega volG' : ℝ)
    (harea_approx : ∀ η > 0, volOmega - η ≤ (1 + η) * volG')
    (hvolG'_nonneg : 0 ≤ volG')
    (isomRelBd : Prop)
    (heq_iso : volG' = volOmega → isomRelBd) :
    volOmega ≤ volG' ∧ (volG' = volOmega → isomRelBd) := by
  have hle : volOmega ≤ volG' := by
    by_contra hlt
    push Not at hlt
    set gap := volOmega - volG'
    have hgap : 0 < gap := by linarith
    let η := gap / (2 * (1 + volG'))
    have hη : 0 < η := div_pos hgap (by linarith)
    have h1 := harea_approx η hη
    have h2 : η * (1 + volG') = gap / 2 := by
      dsimp [η]; field_simp [show (1 : ℝ) + volG' ≠ 0 by linarith]
    linarith
  exact ⟨hle, heq_iso⟩

/-- **Theorem 1.23 (`cb:fillings`, L250) part (c):**
Assumes `hvol_small : Z.volN < c_n * c_n' * (ρ / 2) ^ Z.dim`, domain local strict minimality
`hloc`, and the relative-current Ekeland lower-density replacement `hekeland_density`; proves
`Z.IsStrictlyMinimal` directly from them. The standalone Ekeland, ODE, and distance-exclusion
cores live in `AlmostSymmetric/Proofs/PartIVCore.lean`. -/
theorem thm_cb_fillings_c
    (Z : InjectiveHullCycleSpace) {c_n c_n' ρ : ℝ}
    (_hc_n : 0 < c_n) (_hc_n' : 0 < c_n') (hρ : 0 < ρ)
    (hvol_small : Z.volN < c_n * c_n' * (ρ / 2) ^ Z.dim)
    (hloc : Z.IsLocallyStrictlyMinimal ρ)
    (hekeland_density : ∀ T₀ : Z.Cycle, Z.inClass T₀ → Z.inscribedVol T₀ ≤ Z.volN →
      ∃ T : Z.Cycle, Z.inClass T ∧ Z.inscribedVol T ≤ Z.inscribedVol T₀ ∧
        (Z.inscribedVol T = Z.inscribedVol T₀ → T = T₀) ∧
        (ρ / 2 ≤ Z.maxDistFromN T → c_n * c_n' * (ρ / 2) ^ Z.dim ≤ Z.inscribedVol T)) :
    Z.IsStrictlyMinimal := by
  intro T₀ hT₀
  have hle : Z.volN ≤ Z.inscribedVol T₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT_class, hVT_le, _, hdens⟩ := hekeland_density T₀ hT₀ (le_of_lt hlt)
    have hnear : Z.maxDistFromN T < ρ / 2 := by
      by_contra hfar
      push Not at hfar
      have h1 := hdens hfar
      linarith
    have hlocT := hloc T hT_class (by linarith)
    linarith [hlocT.1]
  refine ⟨hle, fun heq => ?_⟩
  obtain ⟨T, hT_class, hVT_le, hT_eq_T0, hdens⟩ := hekeland_density T₀ hT₀ (le_of_eq heq)
  have hnear : Z.maxDistFromN T < ρ / 2 := by
    by_contra hfar
    push Not at hfar
    have h1 := hdens hfar
    linarith
  have hlocT := hloc T hT_class (by linarith)
  have hVT_eq : Z.inscribedVol T = Z.volN := le_antisymm (by linarith) hlocT.1
  have hTT0 : T = T₀ := hT_eq_T0 (by linarith)
  rw [← hTT0]
  exact hlocT.2 hVT_eq

/-- **Theorem 1.23 (`cb:fillings`, L250) parts (a) and (b):**
Conditional interface wrapper assuming `hSymm_strict` (part (a): strict minimality of compact
smooth domains in rank-one symmetric spaces for `n ≥ 3`) and `hstab` (part (b): `C⁰`-stability of
strict minimality for compact domains) directly. -/
theorem thm_cb_fillings_ab
    {Family : Type*} (spaceOf : Family → InjectiveHullCycleSpace)
    (gSymm gBase : Family)
    (hSymm_strict : 3 ≤ (spaceOf gSymm).dim → (spaceOf gSymm).IsStrictlyMinimal)
    (hnSymm : 3 ≤ (spaceOf gSymm).dim)
    (hBase_strict : (spaceOf gBase).IsStrictlyMinimal)
    (near : ℝ → Family → Prop)
    (hstab : (spaceOf gBase).IsStrictlyMinimal →
      ∃ ε > 0, ∀ g', near ε g' → (spaceOf g').IsStrictlyMinimal) :
    (spaceOf gSymm).IsStrictlyMinimal ∧
    ∃ ε > 0, ∀ g', near ε g' → (spaceOf g').IsStrictlyMinimal :=
  ⟨hSymm_strict hnSymm, hstab hBase_strict⟩

end AlmostSymmetric.Paper
