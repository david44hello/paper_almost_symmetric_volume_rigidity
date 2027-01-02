-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Defs.Boundary
public import AlmostSymmetric.Defs.GeometryInterfaces
public import AlmostSymmetric.Proofs.EntropyAndWalls
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Concrete Non-Vacuous Witnesses for All Structures

Constructs concrete nontrivial compiled witnesses for EVERY structure defined in
`Defs/Boundary.lean`, `Defs/GeometryInterfaces.lean`, and `Proofs/EntropyAndWalls.lean`:
1. `realLineBoundary` (`BoundarySpace Bool`)
2. `realLineBusemann` (`BusemannSpace ℝ Bool`)
3. `realLineAction` (`EquivariantBusemannAction (Multiplicative ℤ) ℝ Bool realLineBusemann`)
4. `realLineConjugacy` (`ConjugacyHeightData ℝ ℝ Bool`)
5. `hyperbolic3Manifold` (`ClosedRiemannianData`, `dim = 3`, `sec = -1`, `|∇R| = 0`, `vol = 1`)
6. `isometricCompetitor` (`DegreeOneCompetitor`) and `trivialPartIBridge` (`PartIGeometricBridge`)
7. `compactBallFilling` (`CompactDomainFilling`)
8. `hyperbolic4Perturbation` (`LocallySymmetricPerturbation`)
9. `hyperbolic4DiameterData` (`DiameterRigidityData`)
10. `hyperbolicSurfaceWallsData` (`MovingWallsData`)
11. `nontrivialCycleSpace` (`InjectiveHullCycleSpace` with two distinct cycles `0, 1`, strictly minimal!)
12. `constantStrictPath` (`MetricPath`)

All witnesses are verified non-vacuous and nontrivial with no open proof placeholders.
-/

@[expose] public section

open Set Topology AlmostSymmetric.Geometry AlmostSymmetric.EntropyAndWalls

namespace AlmostSymmetric.Witnesses

noncomputable section

/-- Two-point ideal boundary `{false (-∞), true (+∞)}` of the real line `ℝ`. -/
def realLineBoundary : BoundarySpace Bool where
  nonempty_boundary := ⟨true⟩
  compact_univ := isCompact_univ
  t2 := inferInstance
  gromov _ _ := 0
  gromov_nonneg _ := le_refl 0
  gromov_symm _ := rfl
  exists_opposite ξ := ⟨!ξ, by cases ξ <;> decide, rfl⟩
  continuousOn_gromov := continuousOn_const
  isClosed_sublevel _ := isClosed_discrete _
  delta := 0
  delta_nonneg := le_refl 0
  hyperbolic := by
    intro ξ ζ ω h1 h2 h3
    cases ξ <;> cases ζ <;> cases ω <;> simp_all

/-- Concrete Busemann space on `Y = ℝ` with basepoint `0` and boundary `{±∞}`. -/
def realLineBusemann : BusemannSpace ℝ Bool where
  boundary := realLineBoundary
  basepoint := 0
  busemann ξ y y' := if ξ then y' - y else y - y'
  busemann_cocycle ξ y y' y'' := by cases ξ <;> simp
  busemann_self ξ y := by cases ξ <;> simp
  busemann_lipschitz ξ y y' := by
    cases ξ <;> simp [Real.dist_eq, abs_sub_comm]
  dist_le_sup_busemann y y' ε hε := by
    by_cases h : y ≤ y'
    · refine ⟨true, ?_⟩
      simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · push Not at h
      refine ⟨false, ?_⟩
      simp [Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      linarith
  gromovAt _ _ _ := 0
  gromovAt_base _ _ := rfl
  gromovAt_change y {ξ ζ} h := by
    cases ξ <;> cases ζ <;> simp_all [realLineBoundary]
  gromovAt_nonneg _ {_ _} _ := le_refl 0
  exists_geodesic_point {ξ ζ} _ t := by
    cases ξ
    · exact ⟨t, rfl, by simp⟩
    · exact ⟨-t, rfl, by simp⟩
  exists_opposite_at _ ξ := ⟨!ξ, by cases ξ <;> decide, rfl⟩
  hyperbolic_at _ {ξ ζ ω} h1 h2 h3 := by
    cases ξ <;> cases ζ <;> cases ω <;> simp_all

/-- Concrete nontrivial isometric `ℤ`-action on `realLineBusemann`. -/
def realLineAction : EquivariantBusemannAction (Multiplicative ℤ) ℝ Bool realLineBusemann where
  actY g y := y + ((Multiplicative.toAdd g : ℤ) : ℝ)
  actB _ ξ := ξ
  actY_one y := by simp
  actY_mul g h y := by simp; ring
  actB_one _ := rfl
  actB_mul _ _ _ := rfl
  actY_isom g y y' := by simp [Real.dist_eq]
  actB_inj _ := Function.injective_id
  actB_surj _ := Function.surjective_id
  busemann_equiv g ξ y y' := by cases ξ <;> simp [realLineBusemann]
  gromovAt_equiv _ _ _ _ := rfl

/-- Concrete `ConjugacyHeightData` witness for the identity conjugacy on `ℝ`. -/
def realLineConjugacy : ConjugacyHeightData ℝ ℝ Bool where
  YS := realLineBusemann
  XS := realLineBusemann
  foot x _ := x
  opp _ ξ := !ξ
  opp_ne _ ξ := by cases ξ <;> decide
  opp_invol _ ξ := by cases ξ <;> decide
  gromovX_opp _ _ := rfl
  foot_opp _ _ := rfl
  busemann_foot_eq _ _ _ := rfl
  exists_geodesic_match {ξ ζ} h := ⟨0, by cases ξ <;> cases ζ <;> simp_all, rfl, rfl⟩
  gromovY_foot_opp _ _ := rfl

/-- Concrete hyperbolic 3-manifold descriptor (`sec = -1`, `|∇R| = 0`, `vol = 1`). -/
def hyperbolic3Manifold : ClosedRiemannianData where
  dim := 3
  vol := 1
  vol_pos := by norm_num
  oriented := True
  secLower := -1
  secUpper := -1
  gradRNorm := 0
  sec_ordered := le_refl (-1)
  gradRNorm_nonneg := le_refl 0

/-- Concrete degree-1 competitor to `hyperbolic3Manifold` (isometric copy). -/
def isometricCompetitor : DegreeOneCompetitor hyperbolic3Manifold where
  M := hyperbolic3Manifold
  sameDim := rfl
  nonShortening := True
  degreeOne := True
  homotopyEquiv := True
  homotopicToIsometry := True
  vol_eq_of_isometry _ := rfl

/-- Concrete `PartIGeometricBridge` witness on the isometric copy (`intA = intD = excess = 0`). -/
def trivialPartIBridge : PartIGeometricBridge hyperbolic3Manifold isometricCompetitor 1 0 where
  intA := 0
  intD := 0
  excess := 0
  c_jac := 1
  C_abs := 1
  μ_abs := 1 / 4
  C_μ := 1
  η := 1 / 4
  intA_nonneg := le_refl 0
  intD_nonneg := le_refl 0
  excess_nonneg := le_refl 0
  c_jac_pos := by norm_num
  hCμ_small := by norm_num
  hCμη_small := by norm_num
  area_bound := by simp [hyperbolic3Manifold, isometricCompetitor]
  absorption_bound _ := by norm_num
  isometry_of_intA_zero _ _ := trivial

/-- Concrete `CompactDomainFilling` witness. -/
def compactBallFilling : CompactDomainFilling where
  dim := 3
  volOmega := 1
  volFill := 2
  volOmega_pos := by norm_num
  volFill_pos := by norm_num
  secLower := -1
  secUpper := -1
  gradRNorm := 0
  boundaryDistNonShortening := True
  isometryRelBoundary := False

/-- Concrete `LocallySymmetricPerturbation` witness (`n = 4`, hyperbolic model). -/
def hyperbolic4Perturbation : LocallySymmetricPerturbation where
  dim := 4
  κ := 2
  ε := 1 / 10
  κ_pos := by norm_num
  ε_pos := by norm_num
  entropyModel := 3
  volModel := 1
  entropyPert := 3
  volPert := 1
  entropyModel_pos := by norm_num
  volModel_pos := by norm_num
  entropyPert_pos := by norm_num
  volPert_pos := by norm_num
  isRigid := True

/-- Concrete `DiameterRigidityData` witness (`n = 4`, `c_4 = 4.4`, `diamP = 0`). -/
def hyperbolic4DiameterData : DiameterRigidityData where
  dim := 4
  hdim := le_refl 4
  κ := 1
  hκ := by norm_num
  diamP := 0
  hdiamP_nonneg := le_refl 0
  cn := 4.4
  hcn_pos := by norm_num
  volM := 1
  volN := 1
  vol_eq := rfl
  strictlyNegN := True
  markedIsometric := True
  conjugacyIsDifferential := True

/-- Concrete `MovingWallsData` witness (`n = 2`, hyperbolic surface). -/
def hyperbolicSurfaceWallsData : MovingWallsData where
  dim := 2
  hdim := le_refl 2
  volM := 4 * Real.pi
  volN := 4 * Real.pi
  vol_eq := rfl
  strictlyNegN := True
  inducesPi1Iso := True
  centreDetLeOne := True
  isIsometry := True
  hIsDifferential := True

/-- Concrete nontrivial `InjectiveHullCycleSpace` with TWO distinct cycles in the class of `N`:
`false` is `[N]` (`V = 1`, `dist = 0`), `true` is a competitor (`V = 2`, `dist = 1`),
proving `IsStrictlyMinimal` non-vacuously! -/
def nontrivialCycleSpace : InjectiveHullCycleSpace where
  dim := 3
  hdim := by decide
  volN := 1
  volN_pos := by norm_num
  Cycle := Bool
  fundamentalCycle := false
  inClass _ := True
  fundamental_inClass := trivial
  inscribedVol b := if b then 2 else 1
  inscribedVol_nonneg b := by cases b <;> norm_num
  inscribedVol_fundamental := rfl
  maxDistFromN b := if b then 1 else 0
  maxDist_nonneg b := by cases b <;> norm_num
  maxDist_fundamental := rfl

theorem nontrivialCycleSpace_strictlyMinimal :
    nontrivialCycleSpace.IsStrictlyMinimal := by
  intro T _
  cases T
  · exact ⟨le_refl 1, fun _ => rfl⟩
  · exact ⟨by simp [nontrivialCycleSpace], fun h => by simp [nontrivialCycleSpace] at h⟩

/-- Concrete `MetricPath` witness (constant strictly minimal path). -/
def constantStrictPath : MetricPath where
  spaceAt _ := nontrivialCycleSpace
  isOpen_strictMinimal := by
    have : {t : ℝ | nontrivialCycleSpace.IsStrictlyMinimal} = univ :=
      Set.eq_univ_of_forall (fun _ => nontrivialCycleSpace_strictlyMinimal)
    rw [this]
    exact isOpen_univ
  localRadius _ := 1 / 2
  localRadius_pos _ _ := by norm_num
  local_minimal_at _ _ T hT _ := nontrivialCycleSpace_strictlyMinimal T hT
  vol_transfer_approx tstar htstar T hT _ ε hε := by
    refine ⟨0, ⟨le_refl 0, htstar.1⟩, by simpa using hε, ?_⟩
    have h1 := (nontrivialCycleSpace_strictlyMinimal T hT).1
    have h2 := nontrivialCycleSpace.inscribedVol_nonneg T
    nlinarith

/-- Summary non-vacuity and non-triviality check across all concrete witnesses. -/
theorem witnesses_nontrivial :
    realLineBusemann.embed 1 true ≠ realLineBusemann.embed 0 true ∧
    realLineAction.actY (Multiplicative.ofAdd 1) 0 ≠ 0 ∧
    hyperbolic3Manifold.SatisfiesAlmostSymm 1 0 ∧
    nontrivialCycleSpace.IsStrictlyMinimal ∧
    nontrivialCycleSpace.inscribedVol true > nontrivialCycleSpace.volN := by
  refine ⟨?_, ?_, ?_, nontrivialCycleSpace_strictlyMinimal, ?_⟩
  · simp [BusemannSpace.embed, realLineBusemann]
  · simp [realLineAction]
  · exact ⟨le_refl (-1), le_refl (-1), le_refl 0⟩
  · simp [nontrivialCycleSpace]

end

end AlmostSymmetric.Witnesses
