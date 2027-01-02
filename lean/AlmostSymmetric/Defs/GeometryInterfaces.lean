-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AlmostSymmetric.Defs.Boundary
public import AlmostSymmetric.Proofs.DiameterJ
public import AlmostSymmetric.Proofs.VolumeCore

/-!
# Geometric Interfaces (Version 3)

Defines the typed structures representing the differential-geometric and geometric-measure-theory
objects of the paper that are not yet formalized in Mathlib v4.37.1, keeping every cited
external theorem and every differential-geometric/GMT bridge openly declared as an explicit typed
hypothesis (zero custom `axiom` declarations anywhere in the project).

Every structure here has a concrete compiled non-vacuous witness in
`AlmostSymmetric/Defs/Witnesses.lean`.

## Contents
1. **Part I (`AlmostSymmetricPackage`):**
   Closed oriented Riemannian `n`-manifolds (`n ≥ 3`), compact domains `Ω ⊂ Y`, degree-1
   length-nonshortening maps, and the geometric-analysis bridge hypotheses linking the
   almost-locally-symmetric geometry (Lemmas `vol:model`--`vol:poincare`) to the proved
   algebraic/extremal/defect-absorption cores in `Extremal.lean`, `VolumeCore.lean`, and
   `AuxiliaryCores.lean`.
2. **Part II (`EntropyRigidityPackage`):**
   `C⁰`-close and almost-minimal-entropy negatively curved manifolds (`n ≥ 4`), volume entropy `h`,
   conformal densities, and cited external inputs ([D, Thm 1.2], [WPS, Thm 1.1], [BCG1, BCG2, RuanC],
   [Gr], [Pe], [Co], [BBCG], [Ta]).
3. **Part III (`DiameterRigidityPackage`):**
   Nonpositively curved closed manifolds (`n ≥ 4`), smooth strict contact conjugacy `h`, projected
   direction spheres `P_x`, minimax heights, and height centre `o : M → N`.
4. **Appendix A (`MovingWallsPackage`):**
   Nonpositively curved / Anosov `M`, non-flat surface or constant negative curvature `N`,
   moving-wall centre `o : M → N`, and cited inputs ([Ha92], [FO], [D, Thm 1.2]).
5. **Part IV (`StrictMinimalityPackage`):**
   Integral `n`-cycles in the injective hull quotient `Z_N = ℰ / Γ`, inscribed Riemannian volume `V`,
   strict minimality (`Definition def:cb-strict`), compact domain fillings, and cited inputs
   ([AK1, AK2], [Ki], [Iv], [We], [D, Thm 1.3], [GT], [Pa], [Bo]).
-/

@[expose] public section

open Set AlmostSymmetric.DiameterJ

namespace AlmostSymmetric.Geometry

/-! ### Part I: Almost Locally Symmetric Volume Rigidity -/

/-- A closed Riemannian manifold descriptor carrying dimension, volume, orientability,
curvature bounds, and `|∇R|` bound. -/
structure ClosedRiemannianData where
  dim : ℕ
  vol : ℝ
  vol_pos : 0 < vol
  oriented : Prop
  secLower : ℝ
  secUpper : ℝ
  gradRNorm : ℝ
  sec_ordered : secLower ≤ secUpper
  gradRNorm_nonneg : 0 ≤ gradRNorm

/-- Condition `(1.1)` (`eq:vol_1`): `-κ ≤ sec_N ≤ -1` and `|∇R_N| ≤ ε`. -/
def ClosedRiemannianData.SatisfiesAlmostSymm (N : ClosedRiemannianData) (κ ε : ℝ) : Prop :=
  -κ ≤ N.secLower ∧ N.secUpper ≤ -1 ∧ N.gradRNorm ≤ ε

/-- A competitor `(M, f)` to a target `N`: a closed Riemannian manifold `M` with a map `f : M → N`
of degree one (or homotopy equivalence) non-shortening closed curves, plus the conclusion predicate
`HomotopicToIsometry`. -/
structure DegreeOneCompetitor (N : ClosedRiemannianData) where
  M : ClosedRiemannianData
  sameDim : M.dim = N.dim
  nonShortening : Prop
  degreeOne : Prop
  homotopyEquiv : Prop
  homotopicToIsometry : Prop
  /-- Converse direction: if `f` is homotopic to an isometry then `vol M = vol N`. -/
  vol_eq_of_isometry : homotopicToIsometry → M.vol = N.vol

/-- Cited external volume-equality theorems for equal marked length spectra:
* Hamenstädt [Ha, Theorem A] (`κ < 4`),
* D'Ambrosio [D, Theorem 1.3] (general `κ ≥ 1`). -/
structure CitedVolumeEquality (N : ClosedRiemannianData) (C : DegreeOneCompetitor N) where
  markedLengthsEqual : Prop
  vol_eq_from_marked : markedLengthsEqual → C.M.vol = N.vol

/-- Geometric-analysis bridge for Part I (`vol:main`):
Given `N` satisfying `-κ ≤ sec_N ≤ -1`, `|∇R_N| ≤ ε` and a competitor `C` with `vol M ≤ vol N`,
the natural map `F : X → Y` (Lemmas `vol:model`, `vol:round`, `vol:pairs`, `vol:angles`,
`vol:heights`, `vol:map`, `vol:jacobian`, `vol:size`, `vol:even`, `vol:poincare`, `vol:isometry`)
produces the non-negative integrated quantities `intA = ∫_M a² dx`, `intD = ∫_M D dx`,
`excess = ∫_N (# - 1) dy` satisfying the area-formula bound `\eqref{eq:vol_10}` and the integrated
Poincaré/even-part absorption bound `\eqref{eq:vol_13}`, and `intA = 0` forces `f` to be homotopic
to an isometry (via `vol:isometry`). -/
structure PartIGeometricBridge (N : ClosedRiemannianData) (C : DegreeOneCompetitor N)
    (κ ε : ℝ) where
  intA : ℝ
  intD : ℝ
  excess : ℝ
  c_jac : ℝ
  C_abs : ℝ
  μ_abs : ℝ
  C_μ : ℝ
  η : ℝ
  intA_nonneg : 0 ≤ intA
  intD_nonneg : 0 ≤ intD
  excess_nonneg : 0 ≤ excess
  c_jac_pos : 0 < c_jac
  hCμ_small : C_abs * μ_abs ≤ 1 / 4
  hCμη_small : C_μ * η ≤ 1 / 4
  /-- Area-formula bound (Section 5, before `\eqref{eq:vol_10}`). -/
  area_bound : N.vol + excess ≤ C.M.vol - (c_jac * intD - η * intA)
  /-- Integrated absorption bound `\eqref{eq:vol_13}` (Section 7). -/
  absorption_bound : C.M.vol ≤ N.vol →
    intA ≤ C_abs * μ_abs * intA + C_μ * η * intA
  /-- Equality-to-isometry descent via Lemma `vol:isometry` once `intA = 0`. -/
  isometry_of_intA_zero : intA = 0 → C.M.vol ≤ N.vol → C.homotopicToIsometry

/-- Compact domain filling descriptor for Theorem `vol:filling`. -/
structure CompactDomainFilling where
  dim : ℕ
  volOmega : ℝ
  volFill : ℝ
  volOmega_pos : 0 < volOmega
  volFill_pos : 0 < volFill
  secLower : ℝ
  secUpper : ℝ
  gradRNorm : ℝ
  boundaryDistNonShortening : Prop
  isometryRelBoundary : Prop

/-! ### Part II: `C⁰`-Close and Almost Minimal Entropy Rigidity -/

/-- A negatively curved metric `g` close to a locally symmetric model `(N₀, g₀)`. -/
structure LocallySymmetricPerturbation where
  dim : ℕ
  κ : ℝ
  ε : ℝ
  κ_pos : 0 < κ
  ε_pos : 0 < ε
  entropyModel : ℝ
  volModel : ℝ
  entropyPert : ℝ
  volPert : ℝ
  entropyModel_pos : 0 < entropyModel
  volModel_pos : 0 < volModel
  entropyPert_pos : 0 < entropyPert
  volPert_pos : 0 < volPert
  isRigid : Prop

/-! ### Part III: Scale-Free Direction-Sphere Diameter Rigidity (`diam:size`) -/

/-- Data for a smooth strict contact conjugacy `h : SM → SN` between closed nonpositively curved
manifolds of dimension `n ≥ 4` with universal covers `X, Y`, direction-sphere diameter `Δ`,
and lower curvature bound `-κ`. -/
structure DiameterRigidityData where
  dim : ℕ
  hdim : 4 ≤ dim
  κ : ℝ
  hκ : 0 < κ
  diamP : ℝ
  hdiamP_nonneg : 0 ≤ diamP
  /-- Dimension-dependent constant `c_n` (`c_4 = 4.4`, `c_n = t_n √((4n+2)/(3n))` for `n ≥ 5`). -/
  cn : ℝ
  hcn_pos : 0 < cn
  volM : ℝ
  volN : ℝ
  /-- Contact volume preservation (`vol M = vol N`). -/
  vol_eq : volM = volN
  strictlyNegN : Prop
  markedIsometric : Prop
  conjugacyIsDifferential : Prop

/-! ### Appendix A: Moving Walls (`wall:main`, `wall:cor`) -/

/-- Data for Appendix A moving-walls rigidity (`wall:main`). -/
structure MovingWallsData where
  dim : ℕ
  hdim : 2 ≤ dim
  volM : ℝ
  volN : ℝ
  vol_eq : volM = volN
  strictlyNegN : Prop
  inducesPi1Iso : Prop
  centreDetLeOne : Prop
  isIsometry : Prop
  hIsDifferential : Prop

/-! ### Part IV: Strict Minimality in the Injective Hull -/

/-- Abstract integral `n`-cycle space in the injective hull quotient `Z_N = ℰ / Γ` (Section 14). -/
structure InjectiveHullCycleSpace where
  dim : ℕ
  hdim : 2 ≤ dim
  volN : ℝ
  volN_pos : 0 < volN
  Cycle : Type
  fundamentalCycle : Cycle
  inClass : Cycle → Prop
  fundamental_inClass : inClass fundamentalCycle
  /-- Inscribed Riemannian volume `V(T)` (Gromov [Gr83], Ivanov [Iv]). -/
  inscribedVol : Cycle → ℝ
  inscribedVol_nonneg : ∀ T, 0 ≤ inscribedVol T
  inscribedVol_fundamental : inscribedVol fundamentalCycle = volN
  /-- Maximum distance of `spt T` from `N` inside `Z_N`. -/
  maxDistFromN : Cycle → ℝ
  maxDist_nonneg : ∀ T, 0 ≤ maxDistFromN T
  maxDist_fundamental : maxDistFromN fundamentalCycle = 0

/-- **Definition `def:cb-strict` (Section 1):**
`N` is strictly minimal if `[N]` is the unique integral `n`-cycle of least inscribed Riemannian
volume `V` in its class in `Z_N`. -/
def InjectiveHullCycleSpace.IsStrictlyMinimal (Z : InjectiveHullCycleSpace) : Prop :=
  ∀ T : Z.Cycle, Z.inClass T →
    Z.volN ≤ Z.inscribedVol T ∧ (Z.inscribedVol T = Z.volN → T = Z.fundamentalCycle)

/-- Local strict minimality within distance `ρ` of `N` (conclusion of Theorem `cb:local`). -/
def InjectiveHullCycleSpace.IsLocallyStrictlyMinimal (Z : InjectiveHullCycleSpace) (ρ : ℝ) : Prop :=
  ∀ T : Z.Cycle, Z.inClass T → Z.maxDistFromN T < ρ →
    Z.volN ≤ Z.inscribedVol T ∧ (Z.inscribedVol T = Z.volN → T = Z.fundamentalCycle)

/-- A `C²`-continuous path `g_t` (`t ∈ [0, 1]`) of negatively curved metrics on a closed manifold `N`,
carrying the associated cycle spaces `Z_t` and their strict minimality predicate. -/
structure MetricPath where
  spaceAt : ℝ → InjectiveHullCycleSpace
  /-- Openness along the path (from Theorem `cb:open`). -/
  isOpen_strictMinimal : IsOpen {t : ℝ | (spaceAt t).IsStrictlyMinimal}
  /-- Uniform local minimality radius along the path (from Theorem `cb:local`). -/
  localRadius : ℝ → ℝ
  localRadius_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < localRadius t
  local_minimal_at : ∀ t ∈ Icc (0 : ℝ) 1, (spaceAt t).IsLocallyStrictlyMinimal (localRadius t)
  /-- Continuity of `vol(g_t)` and `(1 + δ)`-Lipschitz comparison map `ℰ_{t*} → ℰ_t` for `t < t*`
  close to `t*` (Lemma `cb:hull` (b)). -/
  vol_transfer_approx : ∀ tstar ∈ Ioc (0 : ℝ) 1, ∀ T : (spaceAt tstar).Cycle,
    (spaceAt tstar).inClass T →
    (∀ t ∈ Ico (0 : ℝ) tstar, (spaceAt t).IsStrictlyMinimal) →
    ∀ ε > 0, ∃ t ∈ Ico (0 : ℝ) tstar,
      |(spaceAt t).volN - (spaceAt tstar).volN| < ε ∧
      (spaceAt t).volN ≤ (1 + ε) * (spaceAt tstar).inscribedVol T

end AlmostSymmetric.Geometry
