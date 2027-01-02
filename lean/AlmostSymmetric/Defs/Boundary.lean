-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ideal boundary, Gromov products, Busemann cocycles, and extremal functions

Real-object definitions for Parts I, II, and IV of
*The Croke--Dairbekov--Sharafutdinov (2000) Conjecture Holds for Almost Locally Symmetric Manifolds*
(v3, edition 1620):

* `BoundarySpace`: compact topological ideal boundary `∂` with a continuous symmetric nonnegative
  Gromov product `(ξ | ζ)_o` on distinct pairs, existence of opposite endpoints `(ξ | ζ)_o = 0`,
  compactness of sublevel sets `{(ξ, ζ) | ξ ≠ ζ ∧ (ξ | ζ)_o ≤ M}`, and `δ`-hyperbolicity.
* `Admissible` (`Δ`): bounded functions `φ : ∂ → ℝ` with `φ ξ + φ ζ ≥ -2 (ξ | ζ)_o` for `ξ ≠ ζ`.
* `dualOp` (`φ*`), `dressStep` (`q(φ) = (φ + φ*)/2`), and `IsExtremal` (`ℰ_o`).
* `BusemannSpace`: a metric space `Y` with basepoint `o`, boundary `∂`, Busemann cocycle
  `b : ∂ → Y → Y → ℝ`, and Gromov products `(ξ | ζ)_y` linked by
  `2 (ξ | ζ)_y = b ξ y o + b ζ y o + 2 (ξ | ζ)_o`.
* `EquivariantAction`: isometric group action of `Γ` on `Y` and `∂` compatible with `b`.
-/

@[expose] public section

open Set Topology

namespace AlmostSymmetric

/-- A compact ideal boundary `∂` equipped with a basepoint Gromov product `(ξ | ζ)_o`
satisfying the exact properties used in Sections 3--4 and 14--18 of the paper. -/
structure BoundarySpace (B : Type*) [TopologicalSpace B] where
  /-- Nonempty compact Hausdorff boundary. -/
  nonempty_boundary : Nonempty B
  compact_univ : IsCompact (univ : Set B)
  t2 : T2Space B
  /-- Gromov product `(ξ | ζ)_o` (defined on all pairs; meaningful for `ξ ≠ ζ`). -/
  gromov : B → B → ℝ
  /-- Nonnegativity on distinct pairs. -/
  gromov_nonneg : ∀ {ξ ζ : B}, ξ ≠ ζ → 0 ≤ gromov ξ ζ
  /-- Symmetry on distinct pairs. -/
  gromov_symm : ∀ {ξ ζ : B}, ξ ≠ ζ → gromov ξ ζ = gromov ζ ξ
  /-- Every boundary point has an opposite endpoint through the basepoint `o` with product `0`. -/
  exists_opposite : ∀ ξ : B, ∃ ζ : B, ζ ≠ ξ ∧ gromov ξ ζ = 0
  /-- Continuity of the Gromov product on pairs of distinct boundary points. -/
  continuousOn_gromov : ContinuousOn (fun p : B × B => gromov p.1 p.2) {p | p.1 ≠ p.2}
  /-- Sublevel sets `{(ξ, ζ) | ξ ≠ ζ ∧ gromov ξ ζ ≤ M}` are closed (hence compact in `B × B`). -/
  isClosed_sublevel : ∀ M : ℝ, IsClosed {p : B × B | p.1 ≠ p.2 ∧ gromov p.1 p.2 ≤ M}
  /-- Hyperbolicity constant `δ ≥ 0` (used in `vol:heights` and `ent:heights`). -/
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  /-- Gromov `δ`-hyperbolicity inequality on pairwise distinct triples. -/
  hyperbolic : ∀ {ξ ζ ω : B}, ξ ≠ ζ → ζ ≠ ω → ξ ≠ ω →
    min (gromov ξ ζ) (gromov ζ ω) ≤ gromov ξ ω + delta

namespace BoundarySpace

variable {B : Type*} [TopologicalSpace B] (S : BoundarySpace B)

/-- Compactness of sublevel sets `{(ξ, ζ) | ξ ≠ ζ ∧ (ξ | ζ)_o ≤ M}` in `B × B`. -/
theorem isCompact_sublevel (M : ℝ) :
    IsCompact {p : B × B | p.1 ≠ p.2 ∧ S.gromov p.1 p.2 ≤ M} :=
  (S.compact_univ.prod S.compact_univ).of_isClosed_subset (S.isClosed_sublevel M) (by simp)

/-- A bounded function `φ : B → ℝ` belongs to `Δ` if `φ ξ + φ ζ ≥ -2 (ξ | ζ)_o` for `ξ ≠ ζ`. -/
def IsBoundedFn (φ : B → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : B, |φ ξ| ≤ C

/-- The set `Δ` of admissible bounded functions on `∂` (Section 4, equation (4.1) / (14.1)). -/
def Admissible (φ : B → ℝ) : Prop :=
  IsBoundedFn φ ∧ ∀ {ξ ζ : B}, ξ ≠ ζ → -2 * S.gromov ξ ζ ≤ φ ξ + φ ζ

/-- The Legendre--Isbell dual operator `φ*(ξ) = sup_{ζ ≠ ξ} (-2 (ξ | ζ)_o - φ(ζ))`. -/
noncomputable def dualOp (φ : B → ℝ) (ξ : B) : ℝ :=
  sSup {r : ℝ | ∃ ζ : B, ζ ≠ ξ ∧ r = -2 * S.gromov ξ ζ - φ ζ}

/-- One step of the Dress retraction `q(φ) = (φ + φ*) / 2`. -/
noncomputable def dressStep (φ : B → ℝ) (ξ : B) : ℝ :=
  (φ ξ + S.dualOp φ ξ) / 2

/-- Supremum distance `sup_ξ |φ ξ - ψ ξ|` between bounded functions on `∂`. -/
noncomputable def supDist (φ ψ : B → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ξ : B, r = |φ ξ - ψ ξ|}

/-- Extremal functions `ℰ_o`: admissible functions where every `ξ` has a partner `ζ ≠ ξ`
attaining equality `φ ξ + φ ζ = -2 (ξ | ζ)_o`. -/
def IsExtremal (φ : B → ℝ) : Prop :=
  S.Admissible φ ∧ ∀ ξ : B, ∃ ζ : B, ζ ≠ ξ ∧ φ ξ + φ ζ = -2 * S.gromov ξ ζ

/-- The injective hull `ℰ` as a subtype of extremal functions on `∂`. -/
def Hull : Type _ := {e : B → ℝ // S.IsExtremal e}

end BoundarySpace

/-- A Busemann space: a metric space `Y` with basepoint `o`, boundary `S : BoundarySpace B`,
Busemann cocycle `b ξ y y'`, and Gromov products `(ξ | ζ)_y` linked by the exact cocycle rules
of Section 3. -/
structure BusemannSpace (Y B : Type*) [PseudoMetricSpace Y] [TopologicalSpace B] where
  boundary : BoundarySpace B
  basepoint : Y
  /-- Busemann function `b_ξ(y, y')`. -/
  busemann : B → Y → Y → ℝ
  /-- Cocycle identity `b_ξ(y, y') + b_ξ(y', y'') = b_ξ(y, y'')`. -/
  busemann_cocycle : ∀ (ξ : B) (y y' y'' : Y),
    busemann ξ y y' + busemann ξ y' y'' = busemann ξ y y''
  /-- `b_ξ(y, y) = 0`. -/
  busemann_self : ∀ (ξ : B) (y : Y), busemann ξ y y = 0
  /-- `b_ξ(·, y')` is 1-Lipschitz: `|b_ξ(y, y')| ≤ dist y y'`. -/
  busemann_lipschitz : ∀ (ξ : B) (y y' : Y), |busemann ξ y y'| ≤ dist y y'
  /-- Sup of `b_ξ(y, y')` recovers `dist y y'`. -/
  dist_le_sup_busemann : ∀ (y y' : Y), ∀ ε > 0, ∃ ξ : B, dist y y' - ε ≤ busemann ξ y y'
  /-- Gromov product `(ξ | ζ)_y` at an arbitrary basepoint `y ∈ Y`. -/
  gromovAt : Y → B → B → ℝ
  /-- At the basepoint `o`, `gromovAt o` agrees with `boundary.gromov`. -/
  gromovAt_base : ∀ ξ ζ : B, gromovAt basepoint ξ ζ = boundary.gromov ξ ζ
  /-- Basepoint-change identity `2 (ξ | ζ)_y = b_ξ(y, o) + b_ζ(y, o) + 2 (ξ | ζ)_o`. -/
  gromovAt_change : ∀ (y : Y) {ξ ζ : B}, ξ ≠ ζ →
    2 * gromovAt y ξ ζ = busemann ξ y basepoint + busemann ζ y basepoint + 2 * boundary.gromov ξ ζ
  /-- Nonnegativity of `(ξ | ζ)_y` on distinct pairs. -/
  gromovAt_nonneg : ∀ (y : Y) {ξ ζ : B}, ξ ≠ ζ → 0 ≤ gromovAt y ξ ζ
  /-- Every distinct pair `ξ ≠ ζ` has a geodesic along which `b_ξ` changes at unit speed
  with `(ξ | ζ)_z = 0`. -/
  exists_geodesic_point : ∀ {ξ ζ : B}, ξ ≠ ζ → ∀ t : ℝ,
    ∃ z : Y, gromovAt z ξ ζ = 0 ∧ busemann ξ z basepoint = t
  /-- Every `y ∈ Y` and `ξ ∈ ∂` have an opposite endpoint `ζ ≠ ξ` with `(ξ | ζ)_y = 0`. -/
  exists_opposite_at : ∀ (y : Y) (ξ : B), ∃ ζ : B, ζ ≠ ξ ∧ gromovAt y ξ ζ = 0
  /-- Uniform `δ`-hyperbolicity at every basepoint `y ∈ Y`. -/
  hyperbolic_at : ∀ (y : Y) {ξ ζ ω : B}, ξ ≠ ζ → ζ ≠ ω → ξ ≠ ω →
    min (gromovAt y ξ ζ) (gromovAt y ζ ω) ≤ gromovAt y ξ ω + boundary.delta

namespace BusemannSpace

variable {Y B : Type*} [PseudoMetricSpace Y] [TopologicalSpace B] (YS : BusemannSpace Y B)

/-- The canonical embedding `b(y) = b_·(y, o) : ∂ → ℝ`. -/
def embed (y : Y) (ξ : B) : ℝ := YS.busemann ξ y YS.basepoint

/-- Extremal functions `ℰ_y` relative to a basepoint `y ∈ Y` (Section 4). -/
def IsExtremalAt (y : Y) (u : B → ℝ) : Prop :=
  BoundarySpace.IsBoundedFn u ∧
  (∀ {ξ ζ : B}, ξ ≠ ζ → -2 * YS.gromovAt y ξ ζ ≤ u ξ + u ζ) ∧
  (∀ ξ : B, ∃ ζ : B, ζ ≠ ξ ∧ u ξ + u ζ = -2 * YS.gromovAt y ξ ζ)

/-- Antisymmetry `b_ξ(y, y') = - b_ξ(y', y)` from the cocycle law. -/
theorem busemann_swap (ξ : B) (y y' : Y) :
    YS.busemann ξ y y' = -YS.busemann ξ y' y := by
  have h := YS.busemann_cocycle ξ y y' y
  rw [YS.busemann_self] at h
  linarith

/-- `b_ξ(y, o) - b_ξ(y', o) = b_ξ(y, y')`. -/
theorem busemann_sub (ξ : B) (y y' : Y) :
    YS.busemann ξ y YS.basepoint - YS.busemann ξ y' YS.basepoint = YS.busemann ξ y y' := by
  have h := YS.busemann_cocycle ξ y y' YS.basepoint
  linarith

end BusemannSpace

/-- An isometric group action of `Γ` on a `BusemannSpace` compatible with the Busemann cocycle. -/
structure EquivariantBusemannAction (Γ Y B : Type*) [Group Γ]
    [PseudoMetricSpace Y] [TopologicalSpace B] (YS : BusemannSpace Y B) where
  actY : Γ → Y → Y
  actB : Γ → B → B
  actY_one : ∀ y, actY 1 y = y
  actY_mul : ∀ g h y, actY (g * h) y = actY g (actY h y)
  actB_one : ∀ ξ, actB 1 ξ = ξ
  actB_mul : ∀ g h ξ, actB (g * h) ξ = actB g (actB h ξ)
  actY_isom : ∀ g y y', dist (actY g y) (actY g y') = dist y y'
  actB_inj : ∀ g, Function.Injective (actB g)
  actB_surj : ∀ g, Function.Surjective (actB g)
  /-- Busemann equivariance: `b_{γξ}(γy, γy') = b_ξ(y, y')`. -/
  busemann_equiv : ∀ g ξ y y',
    YS.busemann (actB g ξ) (actY g y) (actY g y') = YS.busemann ξ y y'
  /-- Gromov product equivariance: `(γξ | γζ)_{γy} = (ξ | ζ)_y`. -/
  gromovAt_equiv : ∀ g y ξ ζ,
    YS.gromovAt (actY g y) (actB g ξ) (actB g ζ) = YS.gromovAt y ξ ζ

namespace EquivariantBusemannAction

variable {Γ Y B : Type*} [Group Γ] [PseudoMetricSpace Y] [TopologicalSpace B]
  {YS : BusemannSpace Y B} (A : EquivariantBusemannAction Γ Y B YS)

/-- Action of `γ ∈ Γ` on functions `φ : ∂ → ℝ`:
`(γ • φ)(ξ) = φ(γ⁻¹ ξ) + b_{γ⁻¹ ξ}(o, γ⁻¹ o)`, equivalently `(γ • φ)(γ ξ) = φ(ξ) + b_ξ(o, γ⁻¹ o)`. -/
def actFn (g : Γ) (φ : B → ℝ) (ξ : B) : ℝ :=
  φ (A.actB g⁻¹ ξ) + YS.busemann (A.actB g⁻¹ ξ) YS.basepoint (A.actY g⁻¹ YS.basepoint)

theorem actB_inv_actB (g : Γ) (ξ : B) : A.actB g⁻¹ (A.actB g ξ) = ξ := by
  rw [← A.actB_mul, inv_mul_cancel, A.actB_one]

theorem actB_actB_inv (g : Γ) (ξ : B) : A.actB g (A.actB g⁻¹ ξ) = ξ := by
  rw [← A.actB_mul, mul_inv_cancel, A.actB_one]

theorem actY_inv_actY (g : Γ) (y : Y) : A.actY g⁻¹ (A.actY g y) = y := by
  rw [← A.actY_mul, inv_mul_cancel, A.actY_one]

theorem actY_actY_inv (g : Γ) (y : Y) : A.actY g (A.actY g⁻¹ y) = y := by
  rw [← A.actY_mul, mul_inv_cancel, A.actY_one]

/-- Evaluation formula `(γ • φ)(γ ξ) = φ(ξ) + b_ξ(o, γ⁻¹ o)` from Section 4. -/
theorem actFn_apply_act (g : Γ) (φ : B → ℝ) (ξ : B) :
    A.actFn g φ (A.actB g ξ) = φ ξ + YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
  simp [actFn, actB_inv_actB]

/-- Gromov product transformation under `γ ∈ Γ`:
`2 (γξ | γζ)_o = 2 (ξ | ζ)_o - b_ξ(o, γ⁻¹ o) - b_ζ(o, γ⁻¹ o)`. -/
theorem gromov_actB (g : Γ) {ξ ζ : B} (h : ξ ≠ ζ) :
    2 * YS.boundary.gromov (A.actB g ξ) (A.actB g ζ) =
      2 * YS.boundary.gromov ξ ζ -
        YS.busemann ξ YS.basepoint (A.actY g⁻¹ YS.basepoint) -
        YS.busemann ζ YS.basepoint (A.actY g⁻¹ YS.basepoint) := by
  have hbase := YS.gromovAt_change (A.actY g⁻¹ YS.basepoint) h
  have hge : YS.gromovAt (A.actY g⁻¹ YS.basepoint) ξ ζ =
      YS.boundary.gromov (A.actB g ξ) (A.actB g ζ) := by
    have heq := A.gromovAt_equiv g (A.actY g⁻¹ YS.basepoint) ξ ζ
    rw [A.actY_actY_inv, YS.gromovAt_base] at heq
    exact heq.symm
  have h1 := YS.busemann_swap ξ (A.actY g⁻¹ YS.basepoint) YS.basepoint
  have h2 := YS.busemann_swap ζ (A.actY g⁻¹ YS.basepoint) YS.basepoint
  linarith

end EquivariantBusemannAction

end AlmostSymmetric
