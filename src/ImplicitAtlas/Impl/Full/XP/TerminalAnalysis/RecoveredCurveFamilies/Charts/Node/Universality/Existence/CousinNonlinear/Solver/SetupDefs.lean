import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.CousinDatum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate

/-!
# The abstract nodal Cousin problem: datum, linear data and solvability

A nodal fibre is described in centred base coordinates (an element of `E`, the local model of the
base) by the following data.  There are product charts `i : Fin m` and nodes `j : Fin δ`.

* `Ω i j` is the central overlap of the discs `i` and `j`, `g i j` and `g' i j` are the transition
  functions of the two families, exactly as for the smooth problem (`CousinDatum`).
* `Nm i j` is the part of the central disc `i` that lies in the node chart `j`; it is an open
  subset of the unit disc, contained in the compact core `Nc i j`.
* `x i j`, `y i j` are the two node coordinates of the first family read on the central disc `i`,
  and `x' i j`, `y' i j` those of the second family; `τ j`, `τ' j` are the smoothing parameters.
* On `Nm i j` the node coordinates are holomorphic in `(z, s)` at the central fibre, satisfy the
  product relation `x * y = τ` (and the primed analogue), are injective on their non-vanishing
  locus, and are not both locally identically zero on the central fibre.

The nonlinear Cousin problem asks for a holomorphic map `f : E → E` (with `f 0 = 0`) and fibre
coordinate changes `u i` on the radius `7/8` disc satisfying the overlaps of the product charts,
the node coordinates and the smoothing parameters.  Its linearisation `KS v + δw`, `KSx v + δx`,
`KSy v + δy`, `dτ v` is the subject of `Dat`, `Sol`, `DatOk`, `Solves`, `Hom`, `Adm`, `ZeroSol` and
`LinearSolvable`.

Kodaira–Spencer, Acta Math. 100 (1958), completeness theorem (Manetti, arXiv:math/0507286,
Thm. I.50); Deligne–Mumford, Publ. Math. IHÉS 36 (1969), §1 (the local node equation `xy = t`).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Metric Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver

/-- Abstract nodal Cousin datum in centred base coordinates.

`g i j z s` is the coordinate in chart `j` of the point with coordinate `z` in chart `i` over the
base point `s` (first family), `g'` the same for the second family.  `x i j z s`, `y i j z s`
(resp. `x'`, `y'`) are the node coordinates of the first (resp. second) family over the base
point `s`, read on the central disc `i`, and `τ j s`, `τ' j s` the smoothing parameters. -/
structure NodalDatum (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (m δ : ℕ) where
  /-- Central overlap of the discs `i` and `j`. -/
  Ω : Fin m → Fin m → Set ℂ
  /-- Transition function of the first family. -/
  g : Fin m → Fin m → ℂ → E → ℂ
  /-- Transition function of the second family. -/
  g' : Fin m → Fin m → ℂ → E → ℂ
  /-- The product charts containing a marked point. -/
  marked : Fin m → Prop
  /-- Threshold of the working node discs. -/
  δr : ℝ
  /-- The part of the central disc `i` lying in the node chart `j`. -/
  Nm : Fin m → Fin δ → Set ℂ
  /-- Compact core of the nodal domain `Nm i j`. -/
  Nc : Fin m → Fin δ → Set ℂ
  /-- First node coordinate of the first family on the disc `i`. -/
  x : Fin m → Fin δ → ℂ → E → ℂ
  /-- Second node coordinate of the first family on the disc `i`. -/
  y : Fin m → Fin δ → ℂ → E → ℂ
  /-- First node coordinate of the second family on the disc `i`. -/
  x' : Fin m → Fin δ → ℂ → E → ℂ
  /-- Second node coordinate of the second family on the disc `i`. -/
  y' : Fin m → Fin δ → ℂ → E → ℂ
  /-- Smoothing parameters of the first family. -/
  τ : Fin δ → E → ℂ
  /-- Smoothing parameters of the second family. -/
  τ' : Fin δ → E → ℂ
  isOpen : ∀ i j, IsOpen (Ω i j)
  subset : ∀ i j, Ω i j ⊆ Metric.ball (0 : ℂ) 1
  diag : ∀ i, Ω i i = Metric.ball (0 : ℂ) 1
  analytic : ∀ i j, ∀ z ∈ Ω i j,
    AnalyticAt ℂ (fun p : ℂ × E => g i j p.1 p.2) (z, 0)
  analytic' : ∀ i j, ∀ z ∈ Ω i j,
    AnalyticAt ℂ (fun p : ℂ × E => g' i j p.1 p.2) (z, 0)
  self : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ᶠ p in 𝓝 (z, (0 : E)),
    g i i p.1 p.2 = p.1 ∧ g' i i p.1 p.2 = p.1
  central : ∀ i j, ∀ z ∈ Ω i j,
    g' i j z 0 = g i j z 0 ∧ g i j z 0 ∈ Ω j i ∧ g j i (g i j z 0) 0 = z
  cocycle : ∀ i j k, ∀ z ∈ Ω i j, g i j z 0 ∈ Ω j k → z ∈ Ω i k ∧
    ∀ᶠ p in 𝓝 (z, (0 : E)), g i k p.1 p.2 = g j k (g i j p.1 p.2) p.2 ∧
      g' i k p.1 p.2 = g' j k (g' i j p.1 p.2) p.2
  /-- Every point of the central disc of radius `15/16` is either in a half disc of another
  product chart or in an inner nodal disc. -/
  cover : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (15 / 16),
    (∃ j, z ∈ Ω i j ∧ g i j z 0 ∈ Metric.ball (0 : ℂ) (1 / 2)) ∨
      ∃ j, z ∈ Nm i j ∧ ‖x i j z 0‖ < δr / 2 ∧ ‖y i j z 0‖ < δr / 2
  compact : ∀ i j, ∀ r < (1 : ℝ),
    IsCompact {z | z ∈ Metric.closedBall (0 : ℂ) r ∧ z ∈ Ω i j ∧
      g i j z 0 ∈ Metric.closedBall (0 : ℂ) r}
  marked_notMem : ∀ i j, marked i → j ≠ i → (0 : ℂ) ∉ Ω i j
  /-- The working threshold is positive. -/
  hδr : 0 < δr
  /-- The nodal domains are open. -/
  isOpen_Nm : ∀ i j, IsOpen (Nm i j)
  /-- The nodal domains lie in the unit disc. -/
  Nm_subset : ∀ i j, Nm i j ⊆ Metric.ball (0 : ℂ) 1
  /-- The nodal domains lie in their compact core inside the radius `15/16` disc. -/
  Nm_sub_Nc : ∀ i j, ∀ z ∈ Nm i j, ‖z‖ < 15 / 16 → z ∈ Nc i j
  /-- The compact cores are compact. -/
  compact_Nc : ∀ i j, IsCompact (Nc i j)
  analytic_x : ∀ i j, ∀ z ∈ Nc i j,
    AnalyticAt ℂ (fun p : ℂ × E => x i j p.1 p.2) (z, 0)
  analytic_y : ∀ i j, ∀ z ∈ Nc i j,
    AnalyticAt ℂ (fun p : ℂ × E => y i j p.1 p.2) (z, 0)
  analytic_x' : ∀ i j, ∀ z ∈ Nc i j,
    AnalyticAt ℂ (fun p : ℂ × E => x' i j p.1 p.2) (z, 0)
  analytic_y' : ∀ i j, ∀ z ∈ Nc i j,
    AnalyticAt ℂ (fun p : ℂ × E => y' i j p.1 p.2) (z, 0)
  analytic_τ : ∀ j, AnalyticAt ℂ (τ j) 0
  analytic_τ' : ∀ j, AnalyticAt ℂ (τ' j) 0
  /-- Central matching of the node coordinates. -/
  central_x : ∀ i j, ∀ z ∈ Nm i j, x' i j z 0 = x i j z 0
  central_y : ∀ i j, ∀ z ∈ Nm i j, y' i j z 0 = y i j z 0
  tau_zero : ∀ j, τ j 0 = 0
  tau'_zero : ∀ j, τ' j 0 = 0
  /-- Change of product chart for the node coordinates. -/
  cocycle_x : ∀ i j k, ∀ z ∈ Ω i j, z ∈ Nc i k →
    ∀ᶠ p in 𝓝 (z, (0 : E)),
      x i k p.1 p.2 = x j k (g i j p.1 p.2) p.2 ∧
      x' i k p.1 p.2 = x' j k (g' i j p.1 p.2) p.2
  /-- Change of product chart for the second node coordinate. -/
  cocycle_y : ∀ i j k, ∀ z ∈ Ω i j, z ∈ Nc i k →
    ∀ᶠ p in 𝓝 (z, (0 : E)),
      y i k p.1 p.2 = y j k (g i j p.1 p.2) p.2 ∧
      y' i k p.1 p.2 = y' j k (g' i j p.1 p.2) p.2
  /-- The product of the two node coordinates is the smoothing parameter. -/
  prod : ∀ i j, ∀ z ∈ Nm i j, ∀ᶠ s in 𝓝 (0 : E),
    x i j z s * y i j z s = τ j s ∧ x' i j z s * y' i j z s = τ' j s
  /-- The first node coordinate is injective on its non-vanishing locus. -/
  inj_x : ∀ i j, Set.InjOn (fun z => x i j z 0) {z | z ∈ Nm i j ∧ x i j z 0 ≠ 0}
  /-- The second node coordinate is injective on its non-vanishing locus. -/
  inj_y : ∀ i j, Set.InjOn (fun z => y i j z 0) {z | z ∈ Nm i j ∧ y i j z 0 ≠ 0}
  /-- On the central fibre the two node coordinates are not both locally identically zero. -/
  not_both : ∀ i j, ∀ z ∈ Nm i j,
    ¬ ((∀ᶠ w in 𝓝 z, x i j w 0 = 0) ∧ (∀ᶠ w in 𝓝 z, y i j w 0 = 0))

namespace NodalDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)

/-! ## Derived objects -/

/-- The central overlap of the discs of radius `r`. -/
def overlap (r : ℝ) (i j : Fin m) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ Metric.ball (0 : ℂ) r}

/-- The central transition function `Gc i j z = g i j z 0`. -/
def Gc (i j : Fin m) (z : ℂ) : ℂ := D.g i j z 0

/-- The Kodaira–Spencer cochain of a base tangent vector. -/
def KS (i j : Fin m) (v : E) (z : ℂ) : ℂ :=
  fderiv ℂ (fun s => D.g i j z s) 0 v / deriv (fun x => D.g i j x 0) z

/-- The Čech coboundary of vertical vector fields. -/
def δw (w : Fin m → ℂ → ℂ) (i j : Fin m) (z : ℂ) : ℂ :=
  w j (D.Gc i j z) / deriv (D.Gc i j) z - w i z

/-- Holomorphic vertical vector fields on the disc of radius `r`, vanishing at the marked
origins. -/
def VF (r : ℝ) (w : Fin m → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
    (∀ i, D.marked i → w i 0 = 0)

/-- The smoothing functional of the node `j`. -/
def dτ (v : E) (j : Fin δ) : ℂ := fderiv ℂ (D.τ j) 0 v

/-- The first node coordinate read on the central disc `i`. -/
def xb (i : Fin m) (j : Fin δ) (z : ℂ) : ℂ := D.x i j z 0

/-- The second node coordinate read on the central disc `i`. -/
def yb (i : Fin m) (j : Fin δ) (z : ℂ) : ℂ := D.y i j z 0

/-- The part of the central disc `i` on the `x`-branch of the node `j`. -/
def Ax (r : ℝ) (i : Fin m) (j : Fin δ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.x i j z 0 ≠ 0 ∧
    ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr}

/-- The part of the central disc `i` on the `y`-branch of the node `j`. -/
def Ay (r : ℝ) (i : Fin m) (j : Fin δ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.y i j z 0 ≠ 0 ∧
    ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr}

/-- The Kodaira–Spencer term of the `x`-branch. -/
def KSx (i : Fin m) (j : Fin δ) (v : E) (z : ℂ) : ℂ :=
  fderiv ℂ (fun s => D.x i j z s) 0 v / deriv (D.xb i j) z

/-- The Kodaira–Spencer term of the `y`-branch. -/
def KSy (i : Fin m) (j : Fin δ) (v : E) (z : ℂ) : ℂ :=
  fderiv ℂ (fun s => D.y i j z s) 0 v / deriv (D.yb i j) z

/-- The coboundary between a product chart and the `x`-branch. -/
def δx (w : Fin m → ℂ → ℂ) (u : Fin δ → ℂ → ℂ) (i : Fin m) (j : Fin δ) (z : ℂ) : ℂ :=
  u j (D.xb i j z) / deriv (D.xb i j) z - w i z

/-- The coboundary between a product chart and the `y`-branch. -/
def δy (w : Fin m → ℂ → ℂ) (u : Fin δ → ℂ → ℂ) (i : Fin m) (j : Fin δ) (z : ℂ) : ℂ :=
  u j (D.yb i j z) / deriv (D.yb i j) z - w i z

/-- Holomorphic branch fields on the working node disc, vanishing at the node. -/
def VFB (u : Fin δ → ℂ → ℂ) : Prop :=
  ∀ j, DifferentiableOn ℂ (u j) (Metric.ball (0 : ℂ) D.δr) ∧ u j 0 = 0

/-- The closed Kodaira–Spencer shell of radius `r`. -/
def KΩ (r : ℝ) (i j : Fin m) : Set ℂ :=
  {z | z ∈ Metric.closedBall (0 : ℂ) r ∧ z ∈ D.Ω i j ∧
    D.g i j z 0 ∈ Metric.closedBall (0 : ℂ) r}

/-- The Kodaira–Spencer shell is compact for `r < 1`. -/
theorem isCompact_KΩ (r : ℝ) (hr : r < 1) (i j : Fin m) : IsCompact (D.KΩ r i j) :=
  D.compact i j r hr

/-! ## Elementary unfolding facts -/

theorem mem_overlap (r : ℝ) (i j : Fin m) (z : ℂ) :
    z ∈ D.overlap r i j ↔
      z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ Metric.ball (0 : ℂ) r :=
  Iff.rfl

theorem mem_Ax (r : ℝ) (i : Fin m) (j : Fin δ) (z : ℂ) :
    z ∈ D.Ax r i j ↔
      z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.x i j z 0 ≠ 0 ∧
        ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr :=
  Iff.rfl

theorem mem_Ay (r : ℝ) (i : Fin m) (j : Fin δ) (z : ℂ) :
    z ∈ D.Ay r i j ↔
      z ∈ Metric.ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.y i j z 0 ≠ 0 ∧
        ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr :=
  Iff.rfl

theorem mem_KΩ (r : ℝ) (i j : Fin m) (z : ℂ) :
    z ∈ D.KΩ r i j ↔
      z ∈ Metric.closedBall (0 : ℂ) r ∧ z ∈ D.Ω i j ∧
        D.g i j z 0 ∈ Metric.closedBall (0 : ℂ) r :=
  Iff.rfl

theorem overlap_subset_ball (r : ℝ) (i j : Fin m) : D.overlap r i j ⊆ Metric.ball (0 : ℂ) r :=
  fun _ hz => hz.1

theorem Ax_subset_Nm (r : ℝ) (i : Fin m) (j : Fin δ) : D.Ax r i j ⊆ D.Nm i j :=
  fun _ hz => hz.2.1

theorem Ay_subset_Nm (r : ℝ) (i : Fin m) (j : Fin δ) : D.Ay r i j ⊆ D.Nm i j :=
  fun _ hz => hz.2.1

theorem xb_apply (i : Fin m) (j : Fin δ) (z : ℂ) : D.xb i j z = D.x i j z 0 :=
  rfl

theorem yb_apply (i : Fin m) (j : Fin δ) (z : ℂ) : D.yb i j z = D.y i j z 0 :=
  rfl

theorem Gc_apply (i j : Fin m) (z : ℂ) : D.Gc i j z = D.g i j z 0 :=
  rfl

theorem dτ_apply (v : E) (j : Fin δ) : D.dτ v j = fderiv ℂ (D.τ j) 0 v :=
  rfl

/-! ## Analyticity of the derived objects -/

theorem analytic_Gc (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) :
    AnalyticAt ℂ (D.Gc i j) z :=
  (D.analytic i j z hz).comp (f := fun x : ℂ => (x, (0 : E)))
    (analyticAt_id.prod analyticAt_const)

theorem analytic_x_nm (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nm i j)
    (h15 : ‖z‖ < 15 / 16) :
    AnalyticAt ℂ (fun p : ℂ × E => D.x i j p.1 p.2) (z, 0) :=
  D.analytic_x i j z (D.Nm_sub_Nc i j z hz h15)

theorem analytic_y_nm (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nm i j)
    (h15 : ‖z‖ < 15 / 16) :
    AnalyticAt ℂ (fun p : ℂ × E => D.y i j p.1 p.2) (z, 0) :=
  D.analytic_y i j z (D.Nm_sub_Nc i j z hz h15)

theorem analytic_x'_nm (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nm i j)
    (h15 : ‖z‖ < 15 / 16) :
    AnalyticAt ℂ (fun p : ℂ × E => D.x' i j p.1 p.2) (z, 0) :=
  D.analytic_x' i j z (D.Nm_sub_Nc i j z hz h15)

theorem analytic_y'_nm (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nm i j)
    (h15 : ‖z‖ < 15 / 16) :
    AnalyticAt ℂ (fun p : ℂ × E => D.y' i j p.1 p.2) (z, 0) :=
  D.analytic_y' i j z (D.Nm_sub_Nc i j z hz h15)

theorem analytic_xb (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nc i j) :
    AnalyticAt ℂ (D.xb i j) z :=
  (D.analytic_x i j z hz).comp (f := fun x : ℂ => (x, (0 : E)))
    (analyticAt_id.prod analyticAt_const)

theorem analytic_yb (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nc i j) :
    AnalyticAt ℂ (D.yb i j) z :=
  (D.analytic_y i j z hz).comp (f := fun x : ℂ => (x, (0 : E)))
    (analyticAt_id.prod analyticAt_const)

/-! ## The Kodaira–Spencer cochains as partial derivatives -/

theorem KS_eq (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) (v : E) :
    D.KS i j v z =
      fderiv ℂ (fun p : ℂ × E => D.g i j p.1 p.2) (z, 0) (0, v) / deriv (D.Gc i j) z := by
  have h1 : HasFDerivAt (fun s : E => (z, s)) (ContinuousLinearMap.inr ℂ ℂ E) 0 :=
    (hasFDerivAt_const z (0 : E)).prod (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  have h3 : HasFDerivAt (fun s : E => D.g i j z s)
      ((fderiv ℂ (fun p : ℂ × E => D.g i j p.1 p.2) (z, 0)).comp
        (ContinuousLinearMap.inr ℂ ℂ E)) 0 :=
    (D.analytic i j z hz).differentiableAt.hasFDerivAt.comp (f := fun s : E => (z, s)) 0 h1
  simp only [KS, h3.fderiv]
  rfl

theorem KSx_eq (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nc i j) (v : E) :
    D.KSx i j v z =
      fderiv ℂ (fun p : ℂ × E => D.x i j p.1 p.2) (z, 0) (0, v) / deriv (D.xb i j) z := by
  have h1 : HasFDerivAt (fun s : E => (z, s)) (ContinuousLinearMap.inr ℂ ℂ E) 0 :=
    (hasFDerivAt_const z (0 : E)).prod (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  have h3 : HasFDerivAt (fun s : E => D.x i j z s)
      ((fderiv ℂ (fun p : ℂ × E => D.x i j p.1 p.2) (z, 0)).comp
        (ContinuousLinearMap.inr ℂ ℂ E)) 0 :=
    (D.analytic_x i j z hz).differentiableAt.hasFDerivAt.comp (f := fun s : E => (z, s)) 0 h1
  simp only [KSx, h3.fderiv]
  rfl

theorem KSy_eq (i : Fin m) (j : Fin δ) {z : ℂ} (hz : z ∈ D.Nc i j) (v : E) :
    D.KSy i j v z =
      fderiv ℂ (fun p : ℂ × E => D.y i j p.1 p.2) (z, 0) (0, v) / deriv (D.yb i j) z := by
  have h1 : HasFDerivAt (fun s : E => (z, s)) (ContinuousLinearMap.inr ℂ ℂ E) 0 :=
    (hasFDerivAt_const z (0 : E)).prod (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  have h3 : HasFDerivAt (fun s : E => D.y i j z s)
      ((fderiv ℂ (fun p : ℂ × E => D.y i j p.1 p.2) (z, 0)).comp
        (ContinuousLinearMap.inr ℂ ℂ E)) 0 :=
    (D.analytic_y i j z hz).differentiableAt.hasFDerivAt.comp (f := fun s : E => (z, s)) 0 h1
  simp only [KSy, h3.fderiv]
  rfl

end NodalDatum

/-- The data of the linearised nodal Cousin problem. -/
structure Dat {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ}
    (D : NodalDatum E m δ) where
  /-- The Čech cochain on the product chart overlaps. -/
  θ : Fin m → Fin m → ℂ → ℂ
  /-- The cochain on the `x`-branches. -/
  θx : Fin m → Fin δ → ℂ → ℂ
  /-- The cochain on the `y`-branches. -/
  θy : Fin m → Fin δ → ℂ → ℂ
  /-- The prescribed smoothing directions. -/
  s : Fin δ → ℂ

/-- The unknowns of the linearised nodal Cousin problem. -/
structure Sol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ}
    (D : NodalDatum E m δ) where
  /-- The base tangent vector. -/
  v : E
  /-- The vertical vector fields on the product charts. -/
  w : Fin m → ℂ → ℂ
  /-- The fields on the `x`-branches. -/
  u : Fin δ → ℂ → ℂ
  /-- The fields on the `y`-branches. -/
  uy : Fin δ → ℂ → ℂ

namespace NodalDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)

/-- Holomorphic, compatible data of the linear problem at radius `r`. -/
def DatOk (r : ℝ) (z : Dat D) : Prop :=
  (∀ i j, DifferentiableOn ℂ (z.θ i j) (D.overlap r i j)) ∧
  (∀ i j k, ∀ z' ∈ D.overlap r i j, z' ∈ D.overlap r i k →
    z.θ i k z' = z.θ i j z' + z.θ j k (D.Gc i j z') / deriv (D.Gc i j) z') ∧
  (∀ i j, DifferentiableOn ℂ (z.θx i j) (D.Ax r i j) ∧
    DifferentiableOn ℂ (z.θy i j) (D.Ay r i j)) ∧
  (∀ i j k, ∀ z' ∈ D.overlap r i j, z' ∈ D.Ax r i k →
    z.θ i j z' = z.θx i k z' - z.θx j k (D.Gc i j z') / deriv (D.Gc i j) z') ∧
  (∀ i j k, ∀ z' ∈ D.overlap r i j, z' ∈ D.Ay r i k →
    z.θ i j z' = z.θy i k z' - z.θy j k (D.Gc i j z') / deriv (D.Gc i j) z')

/-- `x` solves the linear problem with data `z` at radius `r`. -/
def Solves (r : ℝ) (x : Sol D) (z : Dat D) : Prop :=
  (∀ i j, ∀ z' ∈ D.overlap r i j, z.θ i j z' = D.KS i j x.v z' + D.δw x.w i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ax r i j, z.θx i j z' = D.KSx i j x.v z' + D.δx x.w x.u i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ay r i j, z.θy i j z' = D.KSy i j x.v z' + D.δy x.w x.uy i j z') ∧
  (∀ j, D.dτ x.v j = z.s j)

/-- `x` solves the homogeneous linear problem at radius `r`. -/
def Hom (r : ℝ) (x : Sol D) : Prop :=
  (∀ i j, ∀ z' ∈ D.overlap r i j, D.KS i j x.v z' + D.δw x.w i j z' = 0) ∧
  (∀ i j, ∀ z' ∈ D.Ax r i j, D.KSx i j x.v z' + D.δx x.w x.u i j z' = 0) ∧
  (∀ i j, ∀ z' ∈ D.Ay r i j, D.KSy i j x.v z' + D.δy x.w x.uy i j z' = 0) ∧
  (∀ j, D.dτ x.v j = 0)

/-- The unknowns of the linear problem are holomorphic and vanish where required. -/
def Adm (r : ℝ) (x : Sol D) : Prop := D.VF r x.w ∧ D.VFB x.u ∧ D.VFB x.uy

/-- The unknowns of the linear problem vanish. -/
def ZeroSol (r : ℝ) (x : Sol D) : Prop :=
  x.v = 0 ∧ (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) r, x.w i z' = 0) ∧
    (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, x.u j ζ = 0 ∧ x.uy j ζ = 0)

/-- The linearised nodal Cousin problem is solvable with uniform bounds on every radius
`r ∈ [3/4, 1)`. -/
def LinearSolvable (D : NodalDatum E m δ) : Prop :=
  ∀ r : ℝ, 3 / 4 ≤ r → r < 1 → ∃ C : ℝ, 0 < C ∧
    (∀ (M : ℝ) (z : Dat D), D.DatOk r z →
      (∀ i j, ∀ z' ∈ D.overlap r i j, ‖z.θ i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ax r i j, ‖z.θx i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ay r i j, ‖z.θy i j z'‖ ≤ M) →
      (∀ j, ‖z.s j‖ ≤ M) →
      ∃ x : Sol D, D.Adm r x ∧ ‖x.v‖ ≤ C * M ∧
        (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) r, ‖x.w i z'‖ ≤ C * M) ∧
        (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖x.u j ζ‖ ≤ C * M ∧ ‖x.uy j ζ‖ ≤ C * M) ∧
        D.Solves r x z) ∧
    (∀ x : Sol D, D.Adm r x → D.Hom r x → D.ZeroSol r x)

/-- Solvability of the nonlinear nodal Cousin problem: a holomorphic base map `f` and fibre
coordinate changes `u i` on the radius `7/8` disc which satisfy the overlaps of the two families,
the node coordinates and the smoothing parameters. -/
def Solvable (D : NodalDatum E m δ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ (f : E → E) (u : Fin m → ℂ → E → ℂ),
    f 0 = 0 ∧ AnalyticOnNhd ℂ f (Metric.ball (0 : E) ρ) ∧
    (∀ i, AnalyticOnNhd ℂ (fun p : ℂ × E => u i p.1 p.2)
      (Metric.ball (0 : ℂ) (7 / 8) ×ˢ Metric.ball (0 : E) ρ)) ∧
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (7 / 8), ∀ t ∈ Metric.ball (0 : E) ρ,
      u i z t ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (7 / 8), u i z 0 = z) ∧
    (∀ i, D.marked i → ∀ t ∈ Metric.ball (0 : E) ρ, u i 0 t = 0) ∧
    (∀ i j, ∀ z ∈ D.overlap (4 / 5) i j, ∀ t ∈ Metric.ball (0 : E) ρ,
      D.g i j (u i z t) (f t) = u j (D.g' i j z t) t) ∧
    (∀ j, ∀ t ∈ Metric.ball (0 : E) ρ, D.τ j (f t) = D.τ' j t) ∧
    (∀ i j, ∀ z ∈ D.Nm i j, ‖z‖ ≤ 4 / 5 →
      ‖D.x i j z 0‖ ≤ D.δr → ‖D.y i j z 0‖ ≤ D.δr → ∀ t ∈ Metric.ball (0 : E) ρ,
        D.x i j (u i z t) (f t) = D.x' i j z t ∧
          D.y i j (u i z t) (f t) = D.y' i j z t)

end NodalDatum

/-! ## Base coordinates centred at a point and the lift of the second family's charts -/

section Coordinates

variable {g n : ℕ}

/-- Base coordinates centred at `c`. -/
def coord (Q : CurveFamilyData g n) (c : Q.B) (s : BaseModel g n) : Q.B :=
  (extChartAt 𝓘(ℂ, BaseModel g n) c).symm (s + extChartAt 𝓘(ℂ, BaseModel g n) c c)

theorem coord_zero (Q : CurveFamilyData g n) (c : Q.B) : coord Q c 0 = c := by
  unfold coord
  rw [zero_add, extChartAt_to_inv]

theorem coord_apply (Q : CurveFamilyData g n) (c : Q.B) (s : BaseModel g n) :
    coord Q c s =
      (extChartAt 𝓘(ℂ, BaseModel g n) c).symm (s + extChartAt 𝓘(ℂ, BaseModel g n) c c) :=
  rfl

/-- The lift of the product charts of the second family to centred base coordinates. -/
def Ψ' (Q : CurveFamilyData g n) (c : Q.B) {m : ℕ} (ψ' : Fin m → ℂ → Q.B → Q.T) :
    Fin m → ℂ × BaseModel g n → Q.T :=
  fun i p => ψ' i p.1 (coord Q c p.2)

theorem Ψ'_apply (Q : CurveFamilyData g n) (c : Q.B) {m : ℕ}
    (ψ' : Fin m → ℂ → Q.B → Q.T) (i : Fin m) (z : ℂ) (s : BaseModel g n) :
    Ψ' Q c ψ' i (z, s) = ψ' i z (coord Q c s) :=
  rfl

end Coordinates

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver

end
