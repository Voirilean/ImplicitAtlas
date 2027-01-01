import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# The cylindrical model of the nearby linearization

Public data shared by the five statements below (Pardon, arXiv:1309.2370v6, §B.4, §B.5).
The domain is the normalization of the nodal fibre at the parameter `p`. Its charts are the
normalized disks, one holomorphic disk at each of the two preimages of every node, and the open
necks. There is one bubble end at each preimage of a node; its operator is the change of variables
of the core operator, so the two agree on the collar by construction.
-/

noncomputable section
open scoped Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Weighted
open AN EL DM

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

variable {I : Context} {g : G I}

/-! ### The frozen part of the domain -/

/-- The obstruction coefficient and the field values at the central marked points. -/
def constraint (w : W g) (p : g.D.P) : (w.f p).X →ₗ[ℝ] g.D.S.E × (Fin I.r → I.V) :=
  (w.coeff p).toLinearMap.prod
    (LinearMap.pi fun i =>
      (LinearMap.proj (R := ℝ) (φ := fun _ : g.D.C p => I.V) (w.pts p 0 i)).comp (w.fld p))

/-- The frozen part of the domain. -/
abbrev frozen (w : W g) (p : g.D.P) : Submodule ℝ (w.f p).X :=
  LinearMap.ker (constraint w p)

/-! ### Charts -/

/-- Normalized disks, the two branches at every node of the fibre, and the open necks. -/
abbrev ModelChart (g : G I) (p : g.D.P) :=
  Fin g.c.m ⊕ ({j : Fin g.D.N // p.1 j = 0} × Bool) ⊕ {j : Fin g.D.N // p.1 j ≠ 0}

/-- One bubble end at each preimage of a node. -/
abbrev EndIdx (g : G I) (p : g.D.P) := {j : Fin g.D.N // p.1 j = 0} × Bool

abbrev nodeIdx {p : g.D.P} (e : EndIdx g p) : ModelChart g p := Sum.inr (Sum.inl e)

abbrev neckIdx {p : g.D.P} (j : {j : Fin g.D.N // p.1 j ≠ 0}) : ModelChart g p :=
  Sum.inr (Sum.inr j)

/-- The coordinate domain of a chart. -/
def chartTarget (g : G I) (p : g.D.P) : ModelChart g p → Set PlaneCoord
  | .inl _ => disk 2
  | .inr (.inl _) => disk 1
  | .inr (.inr j) => {z | ‖p.1 j.1‖ < ‖z‖ ∧ ‖z‖ < 1}

/-- The relatively compact core of a chart. -/
def chartCore (g : G I) (p : g.D.P) : ModelChart g p → Set PlaneCoord
  | .inl _ => disk 1
  | .inr (.inl _) => disk (Real.exp (-1/8))
  | .inr (.inr j) => {z | ‖p.1 j.1‖ * Real.exp (1/8) < ‖z‖ ∧ ‖z‖ < Real.exp (-1/8)}

/-! ### Frames -/

/-- The trivialization of the tangent bundle of the target along the field, in a chart. -/
def triv (g : G I) (p : g.D.P) (S : ChartSystem (g.D.Riem p) (ModelChart g p)) :
    ModelChart g p → g.D.Riem p → (I.V ≃ₗ[ℝ] I.R)
  | .inl i, x => g.frame i (S.chart (.inl i) x)
  | .inr (.inl e), x =>
      (g.tube.pt (g.u p ((g.D.norm p).ν x)) (g.node e.1.1)).trans (g.nodeFrame e.1.1)
  | .inr (.inr j), x =>
      (g.tube.pt (g.u p ((g.D.norm p).ν x)) (g.node j.1)).trans (g.nodeFrame j.1)

/-- The tangent vector of the normalization along the first coordinate of a chart. An antilinear
form is read off by its value on this vector. -/
def dpt (g : G I) (p : g.D.P) (S : ChartSystem (g.D.Riem p) (ModelChart g p))
    (a : ModelChart g p) (x : g.D.Riem p) : ℂ :=
  g.deriv p (fun y => (S.chart a).symm y) (S.chart a x) (planeDir 0)

/-! ### Geometry of the ends -/

/-- Real matrices of the size of the target. -/
abbrev TgtMat (I : Context) :=
  Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ

/-- The almost complex structure at the node `j`, in the node frame. -/
def endJ (g : G I) (j : Fin g.D.N) : TgtMat I :=
  let A : I.V →L[ℝ] I.V := I.J.ac.endo (g.node j)
  LinearMap.toMatrix'
    (((g.nodeFrame j).toLinearMap.comp A.toLinearMap).comp (g.nodeFrame j).symm.toLinearMap)

/-- The collar `1 < s < 2` of an end. -/
def nodeCollar : Set PlaneCoord := (EndDirection.positive.region 1).collarStrip 1

/-- Frame change from the form on the cylinder (value on `∂ₛ`) to the form in the disk chart. -/
def nodeTgtFrame (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    TgtMat I :=
  Real.exp (y 1) •
    ((-Real.cos (2 * Real.pi * y 0)) • (1 : TgtMat I)
      + Real.sin (2 * Real.pi * y 0) • endJ g j)

/-- The inverse of `nodeTgtFrame` (using `J² = -1`). -/
def nodeTgtFrameInv (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    TgtMat I :=
  Real.exp (-(y 1)) •
    ((-Real.cos (2 * Real.pi * y 0)) • (1 : TgtMat I)
      - Real.sin (2 * Real.pi * y 0) • endJ g j)

/-- The inverse Jacobian of `endToDisc`: the entry `d' d` is `∂y_{d'}/∂z_d`. -/
def discJacInv (y : PlaneCoord) : Fin 2 → Fin 2 → ℝ :=
  ![(Real.exp (y 1) / (2 * Real.pi)) •
      ![-Real.sin (2 * Real.pi * y 0), -Real.cos (2 * Real.pi * y 0)],
    Real.exp (y 1) • ![-Real.cos (2 * Real.pi * y 0), Real.sin (2 * Real.pi * y 0)]]

/-- The operator of an end: the core operator in the cylinder coordinates. -/
def nodeEndOp (g : G I) (j : Fin g.D.N)
    (C : ChartFirstOrder (Fin (Module.finrank ℝ I.V))) :
    ChartFirstOrder (Fin (Module.finrank ℝ I.V)) where
  A y d' := nodeTgtFrameInv g j y * ∑ d : Fin 2, discJacInv y d' d • C.A (endToDisc y) d
  B y := nodeTgtFrameInv g j y * C.B (endToDisc y)

/-- The translation invariant limit of the operator of an end. -/
def nodeLimit (g : G I) (j : Fin g.D.N) : EndLimit (Fin (Module.finrank ℝ I.V)) where
  a₁ := fun _ => (1 / 2 : ℝ) • (1 : TgtMat I)
  a₀ := fun _ => ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g j
  b := fun _ => 0
  smooth_a₁ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_a₀ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_b := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩

/-! ### The data -/

/-- Charts of the normalization of the fibre at `p`, the bundles in these charts and the geometry
of the ends. Every field is a property of the data; the operators are chosen separately. -/
structure ModelAtlas (g : G I) (p : g.D.P) where
  S : ChartSystem (g.D.Riem p) (ModelChart g p)
  src : BundleCocycle S (Fin (Module.finrank ℝ I.V))
  tgt : BundleCocycle S (Fin (Module.finrank ℝ I.V))
  target_eq : ∀ a, (S.chart a).target = chartTarget g p a
  core_eq : ∀ a, S.core a = chartCore g p a
  source_open : ∀ a, IsOpen (S.chart a).source
  contMDiffOn_chart : ∀ a,
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) ∞ (S.chart a) (S.chart a).source
  contMDiffOn_symm : ∀ a,
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (S.chart a).symm (S.chart a).target
  patch_point : ∀ i, ∀ z ∈ disk 2, (S.chart (Sum.inl i)).symm z = g.c.patch p i z
  node_point : ∀ (e : EndIdx g p) (y : PlaneCoord), 0 < y 1 →
    (S.chart (nodeIdx e)).symm (endToDisc y) = g.c.cyl p e.1.1 e.2 y
  node_holo : ∀ (e : EndIdx g p), ∀ z ∈ (S.chart (nodeIdx e)).target,
    g.deriv p (fun y => (S.chart (nodeIdx e)).symm y) z (planeDir 1)
      = Complex.I * g.deriv p (fun y => (S.chart (nodeIdx e)).symm y) z (planeDir 0)
  neck_point : ∀ (j : {j : Fin g.D.N // p.1 j ≠ 0}) (y : PlaneCoord), 0 < y 1 →
    y 1 < 6 * length (p.1 j.1) →
    (S.chart (neckIdx j)).symm (endToDisc y) = g.c.cyl p j.1 true y
  src_eq : ∀ a b, ∀ x ∈ (S.chart a).source ∩ (S.chart b).source, ∀ v : I.V,
    (src.trans a b x).mulVec (triv g p S a x v) = triv g p S b x v
  tgt_eq : ∀ a b, ∀ x ∈ (S.chart a).source ∩ (S.chart b).source, ∀ φ : ℂ →ₗ[ℝ] I.V,
    (∀ c : ℂ, φ (Complex.I * c) = -I.J.ac.endo (g.u p ((g.D.norm p).ν x)) (φ c)) →
    (tgt.trans a b x).mulVec (triv g p S a x (φ (dpt g p S a x)))
      = triv g p S b x (φ (dpt g p S b x))
  openOverlaps : S.HasOpenOverlaps
  smoothAtlas : S.IsSmoothAtlas
  separatedAtlas : S.IsSeparatedAtlas
  smoothSrc : src.IsSmooth
  smoothTgt : tgt.IsSmooth
  excised_sub : ∀ e : EndIdx g p,
    Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) ⊆ (S.chart (nodeIdx e)).target
  change_mem : ∀ (e : EndIdx g p), ∀ y ∈ nodeCollar, endToDisc y ∈ (S.chart (nodeIdx e)).target
  contDiffOn_change : ContDiffOn ℝ S.regularity endToDisc nodeCollar
  contDiffOn_tgtFrame : ∀ e : EndIdx g p,
    ContDiffOn ℝ S.regularity (fun y => fun i k => nodeTgtFrame g e.1.1 y i k) nodeCollar
  isUnit_tgtFrame : ∀ (e : EndIdx g p), ∀ y ∈ nodeCollar, IsUnit (nodeTgtFrame g e.1.1 y)
  ends_disjoint : Pairwise fun e e' : EndIdx g p =>
    Disjoint (⇑(S.chart (nodeIdx e)).symm '' Metric.ball (0 : PlaneCoord) (Real.exp (-1)))
      (⇑(S.chart (nodeIdx e')).symm '' Metric.ball (0 : PlaneCoord) (Real.exp (-1)))

/-- The operators in the core charts and the asymptotic operators of the ends. -/
structure ModelOps (g : G I) (p : g.D.P) where
  core : ModelChart g p → ChartFirstOrder (Fin (Module.finrank ℝ I.V))
  asym : EndIdx g p → OrbitOperator (EuclideanSpace ℝ (Fin (Module.finrank ℝ I.V)))

namespace ModelAtlas
variable {p : g.D.P}

/-- The bubble end at the node preimage `e`. -/
def endData (A : ModelAtlas g p) (O : ModelOps g p) (e : EndIdx g p) :
    CylindricalEnd (Fin (Module.finrank ℝ I.V)) A.S where
  direction := .positive
  start := 1
  chartIdx := nodeIdx e
  collar := nodeCollar
  isOpen_collar := CylinderRegion.isOpen_collarStrip _ _
  collar_sub := CylinderRegion.collarStrip_subset_strip .positive 1 1
  excised := Metric.closedBall 0 (Real.exp (-2))
  isCompact_excised := isCompact_closedBall _ _
  excised_sub := A.excised_sub e
  change := endToDisc
  change_mem := A.change_mem e
  contDiffOn_change := A.contDiffOn_change
  srcFrame := fun _ => 1
  tgtFrame := nodeTgtFrame g e.1.1
  contDiffOn_srcFrame := contDiffOn_const
  contDiffOn_tgtFrame := A.contDiffOn_tgtFrame e
  isUnit_srcFrame := fun _ _ => isUnit_one
  isUnit_tgtFrame := A.isUnit_tgtFrame e
  op := nodeEndOp g e.1.1 (O.core (nodeIdx e))
  limit := nodeLimit g e.1.1
  spectral := .bubble (endJ g e.1.1) (O.asym e)

/-- The cylindrical elliptic datum of the fibre at `p`. -/
def toData (A : ModelAtlas g p) (O : ModelOps g p) :
    CylindricalEllipticData (Fin (Module.finrank ℝ I.V)) where
  Surf := g.D.Riem p
  A := ModelChart g p
  fintypeA := inferInstance
  S := A.S
  src := A.src
  tgt := A.tgt
  op := O.core
  E := EndIdx g p
  fintypeE := inferInstance
  endData := A.endData O

end ModelAtlas

/-! ### Representatives of fields and forms -/

/-- A field in the core charts, the node values and the weighted remainders on the ends. -/
def srcRep {p : g.D.P} (A : ModelAtlas g p) (v : g.Field p) :
    SectionFamily (ModelChart g p) (Fin (Module.finrank ℝ I.V)) ×
      (EndIdx g p → Fin (Module.finrank ℝ I.V) → ℝ) ×
      (EndIdx g p → PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ) :=
  (fun a y => triv g p A.S a ((A.S.chart a).symm y) (v ((g.D.norm p).ν ((A.S.chart a).symm y))),
    fun e => g.nodeFrame e.1.1 (v (g.c.pair p e.1.1 0)),
    fun e y => Real.exp (g.D.δ * (y 1 - 1)) •
      (g.anchored p e.1.1 e.2 y (v (g.c.endPt p e.1.1 e.2 y))
        - g.nodeFrame e.1.1 (v (g.c.pair p e.1.1 0))))

/-- A form in the core charts and (on `∂ₛ`) on the ends. -/
def tgtRep {p : g.D.P} (A : ModelAtlas g p) (h : g.Form p) :
    SectionFamily (ModelChart g p) (Fin (Module.finrank ℝ I.V)) ×
      (EndIdx g p → PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ) :=
  (fun a y => triv g p A.S a ((A.S.chart a).symm y)
      (h ((A.S.chart a).symm y) (dpt g p A.S a ((A.S.chart a).symm y))),
    fun e y => g.anchored p e.1.1 e.2 y
      (h (g.c.cyl p e.1.1 e.2 y) (g.deriv p (g.c.cyl p e.1.1 e.2) y (planeDir 1))))

/-! ### The linearization in the charts -/

/-- The pointwise equation at the central parameter and marked points, transported to the
central field. -/
def residualAt (w : W g) (p : g.D.P) (m' : g.D.Riem p → I.X)
    (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg) (z : g.D.Riem p) (v : ℂ) : I.V :=
  g.tube.pt (m' z) (g.u p ((g.D.norm p).ν z))
    (gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo (m' z)))
      (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) m' z))
      (fun a => g.D.S.lam.pullback g.D.S.center.param (g.D.base p) (fun i => (w.pts p 0 i).val)
        (fun i => ⟨hx i,(w.pts p 0 i).property⟩) z (m' z) a) v)

/-- The map obtained from the central one by adding `t` times the chart section `s`. -/
def perturb {p : g.D.P} (A : ModelAtlas g p) (a : ModelChart g p)
    (s : PlaneCoord → I.R) (t : ℝ) : g.D.Riem p → I.X :=
  fun x => g.tube.exp (g.u p ((g.D.norm p).ν x)) ((triv g p A.S a x).symm (t • s (A.S.chart a x)))

/-- The core operators are the derivative of the equation in the charts. -/
def IsLinearization (w : W g) {p : g.D.P} (A : ModelAtlas g p) (O : ModelOps g p) : Prop :=
  ∀ hx : (∀ i, (w.pts p 0 i).val ∈ g.D.reg), ∀ a : ModelChart g p,
    ∀ s : PlaneCoord → I.R, ContDiffOn ℝ 2 s (A.S.chart a).target →
      ∀ y ∈ (A.S.chart a).target,
        HasDerivAt (fun t : ℝ =>
            triv g p A.S a ((A.S.chart a).symm y)
              (residualAt w p (perturb A a s t) hx ((A.S.chart a).symm y)
                (dpt g p A.S a ((A.S.chart a).symm y))))
          ((O.core a).applySmooth s y) 0

/-! ### The five statements -/

/-- **(A)** Charts, bundles and end geometry of the normalized fibre. -/
def ChartsStatement : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ᶠ p in 𝓝 (0 : g.D.P), Nonempty (ModelAtlas g p)

/-- **(B)** The linearization in the charts, and admissibility of the cylindrical datum. -/
def OperatorStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    ∀ A : ModelAtlas g p, ∃ O : ModelOps g p,
      IsLinearization w A O ∧ (A.toData O).Admissible g.D.k g.D.δ g.D.δ

/-- **(C1)** The frozen domain is the cylindrical source space up to a Fredholm map. -/
def SpacesXStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    ∀ (A : ModelAtlas g p) (O : ModelOps g p),
      (A.toData O).Admissible g.D.k g.D.δ g.D.δ →
      ∀ R : CylindricalFredholmRealization (A.toData O) g.D.k g.D.δ g.D.δ,
        ∃ S : frozen w p →L[ℝ] R.Xs,
          fredholmCondition S ∧ ∀ ξ : frozen w p, R.relS (S ξ) (srcRep A (w.fld p ξ))

/-- **(C2)** The target of the nearby domain is the cylindrical target space up to a Fredholm
map. -/
def SpacesHStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    ∀ (A : ModelAtlas g p) (O : ModelOps g p),
      (A.toData O).Admissible g.D.k g.D.δ g.D.δ →
      ∀ R : CylindricalFredholmRealization (A.toData O) g.D.k g.D.δ g.D.δ,
        ∃ T : (w.f p).H →L[ℝ] R.Xt,
          fredholmCondition T ∧ ∀ η : (w.f p).H, R.relT (T η) (tgtRep A (w.form p η))

/-- **(D)** The derivative of the equation of the family is the cylindrical operator. -/
def IdentityStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    ∀ (A : ModelAtlas g p) (O : ModelOps g p), IsLinearization w A O →
      (A.toData O).Admissible g.D.k g.D.δ g.D.δ →
      ∀ ξ ∈ frozen w p,
        IsWeakImage (A.toData O) g.D.δ g.D.δ (srcRep A (w.fld p ξ))
          (tgtRep A (w.form p ((w.f p).D ξ)))

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Weighted
