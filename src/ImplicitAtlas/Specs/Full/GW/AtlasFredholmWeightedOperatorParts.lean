import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts

/-! Flat split interface for the operator of the concrete weighted cylindrical model.

* `Lin`: on `FrozenSubspace w p` the operator of the family is the derivative of the residual at
  fixed marked points.  It is proved in the parent reduction.
* `Realizes`: the chart operators are the linearisation of that residual in the frames of the atlas.
* `ChartStatement`: elliptic chart operators realising the linearisation exist.
* `CoreStatement`: such operators are natural on the punctured core and satisfy the core half of
  `IsWeakImage`.
* `EndStatement`: such operators determine admissible end operators which glue and satisfy the end
  half of `IsWeakImage`. -/

noncomputable section
open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.DM ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts

open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model

/-- The residual of the section `h` of the pregluing at `p`, with perturbation parameter `e` and
fixed marked points `pts`, transported back to the pregluing. -/
def locResidual {I : Context} {g : G I} (p : g.D.P) (e : g.D.S.E) (pts : Fin I.r → g.D.C p)
    (hx : ∀ i, (pts i).val ∈ g.D.reg) (h : g.D.Riem p → I.V) (z : g.D.Riem p) (v : ℂ) : I.V :=
  let q := (g.D.norm p).ν z
  let m := fun l => g.tube.exp (g.u p ((g.D.norm p).ν l)) (h l)
  g.tube.pt (m z) (g.u p q)
    (gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo (m z)))
      (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) m z))
      (fun a => g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i,(pts i).property⟩) z (m z) a) v)

/-- Linearisation of the family on the frozen subspace: the marked points lie in their branches and
`(w.f p).D ξ` is the derivative of the residual along `ξ` at these fixed marked points. -/
def Lin {I : Context} {g : G I} (w : W g) (p : g.D.P) : Prop :=
  ∃ hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg, (∀ i, (w.pts p 0 i).val ∈ g.branch i) ∧
    ∀ ξ ∈ FrozenSubspace w p, ∀ z : g.D.Riem p, ((g.D.norm p).ν z).val ∈ g.D.reg → ∀ v : ℂ,
      HasDerivAt (fun s : ℝ => locResidual p g.D.S.center.param (w.pts p 0) hx
          (s • fun l => w.fld p ξ ((g.D.norm p).ν l)) z v)
        (w.form p ((w.f p).D ξ) z v) 0

def LinStatement : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω → Lin w p

/-- The chart operators compute the derivative of the residual at every regular point of every
chart, on every section whose expression in the source frame is differentiable at the point. -/
def Realizes {I : Context} {g : G I} {p : g.D.P} (A : WeightedAtlasData g p) (e : g.D.S.E)
    (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (op : A.A → ChartFirstOrder (G.UnitFrame (I := I))) : Prop :=
  ∀ a, ∀ y ∈ (A.S.chart a).target, ((g.D.norm p).ν ((A.S.chart a).symm y)).val ∈ g.D.reg →
    ∀ h : g.D.Riem p → I.V,
      DifferentiableAt ℝ (fun y' => A.srcTriv a ((A.S.chart a).symm y')
        (h ((A.S.chart a).symm y'))) y →
      HasDerivAt (fun s : ℝ => A.tgtTriv a ((A.S.chart a).symm y)
          (locResidual p e pts hx (s • h) ((A.S.chart a).symm y)
            (A.tgtVec a ((A.S.chart a).symm y))))
        ((op a).applySmooth (fun y' => A.srcTriv a ((A.S.chart a).symm y')
          (h ((A.S.chart a).symm y'))) y) 0

/-- A choice of weighted atlas at every smooth parameter of every good presentation. -/
abbrev AtlasChoice :=
  ∀ (I : Context) (g : G I), g.Good → ∀ p : g.D.P, p ∈ g.D.Ω → WeightedAtlasData g p

/-- Elliptic chart operators realising the linearisation exist. -/
def ChartStatement (M : AtlasChoice) : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (hg : g.Good),
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ hp : p ∈ g.D.Ω,
      ∀ (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg),
        (∀ i, (pts i).val ∈ g.branch i) →
        ∃ op : (M I g hg p hp).A → ChartFirstOrder (G.UnitFrame (I := I)),
          (∀ a, (op a).SmoothEllipticOn ((M I g hg p hp).S.chart a).target) ∧
            Realizes (M I g hg p hp) g.D.S.center.param pts hx op

/-- The core half: naturality on the punctured core and the core weak equations. -/
def CoreStatement (M : AtlasChoice) : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ hp : p ∈ g.D.Ω, Lin w p →
      ∀ (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg)
        (op : (M I g hg p hp).A → ChartFirstOrder (G.UnitFrame (I := I))),
        (∀ a, (op a).SmoothEllipticOn ((M I g hg p hp).S.chart a).target) →
        Realizes (M I g hg p hp) g.D.S.center.param (w.pts p 0) hx op →
        ((M I g hg p hp).toData op (fun _ => dummyOp _) (fun _ => dummyLimit _)
            (fun _ => 0) (fun _ => 0)).OperatorIsNatural ∧
          ∀ (ξ : ↥(FrozenSubspace w p)) (a : (M I g hg p hp).A),
            (op a).WeakEquation
              (((M I g hg p hp).toData op (fun _ => dummyOp _) (fun _ => dummyLimit _)
                (fun _ => 0) (fun _ => 0)).puncturedTarget a)
              (((M I g hg p hp).srcMap w ξ).1 a)
              (((M I g hg p hp).tgtMap w ((w.f p).D ξ.1)).1 a)

/-- The end half: admissible end operators, gluing, and the end weak equations. -/
def EndStatement (M : AtlasChoice) : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ hp : p ∈ g.D.Ω, Lin w p →
      ∀ (hx : ∀ i, (w.pts p 0 i).val ∈ g.D.reg)
        (op : (M I g hg p hp).A → ChartFirstOrder (G.UnitFrame (I := I))),
        (∀ a, (op a).SmoothEllipticOn ((M I g hg p hp).S.chart a).target) →
        Realizes (M I g hg p hp) g.D.S.center.param (w.pts p 0) hx op →
        ∃ (endOp : NodeEnd g p → ChartFirstOrder (G.UnitFrame (I := I)))
          (endLimit : NodeEnd g p → EndLimit (G.UnitFrame (I := I)))
          (endJ : NodeEnd g p → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ)
          (endA : NodeEnd g p → OrbitOperator (EuclideanSpace ℝ (G.UnitFrame (I := I)))),
          (∀ e, (((M I g hg p hp).toData op endOp endLimit endJ endA).endData e).Admissible
              g.D.k g.D.δ) ∧
            ((M I g hg p hp).toData op endOp endLimit endJ endA).EndOperatorsGlue ∧
            ∀ (ξ : ↥(FrozenSubspace w p)) (e : NodeEnd g p),
              (((M I g hg p hp).toData op endOp endLimit endJ endA).endData e).op.WeakEquation
                (((M I g hg p hp).toData op endOp endLimit endJ endA).endData e).region.strip
                (srcEndExpr ((M I g hg p hp).toData op endOp endLimit endJ endA) g.D.δ (1 / 2)
                  ((M I g hg p hp).srcMap w ξ) e)
                (((M I g hg p hp).tgtMap w ((w.f p).D ξ.1)).2 e)

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
