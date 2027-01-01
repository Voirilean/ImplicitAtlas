import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-! Index of the weighted linearized operator: comparison with the compact
normalization. Pardon, arXiv:1309.2370v6, Appendix B.4–5, (B.5.7)–(B.5.9).

For a gluing parameter `p` near `0` the fibre is read on the normalization
`Γ.N` of the abstract marked curve `Γ`. The points of `Γ.N` over the nodes of
`Γ` are exactly the preimages of the nodes which are still present at `p`,
i.e. of `c.pair p j 0` with `p.1 j = 0`; they are the singular points
`(point g p z).val ∉ g.D.reg`; the nodes present at `p` are indexed by
`{j : Fin g.D.N // p.1 j = 0}`, the other nodes of the family being smoothed
inside `Γ.N`. The index set may be empty, and `Γ.N` may be disconnected. -/

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Full.GW.AtlasFamily.IndexFormula
open AN EL DM

variable {I : Context} (g : G I) (p : g.D.P)

/-- The abstract marked curve of the fibre at `p`. -/
abbrev curve : NodalCurve := (g.D.S.P.obj (g.D.base p)).val.curve

/-- The point of the fibre under a point of the normalization. -/
def point (z : (curve g p).N) : g.D.C p :=
  g.D.S.P.realise (g.D.base p) ((curve g p).ν z)

/-- The same point of the normalization, seen in the normalizing surface of
the family. -/
def toRiem (z : (curve g p).N) : g.D.Riem p :=
  g.D.S.P.norm (g.D.base p) z

/-- The added marked points on the abstract curve. -/
def tipMark (i : Fin g.D.S.stab.ℓ) : (curve g p).C :=
  (g.D.S.P.realise (g.D.base p)).symm (g.tip p i)

variable {A : Type} [Fintype A]

/-- Holomorphic plane charts and smooth complex linear frames of the pullback
of `TX` by the preglued map, compatible with the bundle of the normalization. -/
structure Frames
    (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V))) where
  isOpen_source : ∀ a, IsOpen (B.S.chart a).source
  holomorphic : ∀ a, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun z : (curve g p).N => ((B.S.chart a z 0 : ℝ) : ℂ) +
      ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.S.chart a).source
  holomorphic_symm : ∀ a, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun w : ℂ => (B.S.chart a).symm ![w.re, w.im])
    {w : ℂ | ![w.re, w.im] ∈ (B.S.chart a).target}
  e : ∀ (_ : A) (_ : (curve g p).N), (Fin (Module.finrank ℝ I.V) → ℝ) ≃L[ℝ] I.V
  smooth : letI := I.J.ac.manifold
    ∀ (a : A) (v : Fin (Module.finrank ℝ I.V) → ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun z : (curve g p).N => (⟨g.u p (point g p z), e a z v⟩ : I.TX))
        (B.S.chart a).source
  trans : ∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
    ∀ v, e b z (Matrix.mulVec (B.T.trans a b z) v) = e a z v
  complex : ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
    e a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) =
      I.J.ac.endo (g.u p (point g p z)) (e a z v)

variable {g p}
variable {B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V))}

/-- One pair of branches for every node, glued through the common fibre, and
the added marked points with the tangent space of the divisor. -/
structure Incidence (F : Frames g p B)
    (nd : Fin (curve g p).numNodes → NodePair B.S (Fin (Module.finrank ℝ I.V)))
    (q : Fin g.D.S.stab.ℓ → MarkedPoint B.S)
    (T : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ)) : Prop where
  node : ∀ i, (curve g p).ν (nd i).plus = (curve g p).ν (nd i).minus
  node_surj : ∀ c ∈ (curve g p).nodes, ∃ i, (curve g p).ν (nd i).plus = c
  glue : ∀ i v, F.e (nd i).minusChart (nd i).minus (Matrix.mulVec (nd i).glue v) =
    F.e (nd i).plusChart (nd i).plus v
  tip : ∀ i, (curve g p).ν (q i).pt = tipMark g p i
  tangent : ∀ i v, v ∈ T i ↔
    F.e (q i).chart (q i).pt v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i))

/-- Banach realizations of the two Sobolev spaces on the normalization, with
the point evaluations used in the constraints. -/
structure Model (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V)))
    (nd : Fin (curve g p).numNodes → NodePair B.S (Fin (Module.finrank ℝ I.V)))
    (q : Fin g.D.S.stab.ℓ → MarkedPoint B.S) where
  Wc : Type
  Yc : Type
  [normedW : NormedAddCommGroup Wc]
  [spaceW : NormedSpace ℝ Wc]
  [completeW : CompleteSpace Wc]
  [normedY : NormedAddCommGroup Yc]
  [spaceY : NormedSpace ℝ Yc]
  [completeY : CompleteSpace Yc]
  RW : SobolevRealization B.S B.T g.D.k 2 Wc
  RY : SobolevRealization B.S B.F (g.D.k - 1) 2 Yc
  l : Fin (curve g p).numNodes → Wc →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)
  r : Fin (curve g p).numNodes → Wc →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)
  t : Fin g.D.S.stab.ℓ → Wc →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)
  eval_l : ∀ i, IsPointEvaluation B.S RW.sec (nd i).plusChart (nd i).plus (l i).toLinearMap
  eval_r : ∀ i, IsPointEvaluation B.S RW.sec (nd i).minusChart (nd i).minus (r i).toLinearMap
  eval_t : ∀ i, IsPointEvaluation B.S RW.sec (q i).chart (q i).pt (t i).toLinearMap

attribute [instance] Model.normedW Model.spaceW Model.completeW
  Model.normedY Model.spaceY Model.completeY

variable {nd : Fin (curve g p).numNodes → NodePair B.S (Fin (Module.finrank ℝ I.V))}
  {q : Fin g.D.S.stab.ℓ → MarkedPoint B.S}

/-- The matched sections with tangency at the added points. -/
abbrev Model.constrained (N : Model B nd q)
    (T : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ)) :
    Submodule ℝ N.Wc :=
  continuousNodalSubspace nd N.l N.r N.t T

variable (w : W g)

/-- A field of the weighted space in the frames of a chart. -/
def localField (F : Frames g p B) (ξ : (w.f p).X) (a : A) (y : PlaneCoord) :
    Fin (Module.finrank ℝ I.V) → ℝ :=
  (F.e a ((B.S.chart a).symm y)).symm (w.fld p ξ (point g p ((B.S.chart a).symm y)))

/-- The value on the first coordinate vector of a form of the weighted space. -/
def formValue (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V)))
    (η : (w.f p).H) (a : A) (y : PlaneCoord) : I.V :=
  let ψ : PlaneCoord → g.D.Riem p := fun y' => toRiem g p ((B.S.chart a).symm y')
  w.form p η (ψ y) (g.deriv p ψ y (planeDir 0))

/-- The linearized operator in frames: the Cauchy–Riemann operator of the
bundle, a smooth order zero term on the whole normalization, and finitely many
rank one terms supported away from the singular points. The functionals are
defined on the whole source, including the obstruction coefficients. -/
structure Linearization (F : Frames g p B)
    (Z : A → PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ)
    (m : ℕ) (lam : Fin m → (w.f p).X →L[ℝ] ℝ)
    (β : Fin m → SectionFamily A (Fin (Module.finrank ℝ I.V))) : Prop where
  Z_smooth : ∀ (s : ℕ) (a : A),
    ContDiffOn ℝ s (fun y => fun i j => Z a y i j) (B.S.chart a).target
  Z_compat : ∀ a b, ∀ y ∈ B.S.overlap a b,
    Z b (B.S.change a b y) * B.T.trans a b ((B.S.chart a).symm y) =
      B.F.trans a b ((B.S.chart a).symm y) * Z a y
  β_smooth : ∀ i (s : ℕ) (a : A), ContDiffOn ℝ s (β i a) (B.S.chart a).target
  β_compat : ∀ i a b, ∀ y ∈ B.S.overlap a b,
    β i b (B.S.change a b y) = Matrix.mulVec (B.F.trans a b ((B.S.chart a).symm y)) (β i a y)
  β_vanish : ∀ i a, ∀ y ∈ (B.S.chart a).target,
    (point g p ((B.S.chart a).symm y)).val ∉ g.D.reg → ∀ᶠ y' in 𝓝 y, β i a y' = 0
  differentiable : ∀ ξ a, ∀ y ∈ (B.S.chart a).target,
    (point g p ((B.S.chart a).symm y)).val ∈ g.D.reg →
      DifferentiableAt ℝ (localField w F ξ a) y
  formula : ∀ ξ a, ∀ y ∈ (B.S.chart a).target,
    (point g p ((B.S.chart a).symm y)).val ∈ g.D.reg →
      formValue w B ((w.f p).D ξ) a y =
        F.e a ((B.S.chart a).symm y)
          ((B.localOperator a).applySmooth (localField w F ξ a) y +
            Matrix.mulVec (Z a y) (localField w F ξ a y) + ∑ i, lam i ξ • β i a y)

/-- The compact spaces sit in the weighted spaces by the identity of fields
and forms read in frames. -/
structure Coordinates (F : Frames g p B) (N : Model B nd q)
    (T : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ))
    (i : (↥(N.constrained T) × g.D.S.E) →L[ℝ] (w.f p).X)
    (j : N.Yc →L[ℝ] (w.f p).H) : Prop where
  coeff_eq : ∀ v, w.coeff p (i v) = v.2
  field_eq : ∀ v a, ∀ᵐ y ∂volume.restrict (B.S.chart a).target,
    w.fld p (i v) (point g p ((B.S.chart a).symm y)) =
      F.e a ((B.S.chart a).symm y) (N.RW.sec v.1.1 a y)
  form_eq : ∀ h a, ∀ᵐ y ∂volume.restrict (B.S.chart a).target,
    formValue w B (j h) a y = F.e a ((B.S.chart a).symm y) (N.RY.sec h a y)
  injective_i : Function.Injective i
  injective_j : Function.Injective j
  denseRange_j : DenseRange j
  /-- A form of the weighted space is determined by its values on the cores,
  so an equation read in charts is an equation in the space. -/
  form_ext : ∀ η₁ η₂ : (w.f p).H,
    (∀ a, ∀ᵐ y ∂volume.restrict (B.S.core a),
      formValue w B η₁ a y = formValue w B η₂ a y) → η₁ = η₂

/-- **Linearization.** -/
def LinearizeStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (A : Type) [Fintype A]
      (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V)))
      (F : Frames g p B),
      ∃ (Z : A → PlaneCoord →
            Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ)
        (m : ℕ) (lam : Fin m → (w.f p).X →L[ℝ] ℝ)
        (β : Fin m → SectionFamily A (Fin (Module.finrank ℝ I.V))),
        Linearization w F Z m lam β

/-- **Embedding of the compact spaces.** -/
def EmbedStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (A : Type) [Fintype A]
      (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V)))
      (F : Frames g p B)
      (nd : Fin (curve g p).numNodes → NodePair B.S (Fin (Module.finrank ℝ I.V)))
      (q : Fin g.D.S.stab.ℓ → MarkedPoint B.S)
      (T : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ)),
      Incidence F nd q T →
      ∀ N : Model B nd q,
        ∃ (i : (↥(N.constrained T) × g.D.S.E) →L[ℝ] (w.f p).X)
          (j : N.Yc →L[ℝ] (w.f p).H), Coordinates w F N T i j

/-- **Lifting.** A weighted solution whose image comes from the compact space
comes from the compact space. -/
def LiftStatement : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (A : Type) [Fintype A]
      (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V)))
      (F : Frames g p B)
      (nd : Fin (curve g p).numNodes → NodePair B.S (Fin (Module.finrank ℝ I.V)))
      (q : Fin g.D.S.stab.ℓ → MarkedPoint B.S)
      (T : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ)),
      Incidence F nd q T →
      ∀ (N : Model B nd q)
        (i : (↥(N.constrained T) × g.D.S.E) →L[ℝ] (w.f p).X)
        (j : N.Yc →L[ℝ] (w.f p).H), Coordinates w F N T i j →
      ∀ (Z : A → PlaneCoord →
            Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ)
        (m : ℕ) (lam : Fin m → (w.f p).X →L[ℝ] ℝ)
        (β : Fin m → SectionFamily A (Fin (Module.finrank ℝ I.V))),
        Linearization w F Z m lam β →
        ∀ x : (w.f p).X, (w.f p).D x ∈ Set.range j → x ∈ Set.range i

end ImplicitAtlas.Full.GW.AtlasFamily.IndexFormula
end
