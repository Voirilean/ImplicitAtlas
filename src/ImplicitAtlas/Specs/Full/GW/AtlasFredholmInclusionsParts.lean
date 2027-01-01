import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexFormulaParts

/-! Pardon arXiv:1309.2370v6, B.5.2.
Split interface for `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_INCLUSIONS`.
The three statements only mention the family `g`; the parent card converts fields and
forms into elements of `(w.f p).X` and `(w.f p).H` through `w.SpacesAt`.

Assembly done by the parent card:
* `i`: for `(ξ, e)`, `SourceLift` and `w.SpacesAt` give an element of `(w.f p).X` with field `v`
  and coefficient `e`. The field is determined by the point values of `RW.sec ξ`, so it depends
  linearly on `ξ`; since `SpacesAt` makes `(fld, coeff)` injective, `i` is linear. It is
  injective because a section with vanishing point values vanishes. The energy bound in
  `SourceLift` gives continuity.
* `j`: `TargetLift` and `w.SpacesAt` give the element of `(w.f p).H`. Linearity of `j` follows
  from the uniqueness clause of `TargetLift` and injectivity of `w.form p`. The energy bound
  gives continuity. If `j η = 0` then `FormRealizes` shows `RY.sec η` vanishes a.e. on every
  core, and `RY` is determined by these values, so `j` is injective.
* Density of the range of `j` follows from `TargetDense`, `SpacesAt` and `TargetLift`.

The energy bounds also follow from the parent statement together with `w.SpacesAt`, so the
children are not stronger than what the parent needs. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open AN EL DM NodalIndex

/-- The field `v` on the fibre is, at every chart point, the frame image of the continuous
representative of the unweighted Sobolev section `ξ`. -/
def FieldRealizes {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp) (ξ : Wsp) (v : g.Field p) :
    Prop :=
  ∀ (a : B.A) (z : (fibCurve g p).N), z ∈ (B.bundle.S.chart a).source →
    IsPointValue B.bundle.S (RW.sec ξ) a z
      ((B.e a z).symm (v (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))))

/-- The form `h` on the fibre is, in every chart, the `(0,1)`-form given by the section `η`. -/
def FormRealizes {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp) (η : Ysp)
    (h : g.Form p) : Prop :=
  ∀ a : B.A, RY.sec η a =ᵐ[MeasureTheory.volume.restrict (B.bundle.S.core a)]
    fun y =>
      let z := (B.bundle.S.chart a).symm y
      (B.e a z).symm
        (h (g.D.S.P.norm (g.D.base p) z)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u => g.D.S.P.norm (g.D.base p) ((B.bundle.S.chart a).symm u)) y (planeDir 0)))

/-- Child `SOURCE`: a continuous nodal Sobolev section gives a field with finite weighted
source energy, bounded by the Sobolev norm of the section. -/
def SourceLift : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Wsp : Type) [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
        (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
        (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)),
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap) →
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap) →
        (∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap) →
        ∃ C : ℝ, ∀ ξ ∈ continuousNodalSubspace B.pNode evP evM evQ B.TSub,
          ∃ v : g.Field p, FieldRealizes B RW ξ v ∧
            ∃ r, r ≤ C * ‖ξ‖ ^ 2 ∧ g.SourceSq p v 0 r

/-- Child `TARGET`: every unweighted `(0,1)`-section determines a unique form with finite
weighted target energy, and that energy is bounded by the Sobolev norm of the section. -/
def TargetLift : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Ysp : Type) [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
        (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp),
        ∃ C : ℝ, ∀ η : Ysp, ∃ h : g.Form p,
          (FormRealizes B RY η h ∧ ∃ r, r ≤ C * ‖η‖ ^ 2 ∧ g.TargetSq p h r) ∧
          ∀ h' : g.Form p, FormRealizes B RY η h' → (∃ r, g.TargetSq p h' r) → h' = h

/-- Child `DENSE`: forms coming from unweighted sections are dense in the weighted target
energy. -/
def TargetDense : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Ysp : Type) [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
        (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
        (h : g.Form p) (r : ℝ), g.TargetSq p h r → ∀ ε : ℝ, 0 < ε →
        ∃ (η : Ysp) (h' : g.Form p), FormRealizes B RY η h' ∧ (∃ r', g.TargetSq p h' r') ∧
          ∃ s < ε, g.TargetSq p (h - h') s

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
end
