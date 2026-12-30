import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Assembly

/-! Pardon, Definition 7.5.3 and Proposition 7.5.5, existence over one simplex.
Units are transported along the actual chart identification of the pullback. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)


theorem pull_units (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {R : Type} [CommRing R] (hu : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R)
    {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) :
    ∀ t s, GA.UnitsAt ((ResolutionPullback.atlas A f).atlas t s).atlas.lab R := by
  obtain ⟨i⟩ := ((ResolutionPullback.main E A ω).1 f).2
  intro t s a
  have hl := (i.h_restriction t s).2.1 a
  have hr : GA.UnitsAt (Resolution.unitLabels
      (labelAt (A.atlas (t.along f) (i.κ t s)).atlas.lab (i.r t s a))) R :=
    fun _ => hu _ _ (i.r t s a)
  rw [← hl] at hr
  exact hr ()

/-- Every simplex of the base is the top simplex of a resolution over the indicated ring. -/
theorem exists_resolutionData :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      (∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) →
      ∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
        ρ.toSemiMap.app n (topStdSimplex n) = σ := by
  intro X P H _ E A ω R _ _ _ _ hu n σ
  let f : SemiMap (SemiBase.stdSimplex n) X.toSemiBase :=
    ⟨fun _ a => X.toSemiBase.face σ a.1 a.2,
     fun a g hg => (X.toSemiBase.face_comp σ a.1 a.2 g hg).symm⟩
  obtain ⟨ρ,hρ⟩ := overMap A ω f (pull_units A ω hu f.toHom)
  refine ⟨ρ, ?_⟩
  rw [hρ]
  exact X.toSemiBase.face_id σ

end ImplicitAtlas.Full.FA.ResolutionExistence
end
