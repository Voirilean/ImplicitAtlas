import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Main

noncomputable section
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      (∀ t s, ImplicitAtlas.Full.GA.UnitsAt (A.atlas t s).atlas.lab R) →
      ∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
        ρ.toSemiMap.app n (topStdSimplex n) = σ :=
  @ImplicitAtlas.Full.FA.ResolutionExistence.exists_resolutionData

end
