import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.ResolutionKan.Main

noncomputable section
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_KAN :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      (∀ t s, ImplicitAtlas.Full.GA.UnitsAt (A.atlas t s).atlas.lab R) →
      ∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
        (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
          π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
        boundaryLifting π ∧ hornLifting π :=
  @ImplicitAtlas.Full.FA.ResolutionKan.exists_trivialKanResolution

end
