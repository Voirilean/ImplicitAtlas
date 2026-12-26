import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Main

noncomputable section
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_TWISTED :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      ∀ (F : ResolutionFaceData E A ω R) (S : Type) [Ring S] (G : GradedRingStr S)
        (obj : (resolutionSemiBase F).cell 0 → GradedModule.{0, 0} S G)
        (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
          (obj v).carrier ≃ novikovSubmodule R (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
            (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))),
        TwistedResolutionMapStatement E A ω R Γ hΓ F S G obj carrierEquiv :=
  @ImplicitAtlas.Full.FA.TwistedRelations.twistedResolutionMaps

end
