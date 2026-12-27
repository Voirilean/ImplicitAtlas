import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Main

noncomputable section
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_COEFF :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      ∀ (hfin : ZeroVirtualDimensionFinite E), IsEverywhereRegular A.toCornerAtlas →
        ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
            (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
            ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
          MatrixCoefficientStatement E A ω orientEval hfin R :=
  @ImplicitAtlas.Full.FA.RegularMatrixCoefficient.exists_matrixCoefficient

end
