import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Main

open ImplicitAtlas ImplicitAtlas.Full.FA
open scoped Classical

theorem verify_XT3_FLOER_COUNTING_DIAGRAM :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
      (Γ : GradedActionGroup H), (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
      Nonempty (X.cell 0) →
      ∀ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
        (∀ (n : ℕ) (ρ : ResolutionData E A ω R n),
          π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) →
        boundaryLifting π →
        ∀ (hfin : ZeroVirtualDimensionFinite E)
          (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
            (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
            ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ),
          MatrixCoefficientStatement E A ω orientEval hfin R →
          ∀ (S : Type) [Ring S] (G : GradedRingStr S)
            (obj : X.cell 0 → GradedModule.{0, 0} S G)
            (carrierEquiv : ∀ v, (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v)),
            CountingDiagramStatement E A ω orientEval hfin R Γ S G obj carrierEquiv :=
  @ImplicitAtlas.Full.FA.CountingDiagram.countingDiagram
