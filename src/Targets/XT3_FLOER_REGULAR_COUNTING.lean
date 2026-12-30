import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.RegularCountingIso.Main

open ImplicitAtlas ImplicitAtlas.Full.FA
open scoped Classical

theorem verify_XT3_FLOER_REGULAR_COUNTING :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
      (Γ : GradedActionGroup H), (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
      Nonempty (X.cell 0) →
      ∀ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
        (∀ (n : ℕ) (ρ : ResolutionData E A ω R n),
          π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) →
        boundaryLifting π →
        ∀ (S : Type) [Ring S] (G : GradedRingStr S)
          (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
          (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
            (Htilde.obj v).carrier ≃ novikovSubmodule R
              (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
              (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
          (reg : ∀ (v : X.cell 0) (p : P.gen v),
            Set (degenerateFlowSpace E (degenerateSimplex X v)
              (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
          (orient : ∀ (v : X.cell 0) (p : P.gen v),
            degenerateFlowSpace E (degenerateSimplex X v)
              (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R)
          (hfin : ZeroVirtualDimensionFinite E)
          (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
            (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
            ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ),
          (∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
            ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
              (cDesc : DescentComparison π Htilde Hdiag),
              RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                Hprime reg orient) ∧
          (IsResolutionDiagram Htilde carrierEquiv →
            IsEverywhereRegular A.toCornerAtlas →
            MatrixCoefficientStatement E A ω orientEval hfin R →
            ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
            ∃ e : ∀ z : X.cell 0,
                (Hprime.obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z),
              IsCountingDiagram E ω orientEval hfin R Hprime e ∧
              ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                (cDesc : DescentComparison π Htilde Hdiag),
                RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                  Hprime reg orient) :=
  @ImplicitAtlas.Full.FA.RegularCountingIso.regularCounting
