import ImplicitAtlas.Specs.Full.HF.AugmentedMFResolution
import ImplicitAtlas.Impl.Full.HF.MFResolutionDescent.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.HF

theorem verify_HF_MF_RESOLUTION_DESCENT :
  (∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    (π : FA.SemiMap (mfResolutionSemiBase F) Z.toSemiBase),
    (∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) →
    FA.boundaryLifting π →
    FA.DegenerateDiagonalRegular E A ω →
    ∀ (S : Type) [Ring S] (G : FA.GradedRingStr S)
      (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) S G)
      (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
        (Ht.obj v).carrier ≃ FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
      IsMFResolutionDiagram Ht carrierEquiv →
      ∀ (e : (mfResolutionSemiBase F).cell 1)
        (h : (mfResolutionSemiBase F).vertex e = (mfResolutionSemiBase F).lastVertex e),
        FA.IsDegenerate Z (π.app 1 e) →
        FA.DgModule.ChainHomotopic
          ((FA.DgModule.ChainMap.cast (congrArg Ht.vertexDg h.symm)).comp (Ht.edgeChainMap e))
          (FA.DgModule.ChainMap.id (Ht.vertexDg ((mfResolutionSemiBase F).vertex e)))) ∧
  (∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ)),
    HF08MFDescentStatement E A ω Γ G) :=
  @ImplicitAtlas.Full.HF.MFResolutionDescent.proved
