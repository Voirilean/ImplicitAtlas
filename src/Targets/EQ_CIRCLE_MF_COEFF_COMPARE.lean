import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.CircleMFCoefficientCompare.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

noncomputable section

/-- Pardon §8.7.5 · 混合分解的系数与普通 MF 分解逐单形相同时，两张链图可比较 -/
theorem verify_EQ_CIRCLE_MF_COEFF_COMPARE :
  ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E E' : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H), E'.gen = E.gen →
  ∀ (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (A' : FA.EquivariantCornerAtlas E') (ω' : FA.CornerAtlas.EquivariantCoherentOrientation E' A')
    (C : CircleFlowStructure E A) (B : ClosedFlowPartition C)
    (R : Type) [CommRing R] (Γ : FA.GradedActionGroup H)
    (G : FA.GradedRingStr (FA.NovikovRing R Γ))
    (zz : MixedResolutionZigZag.{0,0} Z (FA.NovikovRing R Γ) G)
    (M : MFMixedNerveData (ω := ω) B R zz),
    (∀ v, IsMFNovikovCarrier E (zz.projB.app 0 v) (zz.diagB.obj v) (M.carrier v)) →
  ∀ (F : MFResolutionFaceData (E := E') (A := A') (ω := ω') (R := R))
    (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) (FA.NovikovRing R Γ) G)
    (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    (∀ v, IsMFNovikovCarrier E' (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v)
      (carrierEquiv v)) →
    IsMFResolutionDiagram Ht carrierEquiv →
  ∀ (T Y : FA.SemiBase.{0}) (j : FA.SemiMap T (mfResolutionSemiBase F))
    (f : FA.SemiMap Y T) (b : FA.SemiMap Y zz.ZtildeB),
    (∀ {n : ℕ} (v : Y.cell n),
      (j.app n (f.app n v)).toSemiMap = (M.cell (b.app n v)).toSemiMap ∧
      HEq (mfCoefficientAt (j.app n (f.app n v)) (FA.topStdSimplex n))
        (mfMixedCoefficientAt (M.mixed (b.app n v)) (FA.topStdSimplex n))) →
  ∀ (D : FA.DgNerveDiagram.{0,0,0} T (FA.NovikovRing R Γ) G)
    (DY : FA.DgNerveDiagram.{0,0,0} Y (FA.NovikovRing R Γ) G),
    (∀ v : T.cell 0, D.obj v = Ht.obj (j.app 0 v)) →
    (∀ {n : ℕ} (σ : T.cell n) (x : (D.obj (T.vertex σ)).carrier)
      (y : (Ht.obj ((mfResolutionSemiBase F).vertex (j.app n σ))).carrier),
      HEq x y → HEq ((D.map σ).toLinearMap x) ((Ht.map (j.app n σ)).toLinearMap y)) →
    (∀ v : Y.cell 0, DY.obj v = zz.diagB.obj (b.app 0 v)) →
    (∀ {n : ℕ} (σ : Y.cell n) (x : (DY.obj (Y.vertex σ)).carrier)
      (y : (zz.diagB.obj (zz.ZtildeB.vertex (b.app n σ))).carrier),
      HEq x y → HEq ((DY.map σ).toLinearMap x) ((zz.diagB.map (b.app n σ)).toLinearMap y)) →
    Nonempty (FA.DescentComparison f DY D.toH0Diagram) :=
  @ImplicitAtlas.Impl.Full.EQ.CircleMFCoefficientCompare.Main.proved

end
