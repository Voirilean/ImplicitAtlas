import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocIdx

/-! Seeds and labels of the two composite product steps of a triple. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace (timesRight timesLeft)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc (assocData)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)



section Assoc
variable {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
  (d₄ : FA.ProdDatum T A₁ T₂)
  (sA uA : (Dg c).X.Strata A₁) (hA : sA ≤ uA) (sB uB : (Dg c).X.Strata B) (hB : sB ≤ uB)
  (sC uC : (Dg c).X.Strata C) (hC : sC ≤ uC)
  (I1 J1 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA)) (hIJ1 : I1 ≤ J1)
  (I2 J2 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index B uB)) (hIJ2 : I2 ≤ J2)
  (I3 J3 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index C uC)) (hIJ3 : I3 ≤ J3)

variable [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index A₁)] [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index B)] [LinearOrder (implicitAtlasIndex (Dg c) c.subAtlas.index C)]

/-! #### Seeds and labels -/

theorem as_seedL (m) :
    (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed m =
      seedS c T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC) (asAmbL c d₁ d₂ uA uB uC m) := by
  rcases m with m | m
  · change Seed.ofVector R
        (chainProdIdx (Dg c) c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC
          (toLex (Sum.inl (chainIdx (Dg c) c.subAtlas.index m.1))))
      (FA.labelAt (c.subAtlas.atlas T₁ (FA.prodStratum (Dg c).X d₁ uA uB)).atlas.lab m.1)
      (c.geom.seedAt T₁ (FA.prodStratum (Dg c).X d₁ uA uB) m.1) = _
    exact ofVector_congr (chainProd_chainIdx_inl c.subAtlas d₂ m.1)
      ((ProdNatural.leftSeeds c.geom d₂ _ uC).2.1 m.1).symm
      ((ProdNatural.leftSeeds c.geom d₂ _ uC).2.2 m.1).symm
  · rfl

theorem as_seedR (m) :
    (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed m =
      seedS c T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)) (asAmbR c d₃ d₄ uA uB uC m) := by
  rcases m with z | (m | m)
  · exact z.elim
  · change Seed.ofVector R
        (chainProdIdx (Dg c) c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)
          (toLex (Sum.inr (chainIdx (Dg c) c.subAtlas.index m.1))))
      (FA.labelAt (c.subAtlas.atlas T₂ (FA.prodStratum (Dg c).X d₃ uB uC)).atlas.lab m.1)
      (c.geom.seedAt T₂ (FA.prodStratum (Dg c).X d₃ uB uC) m.1) = _
    exact ofVector_congr (chainProd_chainIdx_inr c.subAtlas d₄ m.1)
      ((ProdNatural.rightSeeds c.geom d₄ uA _).2.1 m.1).symm
      ((ProdNatural.rightSeeds c.geom d₄ uA _).2.2 m.1).symm
  · rfl

theorem as_seed (m) :
    (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed
        (asSigma c d₁ d₂ d₃ d₄ uA uB uC m) =
      (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed m := by
  rw [as_seedL, as_seedR]
  exact (seedS_congr c T
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC) _ _
    (as_amb_heq c d₁ d₂ d₃ d₄ uA uB uC m)).symm

/-- The labels of the new indices of the left bracketing. -/
def asLabL : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₁ uA uB)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)) → FA.IndexLabel :=
  Sum.elim
    (fun m => FA.labelAt (c.subAtlas.atlas T₁ (FA.prodStratum (Dg c).X d₁ uA uB)).atlas.lab m.1)
    (fun m => FA.labelAt (c.subAtlas.atlas T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)).atlas.lab m.1)

/-- The labels of the new indices of the right bracketing. -/
def asLabR : Empty ⊕ (NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₃ uB uC)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)))) → FA.IndexLabel :=
  Sum.elim (fun z => z.elim)
    (Sum.elim
      (fun m => FA.labelAt (c.subAtlas.atlas T₂ (FA.prodStratum (Dg c).X d₃ uB uC)).atlas.lab m.1)
      (fun m => FA.labelAt (c.subAtlas.atlas T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC))).atlas.lab m.1))

theorem asLabL_eq (m) :
    asLabL c d₁ d₂ uA uB uC m = FA.labelAt
      (c.subAtlas.atlas T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)).atlas.lab
      (asAmbL c d₁ d₂ uA uB uC m) := by
  rcases m with m | m
  · exact ((ProdNatural.leftSeeds c.geom d₂ _ uC).2.1 m.1).symm
  · rfl

theorem asLabR_eq (m) :
    asLabR c d₃ d₄ uA uB uC m = FA.labelAt
      (c.subAtlas.atlas T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC))).atlas.lab
      (asAmbR c d₃ d₄ uA uB uC m) := by
  rcases m with z | (m | m)
  · exact z.elim
  · exact ((ProdNatural.rightSeeds c.geom d₄ uA _).2.1 m.1).symm
  · rfl

theorem as_label (m) :
    asLabL c d₁ d₂ uA uB uC m =
      asLabR c d₃ d₄ uA uB uC (asSigma c d₁ d₂ d₃ d₄ uA uB uC m) :=
  (asLabL_eq c d₁ d₂ uA uB uC m).trans ((lab_congr c T
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC) _ _
    (as_amb_heq c d₁ d₂ d₃ d₄ uA uB uC m)).trans (asLabR_eq c d₃ d₄ uA uB uC _).symm)

theorem as_seedL_obs (m) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed
        m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (asLabL c d₁ d₂ uA uB uC m))
        (Finset.univ : Finset Unit) := by
  rcases m with m | m <;> rfl

theorem as_seedR_obs (m) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).seed
        m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (asLabR c d₃ d₄ uA uB uC m))
        (Finset.univ : Finset Unit) := by
  rcases m with z | (m | m)
  · exact z.elim
  · rfl
  · rfl

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
