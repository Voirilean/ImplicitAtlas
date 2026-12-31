import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocSeed
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ObsGen

/-! Obstruction coordinates of the left bracketing of a triple product step. -/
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
-- The lemmas below are declared with `def`: elaborating the same statements as `theorem`
-- takes minutes each, because they mention the composite product steps.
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

/-! #### Obstruction coordinates -/

section Coord
variable (x0 : ((obsSpace (closedA c.geom A₁ hA).lab).V ×
    (obsSpace (closedA c.geom B hB).lab).V) × (obsSpace (closedA c.geom C hC).lab).V)

def as_obsL_A
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (a : FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inl (FA.prodIdx c.subAtlas.index d₁ uA uB (Sum.inl a))),
          Finset.mem_univ _⟩)
      (x0.1.1 ⟨a, Finset.mem_univ _⟩) := by
  rw [obs_timesRight_comp]
  refine (pstep_obs_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _).trans ?_
  exact pstep_obs_inl (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) x0.1
    (fun m => v (Sum.inl m)) a

def as_obsL_B
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (b : FA.cornerIndex (Dg c) c.subAtlas.index B uB) :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inl (FA.prodIdx c.subAtlas.index d₁ uA uB (Sum.inr b))),
          Finset.mem_univ _⟩)
      (x0.1.2 ⟨b, Finset.mem_univ _⟩) := by
  rw [obs_timesRight_comp]
  refine (pstep_obs_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _).trans ?_
  exact pstep_obs_inr (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) x0.1
    (fun m => v (Sum.inl m)) b

def as_obsL_C
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (cc : FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inr cc), Finset.mem_univ _⟩)
      (x0.2 ⟨cc, Finset.mem_univ _⟩) := by
  rw [obs_timesRight_comp]
  exact pstep_obs_inr (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _

def as_obsL_new
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (m : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₁ uA uB)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC)))
    (f : GA.E (FA.CycleProduct.unitLabels (asLabL c d₁ d₂ uA uB uC m))
      (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨asAmbL c d₁ d₂ uA uB uC m, Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rw [obs_timesRight_comp]
  rcases m with m | m
  · have e0 := eq_of_heq hf
    subst e0
    refine (pstep_obs_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC
      (c.Y.mf T) (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
      (fun _ => rfl) _ _ _).trans ?_
    exact pstep_obs_new (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) x0.1
      (fun m => v (Sum.inl m)) m
  · have e0 := eq_of_heq hf
    subst e0
    exact pstep_obs_new (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
      (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

end Coord

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
