import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocSeed
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ObsGen

/-! Obstruction coordinates of the right bracketing of a triple product step. -/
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

/-! #### Obstruction coordinates -/

section Coord
variable (x0 : ((obsSpace (closedA c.geom A₁ hA).lab).V ×
    (obsSpace (closedA c.geom B hB).lab).V) × (obsSpace (closedA c.geom C hC).lab).V)

theorem as_obsR_A
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (a : FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inl a), Finset.mem_univ _⟩)
      (x0.1.1 ⟨a, Finset.mem_univ _⟩) := by
  refine (heq_of_eq (congrFun (obs_assoc_timesLeft_comp _ _ _ _ _ _ x0 v) _)).trans ?_
  exact pstep_obs_inl (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T) I1 J1
    (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _ _

theorem as_obsR_two
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (w : FA.cornerIndex (Dg c) c.subAtlas.index T₂ (FA.prodStratum (Dg c).X d₃ uB uC)) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr w), Finset.mem_univ _⟩)
      ((k23 c d₃ sB uB hB sC uC hC I2 J2 hIJ2 I3 J3 hIJ3).obsEquiv
        ((x0.1.2, x0.2), fun m => v (Sum.inr (Sum.inl m))) ⟨w, Finset.mem_univ _⟩) := by
  refine (heq_of_eq (congrFun (obs_assoc_timesLeft_comp _ _ _ _ _ _ x0 v) _)).trans ?_
  exact pstep_obs_inr (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T) I1 J1
    (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _ _

theorem as_obsR_B
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (b : FA.cornerIndex (Dg c) c.subAtlas.index B uB) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr (FA.prodIdx c.subAtlas.index d₃ uB uC (Sum.inl b))),
          Finset.mem_univ _⟩)
      (x0.1.2 ⟨b, Finset.mem_univ _⟩) := by
  refine (as_obsR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
    x0 v _).trans ?_
  exact pstep_obs_inl (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (x0.1.2, x0.2)
    (fun m => v (Sum.inr (Sum.inl m))) b

theorem as_obsR_C
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (cc : FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr (FA.prodIdx c.subAtlas.index d₃ uB uC (Sum.inr cc))),
          Finset.mem_univ _⟩)
      (x0.2 ⟨cc, Finset.mem_univ _⟩) := by
  refine (as_obsR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
    x0 v _).trans ?_
  exact pstep_obs_inr (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (x0.1.2, x0.2)
    (fun m => v (Sum.inr (Sum.inl m))) cc

theorem as_obsR_new
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (m : Empty ⊕ (NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₃ uB uC)) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)))))
    (f : GA.E (FA.CycleProduct.unitLabels (asLabR c d₃ d₄ uA uB uC m))
      (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)
        ⟨asAmbR c d₃ d₄ uA uB uC m, Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rcases m with z | (m | m)
  · exact z.elim
  · have e0 := eq_of_heq hf
    subst e0
    refine (as_obsR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      x0 v m.1).trans ?_
    exact pstep_obs_new (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (x0.1.2, x0.2)
      (fun m => v (Sum.inr (Sum.inl m))) m
  · have e0 := eq_of_heq hf
    subst e0
    refine (heq_of_eq (congrFun (obs_assoc_timesLeft_comp _ _ _ _ _ _ x0 v) _)).trans ?_
    exact pstep_obs_new (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T)
      I1 J1 (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
      (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
      (fun _ => rfl) _ (fun m => v (Sum.inr (Sum.inr m))) m

end Coord

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
