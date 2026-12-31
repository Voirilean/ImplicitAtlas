import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocIdx

/-! Vectors, times and chart points of the two composite product steps of a triple. -/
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

/-! #### Vectors, times and chart points -/

section Point
variable (p : (↥(VA.deform (closedA c.geom A₁ hA) I1 J1) ×
    ↥(VA.deform (closedA c.geom B hB) I2 J2)) × ↥(VA.deform (closedA c.geom C hC) I3 J3))

def as_vecL
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.1 =
      (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).obsEquiv
        (((p.1.1.val.1, p.1.2.val.1), p.2.val.1), v) := by
  refine (pstep_g_vec (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun a => (k3 c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv ((a, p.2.val.1), fun m => v (Sum.inr m)))
    (pstep_g_vec (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) p.1
      (fun m => v (Sum.inl m)))

def as_vecR
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.1 =
      (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).obsEquiv
        (((p.1.1.val.1, p.1.2.val.1), p.2.val.1), v) := by
  refine (pstep_g_vec (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T)
    I1 J1 (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun b => (k1 c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv ((p.1.1.val.1, b), fun m => v (Sum.inr (Sum.inr m))))
    (pstep_g_vec (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (p.1.2, p.2)
      (fun m => v (Sum.inr (Sum.inl m))))

def as_timeL_A
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (a : FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inl (FA.prodIdx c.subAtlas.index d₁ uA uB (Sum.inl a)))) =
      p.1.1.val.2.1 a := by
  refine (pstep_g_time_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC
    (c.Y.mf T) (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _).trans ?_
  exact pstep_g_time_inl (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) p.1
    (fun m => v (Sum.inl m)) a

def as_timeL_B
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (b : FA.cornerIndex (Dg c) c.subAtlas.index B uB) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inl (FA.prodIdx c.subAtlas.index d₁ uA uB (Sum.inr b)))) =
      p.1.2.val.2.1 b := by
  refine (pstep_g_time_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC
    (c.Y.mf T) (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _).trans ?_
  exact pstep_g_time_inr (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) p.1
    (fun m => v (Sum.inl m)) b

def as_timeL_C
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (cc : FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.inr cc)) = p.2.val.2.1 cc :=
  pstep_g_time_inr (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _ _

def as_timeL_new
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (m) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1 (asAmbL c d₁ d₂ uA uB uC m) = 0 := by
  rcases m with m | m
  · refine (pstep_g_time_inl (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC
      (c.Y.mf T) (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
      (fun _ => rfl) _ _ _).trans ?_
    exact pstep_g_time_new (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) p.1
      (fun m => v (Sum.inl m)) m
  · exact pstep_g_time_new (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC
      (c.Y.mf T) (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

def as_timeR_A
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (a : FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inl a)) = p.1.1.val.2.1 a :=
  pstep_g_time_inl (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T) I1 J1
    (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _ _

def as_timeR_two
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (w : FA.cornerIndex (Dg c) c.subAtlas.index T₂ (FA.prodStratum (Dg c).X d₃ uB uC)) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr w)) =
      ((k23 c d₃ sB uB hB sC uC hC I2 J2 hIJ2 I3 J3 hIJ3).g
        ((p.1.2, p.2), fun m => v (Sum.inr (Sum.inl m)))).val.2.1 w :=
  pstep_g_time_inr (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T) I1 J1
    (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _ _

def as_timeR_B
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (b : FA.cornerIndex (Dg c) c.subAtlas.index B uB) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr (FA.prodIdx c.subAtlas.index d₃ uB uC (Sum.inl b)))) =
      p.1.2.val.2.1 b := by
  refine (as_timeR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
    p v _).trans ?_
  exact pstep_g_time_inl (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (p.1.2, p.2)
    (fun m => v (Sum.inr (Sum.inl m))) b

def as_timeR_C
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (cc : FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC) (Sum.inr (FA.prodIdx c.subAtlas.index d₃ uB uC (Sum.inr cc)))) =
      p.2.val.2.1 cc := by
  refine (as_timeR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
    p v _).trans ?_
  exact pstep_g_time_inr (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (p.1.2, p.2)
    (fun m => v (Sum.inr (Sum.inl m))) cc

def as_timeR_new
    (v : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) (m) :
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1 (asAmbR c d₃ d₄ uA uB uC m) = 0 := by
  rcases m with z | (m | m)
  · exact z.elim
  · refine (as_timeR_two c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      p v m.1).trans ?_
    exact pstep_g_time_new (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (p.1.2, p.2)
      (fun m => v (Sum.inr (Sum.inl m))) m
  · exact pstep_g_time_new (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T)
      I1 J1 (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
      (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
      (fun _ => rfl) _ (fun m => v (Sum.inr (Sum.inr m))) m

def as_time_old
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (v' : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (u : (FA.cornerIndex (Dg c) c.subAtlas.index A₁ uA ⊕ FA.cornerIndex (Dg c) c.subAtlas.index B uB) ⊕ FA.cornerIndex (Dg c) c.subAtlas.index C uC) :
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC (Sum.map (FA.prodIdx c.subAtlas.index d₁ uA uB) id u)) =
      ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v')).val.2.1
        (FA.prodIdx c.subAtlas.index d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC)
          (Sum.map id (FA.prodIdx c.subAtlas.index d₃ uB uC) (Equiv.sumAssoc _ _ _ u))) := by
  rcases u with (a | b) | cc
  · exact (as_timeL_A c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      p v a).trans (as_timeR_A c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3 p v' a).symm
  · exact (as_timeL_B c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      p v b).trans (as_timeR_B c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3 p v' b).symm
  · exact (as_timeL_C c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      p v cc).trans (as_timeR_C c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3 p v' cc).symm

def as_chart
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (v' : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V) :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)).val.2.2.val
      ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v')).val.2.2.val := by
  refine (pstep_g_chart (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC (c.Y.mf T)
    (pfin c d₁ uA uB I1 I2) (pfin c d₁ uA uB J1 J2) I3 J3
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) hIJ3 _
    (CellSteps.prodIdx_injective (c.productInput d₂) (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (fun _ => rfl) _ _).trans ?_
  refine (ProdNatural.prod_congr c.geom d₂ ?h1 rfl
    (pstep_g_chart (c.productInput d₁) hA hB (c.Y.mf T₁) I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d₁) hA hB) (fun _ => rfl) p.1
      (fun m => v (Sum.inl m))) HEq.rfl).trans ?_
  case h1 =>
    refine Finset.ext fun w => ?_
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
    refine exists_congr fun u => and_congr ?_ Iff.rfl
    rcases u with a | b <;> simp [VA.productIndex]
  refine (c.geom.ident.prod_assoc d₁ d₂ d₃ d₄ uA uB uC J1 J2 J3 _ _ _).trans ?_
  refine HEq.symm ?_
  refine (pstep_g_chart (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC) (c.Y.mf T)
    I1 J1 (pfin c d₃ uB uC I2 I3) (pfin c d₃ uB uC J2 J3) hIJ1
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ2 hIJ3)) _
    (CellSteps.prodIdx_injective (c.productInput d₄) hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (fun _ => rfl) _ _).trans ?_
  refine ProdNatural.prod_congr c.geom d₄ rfl ?h2 HEq.rfl
    (pstep_g_chart (c.productInput d₃) hB hC (c.Y.mf T₂) I2 J2 I3 J3 hIJ2 hIJ3 _
      (CellSteps.prodIdx_injective (c.productInput d₃) hB hC) (fun _ => rfl) (p.1.2, p.2)
      (fun m => v' (Sum.inr (Sum.inl m))))
  case h2 =>
    refine Finset.ext fun w => ?_
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
    refine exists_congr fun u => and_congr ?_ Iff.rfl
    rcases u with a | b <;> simp [VA.productIndex]

end Point

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
