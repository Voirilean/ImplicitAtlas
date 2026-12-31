import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocObsL
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocObsR

/-! The two bracketings of a triple product step have the same obstruction coordinates. -/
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

theorem as_val
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (v' : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (hv : ∀ m, HEq (v' (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)) (v m))
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₂ (FA.prodStratum (Dg c).X d₁ uA uB) uC))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T (FA.prodStratum (Dg c).X d₄ uA (FA.prodStratum (Dg c).X d₃ uB uC))) (hw : HEq w w') :
    HEq ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v) ⟨w, Finset.mem_univ _⟩)
      ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v') ⟨w', Finset.mem_univ _⟩) := by
  refine glue_heq (as_cases c d₁ d₂ d₃ d₄ uA uB uC w w' hw)
    (fun w => (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv (x0, v) ⟨w, Finset.mem_univ _⟩)
    (fun w' => (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv (x0, v') ⟨w', Finset.mem_univ _⟩)
    (fun u => ?_) (fun m => ?_)
  · rcases u with (a | b) | cc
    · exact (as_obsL_A c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
        x0 v a).trans (as_obsR_A c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
        J3 hIJ3 x0 v' a).symm
    · exact (as_obsL_B c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
        x0 v b).trans (as_obsR_B c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
        J3 hIJ3 x0 v' b).symm
    · exact (as_obsL_C c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
        x0 v cc).trans (as_obsR_C c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
        J3 hIJ3 x0 v' cc).symm
  · refine (as_obsL_new c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
      x0 v m (cast (as_seedL_obs c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
        J3 hIJ3 m) (v m)) (cast_heq _ _).symm).trans
      ((unit_heq (as_label c d₁ d₂ d₃ d₄ uA uB uC m) ?_).trans
      (as_obsR_new c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 x0 v'
        (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)
        (cast (as_seedR_obs c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3 _) (v' _)) (cast_heq _ _).symm).symm)
    exact (cast_heq _ _).trans ((hv m).symm.trans (cast_heq _ _).symm)

theorem as_obs
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (v' : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (hv : ∀ m, HEq (v' (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)) (v m)) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v'))
      ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
          hIJ3).obsEquiv (x0, v)) :=
  (obsvec_heq c T
    (prodStratum_mono (Dg c).X d₂ (prodStratum_mono (Dg c).X d₁ hA hB) hC)
    (prodStratum_mono (Dg c).X d₄ hA (prodStratum_mono (Dg c).X d₃ hB hC))
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC)
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv (x0, v))
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).obsEquiv (x0, v'))
    (as_val c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 x0 v v'
      hv)).symm

end Coord

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
