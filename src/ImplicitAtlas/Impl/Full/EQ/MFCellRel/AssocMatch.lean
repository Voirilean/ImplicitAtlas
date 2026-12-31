import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocObs
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocPoint

/-! Pardon, arXiv:1309.2370v6, §7.3: the two composite product steps of a triple match. -/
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

section Point
variable (p : (↥(VA.deform (closedA c.geom A₁ hA) I1 J1) ×
    ↥(VA.deform (closedA c.geom B hB) I2 J2)) × ↥(VA.deform (closedA c.geom C hC) I3 J3))

theorem as_g
    (v : (m : _) → ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (v' : (m : _) → ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
      hIJ3).seed m).obs.V)
    (hv : ∀ m, HEq (v' (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)) (v m)) :
    HEq ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v'))
      ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g
        (p, v)) :=
  (deform_heq c.geom T _ _
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ sA sB sC)
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄ uA uB uC)
    (as_finset c d₁ d₂ d₃ d₄ uA uB uC I1 I2 I3)
    (as_finset c d₁ d₂ d₃ d₄ uA uB uC J1 J2 J3)
    ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g (p, v))
    ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3).g (p, v'))
    (fun w w' hw =>
      (heq_of_eq (congrFun
        (as_vecL c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 p v)
        _)).trans
        ((as_val c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3
          ((p.1.1.val.1, p.1.2.val.1), p.2.val.1) v v' hv w w' hw).trans
          (heq_of_eq (congrFun
            (as_vecR c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 p v')
            _)).symm))
    (fun w w' hw => eq_of_heq (glue_heq (as_cases c d₁ d₂ d₃ d₄ uA uB uC w w' hw)
      (fun w => ((alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
        hIJ3).g (p, v)).val.2.1 w)
      (fun w' => ((arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3
        hIJ3).g (p, v')).val.2.1 w')
      (fun u => heq_of_eq (as_time_old c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2
        J2 hIJ2 I3 J3 hIJ3 p v v' u))
      (fun m => heq_of_eq ((as_timeL_new c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2
        hIJ2 I3 J3 hIJ3 p v m).trans (as_timeR_new c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1
          hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 p v' (asSigma c d₁ d₂ d₃ d₄ uA uB uC m)).symm))))
    (as_chart c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3 p v
      v')).symm

end Point

theorem as_hmatching :
    HMatching (alpath c d₁ d₂ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)
      (arpath c d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3 J3 hIJ3)
      (asSigma c d₁ d₂ d₃ d₄ uA uB uC) := by
  refine ⟨?_, ?_, as_seed c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
      J3 hIJ3,
    fun p v v' hv => as_g c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2 I3
      J3 hIJ3 p v v' hv,
    fun x0 v v' hv => as_obs c d₁ d₂ d₃ d₄ sA uA hA sB uB hB sC uC hC I1 J1 hIJ1 I2 J2 hIJ2
      I3 J3 hIJ3 x0 v v' hv⟩
  · rfl
  · refine Function.Embedding.ext fun a => ?_
    obtain ⟨p | cc, rfl⟩ := toLex.surjective a
    · obtain ⟨a | b, rfl⟩ := toLex.surjective p <;> rfl
    · rfl

end Assoc

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
