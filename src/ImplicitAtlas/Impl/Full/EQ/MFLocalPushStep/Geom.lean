import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.VA.PartialExtension.Weight

/-!
# Geometry and transition-weight identities for `EQ_MF_LOCAL_PUSH_STEP`

1. The obstruction projection intertwines `CellSteps.transStep.g` with `CellSteps.transObsStep.g`.
2. The transition weights at `U` and its image `U.map ⟨j, hj⟩` coincide.
-/

noncomputable section
open scoped Classical

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

private theorem deformCast_vec {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (Q : GA.Atlas X ι d) {I I' J J' : Finset ι} (hI : I = I') (hJ : J = J')
    (p : ↥(VA.deform Q I J)) :
    (CellSteps.deformCast Q hI hJ p).val.1 = p.val.1 := by
  subst hI hJ
  rfl

section FlowGeom

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : FA.AugmentedFlow.AugmentationData Ab R)
  {I : Type} (Y : MFSet I) {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t}
  (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)

/-- The obstruction projection intertwines `transStep.g` and `transObsStep.g`. -/
theorem geom_comm (U : Finset (FA.cornerIndex D Ab.index t u))
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a)
    (x : ↥(VA.deform (closedA geom t h) U U))
    (z : (c : CellSteps.NewIdx (Set.range (FA.restrIdx Ab.index r))) →
      ((CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr).seed c).obs.V) :
    VA.obstructionProj (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)
        ((CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr).g (x, z)) =
      (CellSteps.transObsStep geom h i l r Y).g
        (VA.obstructionProj (closedA geom t h) U U x, z) := by
  change (CellSteps.deformCast (closedA geom t (l.trans i)) _ _ _).val.1 = _
  rw [deformCast_vec]
  change VA.Adjoin.vec (Set.range (FA.restrIdx Ab.index r)) (closedA geom t (l.trans i)).lab
      (deformTo (restrMap geom t (l.trans i) r) U U _ _ _ _ x).val.1
      (CellSteps.newCLE (closedA geom t (l.trans i)).lab z) = _
  rw [deformTo_vec]
  rfl

include l in
/-- The vertex transition weights at `U` and `U.map ⟨j, hj⟩` are equal. -/
theorem weight_eq (U : Finset (FA.cornerIndex D Ab.index t u))
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a) :
    VA.transitionWeight (closedA geom t h).lab R (geom.units t u) U ∅ =
      VA.transitionWeight (closedA geom t i).lab R (geom.units t u') (U.map ⟨j, hj⟩) ∅ := by
  let φ := restrMap geom t (l.trans i) r
  let S : Set (FA.cornerIndex D Ab.index t u') := Set.range (FA.restrIdx Ab.index r)
  have hU : ∀ a, a ∈ U ↔ φ.idx a ∈ U.map φ.idx.toEmbedding := fun a => φ.mem_image U a
  have hE : ∀ a, a ∈ (∅ : Finset _) ↔ φ.idx a ∈ (∅ : Finset _) := by simp
  have h1 : VA.transitionWeight (closedA geom t h).lab R (geom.units t u) U ∅ =
      VA.transitionWeight ((closedA geom t (l.trans i)).restrict S
        (geom.restrValid t s u u' (l.trans i) r)).lab R
        (VA.PartialExtension.units_restrict (closedA geom t (l.trans i)).lab R S
          (geom.units t u'))
        (U.map φ.idx.toEmbedding) ∅ :=
    transitionWeight_transport φ R (geom.units t u)
      (VA.PartialExtension.units_restrict _ R S (geom.units t u'))
      U ∅ (U.map φ.idx.toEmbedding) ∅ hU hE
  have h2 := VA.PartialExtension.weight_restrict (closedA geom t (l.trans i)).lab R S
    (geom.units t u')
    (VA.PartialExtension.units_restrict (closedA geom t (l.trans i)).lab R S (geom.units t u'))
    (U.map φ.idx.toEmbedding) ∅
  have hUpU : GA.upSet S (U.map φ.idx.toEmbedding) = U.map ⟨j, hj⟩ :=
    CellSteps.upSet_idx φ j hj (fun a => (hjr a).symm) U
  have hUpE : GA.upSet S (∅ : Finset ↥S) = ∅ := by
    simp [GA.upSet]
  exact (h1.trans h2).trans (by rw [hUpU, hUpE]; rfl)

end FlowGeom

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
