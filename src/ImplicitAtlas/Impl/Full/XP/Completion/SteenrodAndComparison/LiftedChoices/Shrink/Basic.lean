import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.IdentificationChange.Basic

/-!
# Shrinking the atlas and the lifted virtual class

Pardon, Lemma 5.2.2, for the resolutions of (5.4.1)–(5.4.2). The inclusions of the deformation
spaces of a shrunken atlas induce a morphism of relative virtual cochains which commutes with the
obstruction projection. The obstruction trace is unique, and the degree zero identification of the
shrunken atlas is the composite of this morphism with the one of the original atlas, because both
satisfy the local formula for the restricted frames. The comparison theorem for virtual inputs
then applies with the identity on the obstruction coefficients.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Shrink

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- **Pardon Lemma 5.2.2** for the lifted virtual class. -/
theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), LiftedShrinkStatement A R h O := by
  intro R _ X _ _ _ ι _ _ d A h O _ _ Sh hv _ I I' hF
  refine ⟨rfl, fun W W' => ?_⟩
  refine Independence.proved.1 R A (A.shrink Sh hv) h h O I I' rfl (Set.Subset.refl _)
    (Shc.phi Sh hv R h) (𝟙 _) ?_ ?_ ?_ W W'
  · rw [Category.comp_id, Shc.push_phi]
    exact DR.homotopic_refl _
  · intro x
    rw [HomologicalComplex.homologyMap_id]
    exact DFunLike.congr_fun
      (trace_unique A.lab h I.trace I'.trace) x
  · intro K z
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
    · have hlo : GA.LocallyOrientable A :=
        Independence.PureAugment.orientable_of_over A R h
          (Independence.PureAugment.over_of_compatible A R O I.e I.compatible)
      have hlo' : GA.LocallyOrientable (A.shrink Sh hv) := Shr.locallyOrientable_shrink hlo
      have hj : HA.KArrow.comp (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) I.j = I'.j :=
        Shc.formula_unique (A.shrink Sh hv) R h O I'.u I'.e hlo' I'.compatible _ I'.j
          (Shc.formula_shrink Sh hv R h O I.u I'.u I.e I'.e hF I.j I.identifies.2)
          I'.identifies.2 I'.identifies.1
      have e : HA.alphaToCompactMap (VA.coeffInclusion O (Set.Subset.refl A.boundary)) =
          𝟙 (VA.orientationSections O A.boundary).diagram :=
        HA.alphaToCompactMap_id (VA.vanishingOpen O A.boundary)
      rw [e]
      have key : VA.zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) I.j) K =
          VA.zerothMap I'.j K := by rw [hj]
      rw [Shc.zerothMap_zeroKMap] at key
      exact congrArg (fun m => m.hom z) key

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Shrink
