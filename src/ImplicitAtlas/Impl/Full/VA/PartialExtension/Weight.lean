import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
Pardon, arXiv:1309.2370v6, Convention 4.0.1, Definition 4.2.6 and (4.2.13).

The group-order weight of a transition of a restricted atlas is the weight of the
corresponding transition of the full atlas, and right tensoring is linear.
-/

open CategoryTheory
open scoped TensorProduct DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA.PartialExtension

variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
  (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S]

omit [Fintype ι] [Fintype ↥S] in
theorem upSet_sdiff (J J' : Finset ↥S) :
    GA.upSet S (J \ J') = GA.upSet S J \ GA.upSet S J' := by
  ext b
  simp only [Finset.mem_sdiff, GA.mem_upSet]
  constructor
  · rintro ⟨h, hJ, hJ'⟩
    exact ⟨⟨h, hJ⟩, fun ⟨_, k⟩ => hJ' k⟩
  · rintro ⟨⟨h, hJ⟩, hn⟩
    exact ⟨h, hJ, fun k => hn ⟨h, k⟩⟩

omit [Fintype ι] [Fintype ↥S] in
theorem card_restrict (I : Finset ↥S) :
    Nat.card (GA.Gamma (L.restrict S) I) = Nat.card (GA.Gamma L (GA.upSet S I)) := by
  rw [gamma_card_product, gamma_card_product]
  unfold GA.upSet
  rw [Finset.prod_map]
  rfl

omit [DecidableEq ι] [Fintype ι] [Fintype ↥S] in
theorem units_restrict (h : GA.UnitsAt L R) : GA.UnitsAt (L.restrict S) R :=
  fun a => h a.val

omit [Fintype ι] [Fintype ↥S] in
/-- The weights of the restricted atlas and of the full atlas agree. -/
theorem weight_restrict (h : GA.UnitsAt L R) (h' : GA.UnitsAt (L.restrict S) R)
    (J J' : Finset ↥S) :
    transitionWeight (L.restrict S) R h' J J' =
      transitionWeight L R h (GA.upSet S J) (GA.upSet S J') := by
  apply (gamma_card_unit L R h (GA.upSet S J \ GA.upSet S J')).mul_right_cancel
  rw [transitionWeight_spec L R h, ← upSet_sdiff, ← card_restrict,
    transitionWeight_spec (L.restrict S) R h']

/-- Right tensoring commutes with scalar multiplication of the first map. -/
theorem tensorMap_smul_left {A A' B B' : HA.ComplexOf R} (w : R) (f : A ⟶ A') (g : B ⟶ B') :
    HA.tensorMap (w • f) g = w • HA.tensorMap f g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun a b => ?_
  change HA.tensorMapAux (w • f) g n (HA.tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b)) =
    w • HA.tensorMapAux f g n (HA.tensorIn A B n ij.1.1 ij.1.2 ij.2 (a ⊗ₜ[R] b))
  rw [HA.tensorMapAux_in, HA.tensorMapAux_in, ← map_smul, TensorProduct.smul_tmul']
  rfl

end ImplicitAtlas.Full.VA.PartialExtension
end
