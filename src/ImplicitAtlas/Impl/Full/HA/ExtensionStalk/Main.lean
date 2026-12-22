import Mathlib
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-! Pardon (4.4.2), A.1.2 and A.3.5: the open part of extension by zero. -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA.Impl.ExtensionStalk

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- A germ can always be represented inside a prescribed open neighbourhood. -/
private theorem rep_inside (F : OpenModule R X) (O : Opens X) {x : X} (hx : x ∈ O)
    (z : aroundSections F {x}) :
    ∃ (U : Opens X) (_ : U ≤ O) (hu : x ∈ U) (a : F.obj U), openGerm F U x hu a = z := by
  obtain ⟨V, hV, b, hb⟩ := AroundKernel.exists_rep F {x} z
  have h : x ∈ V ⊓ O := ⟨hV (Set.mem_singleton x), hx⟩
  exact ⟨V ⊓ O, inf_le_right, h, F.res V _ inf_le_left b,
    (openGerm_res F inf_le_left x h b).trans hb⟩

/-- Bijectivity on every subopen of O passes to the neighbourhood colimit at x. -/
private theorem local_bijective {G F : OpenModule R X} (φ : G.Hom F)
    (O : Opens X) {x : X} (hx : x ∈ O)
    (h : ∀ U : Opens X, U ≤ O → Function.Bijective ⇑(φ.app (op U))) :
    Function.Bijective ⇑(aroundStalkMap φ {x}) := by
  constructor
  · have hz : ∀ z : aroundSections G {x}, aroundStalkMap φ {x} z = 0 → z = 0 := by
      intro z he
      obtain ⟨U, hu, hxU, a, rfl⟩ := rep_inside G O hx z
      rw [openGerm_map] at he
      have hx' := Set.singleton_subset_iff.mpr (show x ∈ U.1 from hxU)
      obtain ⟨W, hw, hwu, e⟩ :=
        (AroundKernel.around_eq_zero_iff F {x} U hx' (φ.app (op U) a)).mp he
      have hwx : x ∈ W := hw (Set.mem_singleton x)
      have eq : G.res U W hwu a = 0 := by
        apply (h W (hwu.trans hu)).1
        rw [map_zero]
        exact (ConcreteCategory.congr_hom (φ.naturality (homOfLE hwu).op) a).trans e
      exact (openGerm_res G hwu x hwx a).symm.trans (by rw [eq, map_zero])
    intro a b e
    exact sub_eq_zero.mp (hz (a - b) (by rw [map_sub, e, sub_self]))
  · intro z
    obtain ⟨U, hu, hxU, t, rfl⟩ := rep_inside F O hx z
    obtain ⟨a, ha⟩ := (h U hu).2 t
    exact ⟨openGerm G U x hxU a, (openGerm_map φ U x hxU a).trans
      (congrArg (openGerm F U x hxU) ha)⟩

/-- The section criterion identifies the inverse on opens in the range:
pull back the section, since the exterior vanishing condition is empty. -/
theorem stalk_bijective {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j) {F : OpenModule R X}
    (_hF : OpenSheafCondition F)
    (φ : (extensionByZero j hj (inverseOpen j F)).Hom F)
    (hφ : ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U) (t : F.obj U),
        φ.app (op U) a = t ↔
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
            ∀ y ∈ U, y ∉ Set.range j →
              ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0))
    {x : X} (hx : x ∈ Set.range j) :
    Function.Bijective ⇑(aroundStalkMap φ {x}) :=
by
  apply local_bijective φ ⟨Set.range j, hj.isOpen_range⟩ hx
  intro U hu
  constructor
  · intro a b e
    apply Subtype.ext
    exact ((hφ U a _).mp e).1.symm.trans ((hφ U b _).mp rfl).1
  · intro t
    let s := inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t
    have hs : zeroNearOutside j (inverseOpen j F) U s :=
      fun _ hy hout => (hout (hu hy)).elim
    refine ⟨⟨s, hs⟩, (hφ U _ t).mpr ⟨rfl, ?_⟩⟩
    exact fun _ hy hout => (hout (hu hy)).elim

end ImplicitAtlas.Full.HA.Impl.ExtensionStalk
end
