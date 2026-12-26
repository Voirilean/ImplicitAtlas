import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# Germs of sections around compact sets, and the sheaf of sections vanishing on a set

The three facts used about the coefficient inclusion `o_{X rel Y} → o_X` on compact
sets: it is injective, it is surjective on compact sets disjoint from a closed `Y`,
and germs can be manipulated through representatives over open neighbourhoods.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

variable {R X : Type} [CommRing R] [TopologicalSpace X]

section Germ
variable (G : HA.OpenModule R X)

/-- The germ around `K` of a section over an open set containing `K`. -/
def germ {K : Set X} (U : Opens X) (h : K ⊆ U.1) (b : G.obj U) : HA.aroundSections G K :=
  colimit.ι (HA.openAroundDiagram G K) (op ⟨U, h⟩) b

theorem germ_exists {K : Set X} (a : HA.aroundSections G K) :
    ∃ (U : Opens X) (h : K ⊆ U.1) (b : G.obj U), germ G U h b = a :=
  HA.Impl.AroundKernel.exists_rep G K a

theorem germ_eq_zero {K : Set X} (U : Opens X) (h : K ⊆ U.1) (b : G.obj U) :
    germ G U h b = 0 ↔
      ∃ (W : Opens X) (_ : K ⊆ W.1) (hW : W ≤ U), G.res U W hW b = 0 :=
  HA.Impl.AroundKernel.around_eq_zero_iff G K U h b

theorem germ_restrict {K : Set X} {U W : Opens X} (hU : K ⊆ U.1) (hW : K ⊆ W.1) (hWU : W ≤ U)
    (b : G.obj U) : germ G W hW (G.res U W hWU b) = germ G U hU b :=
  HA.Impl.AroundKernel.around_ι_res G K hU hW hWU b

theorem germ_zero {K : Set X} (U : Opens X) (h : K ⊆ U.1) : germ G U h 0 = 0 :=
  map_zero (colimit.ι (HA.openAroundDiagram G K) (op ⟨U, h⟩)).hom

theorem germ_res {S T : Set X} (h : T ⊆ S) (U : Opens X) (hU : S ⊆ U.1) (b : G.obj U) :
    HA.aroundRes G h (germ G U hU b) = germ G U (h.trans hU) b :=
  ConcreteCategory.congr_hom (HA.aroundRes_ι G h (op ⟨U, hU⟩)) b

theorem germ_map {G' : HA.OpenModule R X} (u : G.Hom G') {K : Set X} (U : Opens X)
    (h : K ⊆ U.1) (b : G.obj U) :
    HA.aroundStalkMap u K (germ G U h b) = germ G' U h (u.app (op U) b) :=
  ConcreteCategory.congr_hom (HA.aroundStalkMap_ι u K (op ⟨U, h⟩)) b

end Germ

variable (O : GA.OrientationSystem X R) (Y : Set X)

/-- The inclusion of sections vanishing on `Y` into all sections, around `K`. -/
theorem vanishing_injective (K : Set X) :
    Function.Injective
      (HA.aroundStalkMap (VA.coeffInclusion O (Set.empty_subset Y)) K) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U, hU, b, rfl⟩ := germ_exists (VA.vanishingOpen O Y) a
  rw [germ_map] at ha
  obtain ⟨W, hW, hWU, e⟩ := (germ_eq_zero _ _ _ _).mp ha
  rw [germ_eq_zero]
  refine ⟨W, hW, hWU, ?_⟩
  have e' := congrArg Subtype.val e
  refine Subtype.ext ?_
  exact e'

theorem vanishing_surjective (hY : IsClosed Y) (K : Set X) (h : Disjoint K Y) :
    Function.Surjective
      (HA.aroundStalkMap (VA.coeffInclusion O (Set.empty_subset Y)) K) := by
  intro a
  obtain ⟨U, hU, b, rfl⟩ := germ_exists (VA.vanishingOpen O ∅) a
  let W : Opens X := U ⊓ ⟨Yᶜ, hY.isOpen_compl⟩
  have hW : K ⊆ W.1 := fun x hx => ⟨hU hx, h.subset_compl_right hx⟩
  have hWU : W ≤ U := inf_le_left
  let b' := (VA.vanishingOpen O ∅).res U W hWU b
  have mem : b'.val ∈ VA.vanishingSubmodule O Y W := fun x hx hxY => absurd hxY hx.2
  refine ⟨germ (VA.vanishingOpen O Y) W hW ⟨b'.val, mem⟩, ?_⟩
  rw [germ_map, ← germ_restrict (VA.vanishingOpen O ∅) hU hW hWU b]
  exact congrArg (germ _ W hW) (Subtype.ext rfl)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
