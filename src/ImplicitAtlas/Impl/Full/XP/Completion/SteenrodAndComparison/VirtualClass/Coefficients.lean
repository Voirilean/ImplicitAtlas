import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

/-!
# Sections of the orientation sheaf vanishing on a closed set, and degree zero complexes

The germ-level facts behind the sequence `0 → j_! j^* o → o → i_* i^* o`, and elementwise
lemmas about complexes concentrated in degree zero.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Complexes concentrated in degree zero -/

section Single
variable {R : Type} [CommRing R]

abbrev sg : ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0

theorem sg_rep (A : ModuleCat.{0} R) (i : ℤ) (y : (sg.obj A).X i) :
    y = 0 ∨ ∃ (h : i = 0) (a : A),
      y = (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).inv a := by
  by_cases h : i = 0
  · refine Or.inr ⟨h, (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).hom y, ?_⟩
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  · left
    have h1 : 𝟙 ((sg.obj A).X i) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i h).eq_of_src _ _
    exact congrArg (fun f : (sg.obj A).X i ⟶ (sg.obj A).X i => f y) h1

theorem sg_hom_inv (A : ModuleCat.{0} R) (i : ℤ) (h : i = 0) (a : A) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).inv a) = a := by
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

theorem sg_map_inv {A B : ModuleCat.{0} R} (f : A ⟶ B) (i : ℤ) (h : i = 0) (a : A) :
    (sg.map f).f i ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).inv a) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i h).inv (f a) := by
  subst h
  rw [HomologicalComplex.single_map_f_self]
  simp only [ModuleCat.comp_apply]
  have e : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A 0 rfl).inv a) = a :=
    sg_hom_inv A 0 rfl a
  rw [e]
  rfl

theorem sg_injective {A B : ModuleCat.{0} R} (f : A ⟶ B) (hf : Function.Injective f) (i : ℤ) :
    Function.Injective ((sg.map f).f i) := by
  intro x y e
  have e' : (sg.map f).f i (x - y) = 0 := by rw [map_sub, e, sub_self]
  apply sub_eq_zero.mp
  rcases sg_rep A i (x - y) with h | ⟨h, a, ha⟩
  · exact h
  · rw [ha, sg_map_inv] at e'
    have hfa : f a = 0 := by
      rw [← sg_hom_inv B i h (f a), e', map_zero]
    have ha0 : a = 0 := hf (hfa.trans (map_zero f.hom).symm)
    rw [ha, ha0, map_zero]

theorem sg_exact {A B C : ModuleCat.{0} R} (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ b : B, g b = 0 → ∃ a : A, f a = b) (i : ℤ) (y : (sg.obj B).X i)
    (hy : (sg.map g).f i y = 0) : ∃ x, (sg.map f).f i x = y := by
  rcases sg_rep B i y with h0 | ⟨hi, b, hb⟩
  · exact ⟨0, by rw [h0, map_zero]⟩
  · rw [hb, sg_map_inv] at hy
    obtain ⟨a, ha⟩ := h b (by rw [← sg_hom_inv C i hi (g b), hy, map_zero])
    exact ⟨_, (sg_map_inv f i hi a).trans (by rw [ha, hb])⟩

theorem sg_zero {A : ModuleCat.{0} R} (h : ∀ a : A, a = 0) (i : ℤ) (y : (sg.obj A).X i) :
    y = 0 := by
  rcases sg_rep A i y with h' | ⟨hi, a, ha⟩
  · exact h'
  · rw [ha, h a, map_zero]

end Single

/-! ## Germs of the orientation sheaf -/

section Germ
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

theorem stalk_germ {M N : HA.OpenModule R X} (u : M.Hom N) (K : Set X) (U : Opens X)
    (h : K ⊆ U.1) (a : M.obj U) :
    HA.aroundStalkMap u K (DR.DualSheaf.germι M K U h a) =
      DR.DualSheaf.germι N K U h (u.app (op U) a) :=
  congrArg (fun f : M.obj U ⟶ HA.aroundSections N K => f a) (HA.aroundStalkMap_ι u K (op ⟨U, h⟩))

theorem res_germ (M : HA.OpenModule R X) {K L : Set X} (hKL : L ⊆ K) (U : Opens X)
    (h : K ⊆ U.1) (a : M.obj U) :
    HA.aroundRes M hKL (DR.DualSheaf.germι M K U h a) =
      DR.DualSheaf.germι M L U (hKL.trans h) a :=
  congrArg (fun f : M.obj U ⟶ HA.aroundSections M L => f a) (HA.aroundRes_ι M hKL (op ⟨U, h⟩))

variable (O : GA.OrientationSystem X R)

/-- Sections vanishing on `S` have no germs along subsets of `S`.  With `S = L = ∅` this says
that there is nothing on the empty set. -/
theorem vanishing_stalk_zero (S L : Set X) (hL : L ⊆ S)
    (z : HA.aroundSections (VA.vanishingOpen O S) L) : z = 0 := by
  obtain ⟨U, h, a, rfl⟩ := DR.DualSheaf.germ_exists _ _ z
  have hx : ∀ x : L, ∃ (W : Opens X) (_ : x.1 ∈ W) (hW : W ≤ U), O.openModule.res U W hW a.1 = 0 :=
    fun x => (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U x.1 (h x.2) a.1).mp
      (a.2 x.1 (h x.2) (hL x.2))
  choose W hxW hW h0 using hx
  have hV : (⨆ x, W x) ≤ U := iSup_le hW
  have hLV : L ⊆ ((⨆ x, W x : Opens X) : Set X) := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW _⟩
  have hz : O.openModule.res U (⨆ x, W x) hV a.1 = 0 := by
    refine XP.SheafImages.sheaf_zero O.openModule O.sheaf W (⨆ x, W x) (le_iSup W) le_rfl _
      fun x => ?_
    have e := congrArg (fun f : O.openModule.obj U ⟶ O.openModule.obj (W x) => f a.1)
      (O.openModule.res_comp U (⨆ x, W x) (W x) hV (le_iSup W x))
    exact e.trans (h0 x)
  have hz' : (VA.vanishingOpen O S).res U (⨆ x, W x) hV a = 0 := Subtype.ext hz
  have e := DR.DualSheaf.germι_res (VA.vanishingOpen O S) L hV hLV a
  rw [hz', map_zero] at e
  exact e.symm

theorem inclusion_stalk_injective {S S' : Set X} (hS : S' ⊆ S) (K : Set X) :
    Function.Injective (HA.aroundStalkMap (VA.coeffInclusion O hS) K) := by
  intro x y e
  have hz : HA.aroundStalkMap (VA.coeffInclusion O hS) K (x - y) = 0 := by
    rw [map_sub, e, sub_self]
  apply sub_eq_zero.mp
  generalize x - y = z at hz ⊢
  obtain ⟨U, h, a, rfl⟩ := DR.DualSheaf.germ_exists _ _ z
  rw [stalk_germ] at hz
  obtain ⟨V, i, hV, hz⟩ := DR.DualSheaf.germ_eq_zero _ _ _ _ _ hz
  have h1 := congrArg Subtype.val hz
  have ha : (VA.vanishingOpen O S).res U V i a = 0 := Subtype.ext h1
  have e' := DR.DualSheaf.germι_res (VA.vanishingOpen O S) K i hV a
  rw [ha, map_zero] at e'
  exact e'.symm

/-- Exactness of `j_! j^* o → o → i_* i^* o` on germs along an arbitrary set. -/
theorem inclusion_exact {B : Set X} (hB : IsClosed B) (K : Set X)
    (z : HA.aroundSections (VA.vanishingOpen O ∅) K)
    (hz : HA.aroundRes (VA.vanishingOpen O ∅) (Set.inter_subset_left : K ∩ B ⊆ K) z = 0) :
    ∃ w : HA.aroundSections (VA.vanishingOpen O B) K,
      HA.aroundStalkMap (VA.coeffInclusion O (Set.empty_subset B)) K w = z := by
  obtain ⟨U, h, a, rfl⟩ := DR.DualSheaf.germ_exists _ _ z
  rw [res_germ] at hz
  obtain ⟨V, i, hV, hz⟩ := DR.DualSheaf.germ_eq_zero _ _ _ _ _ hz
  let U' : Opens X := U ⊓ (V ⊔ ⟨Bᶜ, hB.isOpen_compl⟩)
  have hU' : K ⊆ (U' : Set X) := fun x hx => ⟨h hx, by
    by_cases hxB : x ∈ B
    · exact Or.inl (hV ⟨hx, hxB⟩)
    · exact Or.inr hxB⟩
  have hle : U' ≤ U := inf_le_left
  set b := (VA.vanishingOpen O ∅).res U U' hle a with hbdef
  have h0 : O.openModule.res U V i a.1 = 0 := congrArg Subtype.val hz
  have hb : b.1 ∈ VA.vanishingSubmodule O B U' := by
    intro x hx hxB
    have hxV : x ∈ V := by
      rcases hx.2 with h1 | h1
      · exact h1
      · exact absurd hxB h1
    refine (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U' x hx b.1).mpr
      ⟨U' ⊓ V, ⟨hx, hxV⟩, inf_le_left, ?_⟩
    have e1 := congrArg (fun f : O.openModule.obj U ⟶ O.openModule.obj (U' ⊓ V) => f a.1)
      (O.openModule.res_comp U U' (U' ⊓ V) hle inf_le_left)
    have e2 := congrArg (fun f : O.openModule.obj U ⟶ O.openModule.obj (U' ⊓ V) => f a.1)
      (O.openModule.res_comp U V (U' ⊓ V) i inf_le_right)
    refine e1.trans (e2.symm.trans ?_)
    change O.openModule.res V (U' ⊓ V) inf_le_right (O.openModule.res U V i a.1) = 0
    rw [h0, map_zero]
  refine ⟨DR.DualSheaf.germι (VA.vanishingOpen O B) K U' hU' ⟨b.1, hb⟩, ?_⟩
  rw [stalk_germ]
  exact DR.DualSheaf.germι_res (VA.vanishingOpen O ∅) K hle hU' a

end Germ

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
