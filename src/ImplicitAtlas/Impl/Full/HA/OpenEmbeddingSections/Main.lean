import Mathlib
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# Inverse image of a sheaf along an open embedding (VO02DOP-D)

Let `j : Y → X` be an open embedding, `F` a sheaf of `R`-modules on `X` and `W ⊆ Y` open.
The canonical map `inverseOpenSection j F W ⟨j '' W, _⟩ : F.obj (j '' W) → (inverseOpen j F).obj W`
is bijective: sections of the inverse image over `W` are exactly the sections of `F` over the
image `j(W)` (Pardon A.3.5(i); Hartshorne II, Exercise 1.19).

## Proof
`inverseOpenSection` is the composite of `toAround W : F.obj (jW) → aroundSections F (j '' W.1)`
(bijective because `j '' W` is open, so `jW` is the least neighbourhood of `j '' W.1`) and
`(toInverseOpen j F).app W`, which sends a colimit element to its family of germs.
Injectivity: a section whose germs all vanish is locally zero on a cover of `jW`
(`openGerm_eq_zero_iff`, `around_eq_zero_iff`), hence zero by the sheaf condition.
Surjectivity: local representatives live on opens `jO (V_w ⊓ W)` covering `jW`; compatibility
follows from injectivity on `jO (V_w ⊓ W ⊓ (V_w' ⊓ W))`, and the glued section has the
prescribed germs.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections

open ImplicitAtlas.Full.HA.Impl.StalkKernel ImplicitAtlas.Full.HA.Impl.AroundKernel

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j)

/-- Membership in an intersection of opens. -/
theorem opens_mem_inf {A B : Opens Y} {y : Y} (hy : y ∈ A) (hyB : y ∈ B) : y ∈ A ⊓ B :=
  (Set.mem_inter_iff y ↑A ↑B).mpr ⟨hy, hyB⟩

theorem opens_mem_inf_left {A B : Opens Y} {y : Y} (hy : y ∈ A ⊓ B) : y ∈ A :=
  ((Set.mem_inter_iff y ↑A ↑B).mp hy).1

theorem opens_mem_inf_right {A B : Opens Y} {y : Y} (hy : y ∈ A ⊓ B) : y ∈ B :=
  ((Set.mem_inter_iff y ↑A ↑B).mp hy).2

/-- Gluing for a sheaf on an open set covered by a family of open subsets, with compatibility
tested on arbitrary opens `Q a b` between `V a ⊓ V b` and `V a ⊓ V b`'s overlords. -/
theorem glue_of_cover {E : OpenModule R X} (hE : OpenSheafCondition E) {A : Type}
    (U : Opens X) (V : A → Opens X) (hV : ∀ a, V a ≤ U)
    (hcov : ∀ x ∈ U.1, ∃ a, x ∈ V a) (s : ∀ a, E.obj (V a))
    (Q : A → A → Opens X) (hQa : ∀ a b, Q a b ≤ V a) (hQb : ∀ a b, Q a b ≤ V b)
    (hQ : ∀ a b, V a ⊓ V b ≤ Q a b)
    (compat : ∀ a b, E.res (V a) (Q a b) (hQa a b) (s a) = E.res (V b) (Q a b) (hQb a b) (s b)) :
    ∃! t : E.obj U, ∀ a, E.res U (V a) (hV a) t = s a := by
  have compat' : ∀ a b, E.res (V a) (V a ⊓ V b) inf_le_left (s a) =
      E.res (V b) (V a ⊓ V b) inf_le_right (s b) := by
    intro a b
    have e1 := ConcreteCategory.congr_hom
      (E.res_comp (V a) (Q a b) (V a ⊓ V b) (hQa a b) (hQ a b)) (s a)
    have e2 := ConcreteCategory.congr_hom
      (E.res_comp (V b) (Q a b) (V a ⊓ V b) (hQb a b) (hQ a b)) (s b)
    exact (e1.symm.trans (congrArg (⇑(E.res (Q a b) (V a ⊓ V b) (hQ a b))) (compat a b))).trans e2
  have hcov' : (⨆ a, V a) = U := by
    refine le_antisymm (iSup_le hV) ?_
    intro x hx
    obtain ⟨a, ha⟩ := hcov x hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  subst hcov'
  exact hE A V s compat'

/-- The image of an open subset of `Y` as an open subset of `X`. -/
def jO (V : Opens Y) : Opens X := ⟨j '' V.1, hj.isOpenMap V.1 V.2⟩

theorem jO_mono {V' V : Opens Y} (h : V' ≤ V) : jO hj V' ≤ jO hj V :=
  Set.image_mono (show V'.1 ⊆ V.1 from h)

theorem jO_inf (V' V : Opens Y) : jO hj V' ⊓ jO hj V = jO hj (V' ⊓ V) := by
  refine le_antisymm ?_ (le_inf (jO_mono hj inf_le_left) (jO_mono hj inf_le_right))
  intro x hx
  obtain ⟨hx1, hx2⟩ := (Set.mem_inter_iff x _ _).mp hx
  obtain ⟨a, ha, rfl⟩ := (Set.mem_image (⇑j) _ _).mp hx1
  obtain ⟨b, hb, hbEq⟩ := (Set.mem_image (⇑j) _ _).mp hx2
  have hab : a = b := hj.injective hbEq.symm
  subst hab
  exact (Set.mem_image (⇑j) _ _).mpr ⟨a, opens_mem_inf ha hb, rfl⟩

/-- Sections on the image open, viewed in the neighbourhood colimit. -/
def toAround (F : OpenModule R X) (V : Opens Y) : F.obj (jO hj V) ⟶ aroundSections F (j '' V.1) :=
  colimit.ι (openAroundDiagram F (j '' V.1)) (op ⟨jO hj V, subset_rfl⟩)

/-- The cocone given by restriction to the image open. -/
def imageCocone (F : OpenModule R X) (V : Opens Y) : Cocone (openAroundDiagram F (j '' V.1)) where
  pt := F.obj (jO hj V)
  ι :=
    { app := fun U => F.res U.unop.1 (jO hj V) U.unop.2
      naturality := by
        intro U U' i
        show F.res U.unop.1 U'.unop.1 (leOfHom i.unop) ≫ F.res U'.unop.1 (jO hj V) U'.unop.2 =
          F.res U.unop.1 (jO hj V) U.unop.2 ≫ 𝟙 _
        rw [Category.comp_id]
        exact F.res_comp U.unop.1 U'.unop.1 (jO hj V) (leOfHom i.unop) U'.unop.2 }

/-- Restriction of a representative to the image open. -/
def fromAround (F : OpenModule R X) (V : Opens Y) : aroundSections F (j '' V.1) ⟶ F.obj (jO hj V) :=
  colimit.desc (openAroundDiagram F (j '' V.1)) (imageCocone hj F V)

theorem fromAround_toAround (F : OpenModule R X) (V : Opens Y) (b : F.obj (jO hj V)) :
    fromAround hj F V (toAround hj F V b) = b := by
  have h := ConcreteCategory.congr_hom
    (@colimit.ι_desc _ _ _ _ (openAroundDiagram F (j '' V.1)) _ (imageCocone hj F V)
      (op ⟨jO hj V, subset_rfl⟩)) b
  have h' : F.res (jO hj V) (jO hj V) subset_rfl b = b :=
    ConcreteCategory.congr_hom (F.res_id (jO hj V)) b
  exact h.trans h'

theorem toAround_restrict (F : OpenModule R X) {V' : Opens Y} (U : Opens X)
    (hU : j '' V'.1 ⊆ U.1) (b : F.obj U) :
    toAround hj F V' (F.res U (jO hj V') hU b) =
      colimit.ι (openAroundDiagram F (j '' V'.1)) (op ⟨U, hU⟩) b :=
  around_ι_res F (j '' V'.1) hU subset_rfl hU b

theorem toAround_fromAround (F : OpenModule R X) (V : Opens Y) (a : aroundSections F (j '' V.1)) :
    toAround hj F V (fromAround hj F V a) = a := by
  obtain ⟨U, hU, b, hb⟩ := exists_rep F (j '' V.1) a
  have h1 : fromAround hj F V (colimit.ι (openAroundDiagram F (j '' V.1)) (op ⟨U, hU⟩) b) =
      F.res U (jO hj V) hU b :=
    ConcreteCategory.congr_hom
      (@colimit.ι_desc _ _ _ _ (openAroundDiagram F (j '' V.1)) _ (imageCocone hj F V)
        (op ⟨U, hU⟩)) b
  rw [← hb, h1]
  exact toAround_restrict hj F U hU b

theorem aroundRes_toAround (F : OpenModule R X) {V' V : Opens Y} (hV' : V' ≤ V)
    (b : F.obj (jO hj V)) :
    aroundRes F (Set.image_mono (show V'.1 ⊆ V.1 from hV')) (toAround hj F V b) =
      colimit.ι (openAroundDiagram F (j '' V'.1))
        (op ⟨jO hj V, Set.image_mono (show V'.1 ⊆ V.1 from hV')⟩) b :=
  ConcreteCategory.congr_hom
    (aroundRes_ι F (Set.image_mono (show V'.1 ⊆ V.1 from hV')) (op ⟨jO hj V, subset_rfl⟩)) b

/-- Restriction inside the raw inverse image is restriction of the representative. -/
theorem raw_res_toAround (F : OpenModule R X) {V' V : Opens Y} (hV' : V' ≤ V)
    (b : F.obj (jO hj V)) :
    (rawInverseOpen j F).res V V' hV' (toAround hj F V b) =
      toAround hj F V' (F.res (jO hj V) (jO hj V') (jO_mono hj hV') b) := by
  have h := around_ι_res F (j '' V'.1) (Set.image_mono (show V'.1 ⊆ V.1 from hV')) subset_rfl
    (jO_mono hj hV') b
  have h' := aroundRes_toAround hj F hV' b
  rw [← h] at h'
  exact h'

/-- Germs of a section and of its restriction to a smaller image open agree. -/
theorem germ_restrict (F : OpenModule R X) {V' Q : Opens Y} (hQ : Q ≤ V') (t : F.obj (jO hj V'))
    (c : F.obj (jO hj Q)) (hc : F.res (jO hj V') (jO hj Q) (jO_mono hj hQ) t = c) (y : Q) :
    openGerm (rawInverseOpen j F) V' y.val (hQ y.property) (toAround hj F V' t) =
      openGerm (rawInverseOpen j F) Q y.val y.property (toAround hj F Q c) := by
  have h1 : openGerm (rawInverseOpen j F) Q y.val y.property
      ((rawInverseOpen j F).res V' Q hQ (toAround hj F V' t)) =
      openGerm (rawInverseOpen j F) V' y.val (hQ y.property) (toAround hj F V' t) :=
    openGerm_res (rawInverseOpen j F) hQ y.val y.property (toAround hj F V' t)
  rw [← h1, raw_res_toAround hj F hQ t, hc]

theorem sectionMap_eq_zero (F : OpenModule R X) (hF : OpenSheafCondition F) (V : Opens Y)
    (b : F.obj (jO hj V)) (h : inverseOpenSection j F V (jO hj V) subset_rfl b = 0) : b = 0 := by
  have hgerm : ∀ y : V,
      openGerm (rawInverseOpen j F) V y.val y.property (toAround hj F V b) = 0 := by
    intro y
    have h3 : (germFamilyMap (rawInverseOpen j F) V (toAround hj F V b) :
        germSections (rawInverseOpen j F) V) = 0 := h
    exact congrFun (congrArg Subtype.val h3) y
  have h2 : ∀ y : V, ∃ (V' : Opens Y) (U : Opens X), y.val ∈ V' ∧ V' ≤ V ∧ j '' V'.1 ⊆ U.1 ∧
      ∃ hU : U ≤ jO hj V, F.res (jO hj V) U hU b = 0 := by
    intro y
    obtain ⟨V', hyV', hV'le, hz⟩ :=
      (openGerm_eq_zero_iff (rawInverseOpen j F) V y.val y.property (toAround hj F V b)).mp
        (hgerm y)
    have hz' : colimit.ι (openAroundDiagram F (j '' V'.1))
        (op ⟨jO hj V, Set.image_mono (show V'.1 ⊆ V.1 from hV'le)⟩) b = 0 := by
      rw [← aroundRes_toAround hj F hV'le b]
      exact hz
    obtain ⟨U, hU1, hU2, hU3⟩ :=
      (around_eq_zero_iff F (j '' V'.1) (jO hj V) (Set.image_mono (show V'.1 ⊆ V.1 from hV'le)) b).mp hz'
    exact ⟨V', U, hyV', hV'le, hU1, hU2, hU3⟩
  choose V' U hyV' hV'le hU1 hU2 hU3 using h2
  have hcov : ∀ x ∈ (jO hj V).1, ∃ y : V, x ∈ U y := by
    intro x hx
    obtain ⟨y0, hy0, hyx⟩ := (Set.mem_image (⇑j) _ _).mp hx
    refine ⟨⟨y0, hy0⟩, ?_⟩
    rw [← hyx]
    exact hU1 ⟨y0, hy0⟩ (Set.mem_image_of_mem _ (hyV' ⟨y0, hy0⟩))
  obtain ⟨t, -, htu⟩ := glue_of_cover hF (jO hj V) U hU2 hcov (fun _ => 0)
    (fun a b => U a ⊓ U b) (fun _ _ => inf_le_left) (fun _ _ => inf_le_right) (fun _ _ => le_rfl)
    (by intro a b; rw [map_zero, map_zero])
  exact (htu b hU3).trans (htu 0 (fun y => map_zero _)).symm

theorem sectionMap_injective (F : OpenModule R X) (hF : OpenSheafCondition F) (V : Opens Y) :
    Function.Injective ⇑(inverseOpenSection j F V (jO hj V) subset_rfl) := by
  intro b b' h
  have h0 : inverseOpenSection j F V (jO hj V) subset_rfl (b - b') = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (sectionMap_eq_zero hj F hF V _ h0)

theorem sectionMap_surjective (F : OpenModule R X) (hF : OpenSheafCondition F) (W : Opens Y) :
    Function.Surjective ⇑(inverseOpenSection j F W (jO hj W) subset_rfl) := by
  intro s
  change (sheafifyOpen (rawInverseOpen j F)).obj W at s
  choose V hw a ha using fun w => s.property w
  have ha' : ∀ (w y : W) (hy : y.val ∈ V w ⊓ W),
      s.val y = openGerm (rawInverseOpen j F) (V w ⊓ W) y.val hy
        ((rawInverseOpen j F).res (V w) (V w ⊓ W) inf_le_left (a w)) := by
    intro w y hy
    rw [openGerm_res (rawInverseOpen j F) inf_le_left y.val hy (a w)]
    exact ha w y (opens_mem_inf_left hy)
  have hrep : ∀ w : W, ∃ (U : Opens X) (hU : j '' (V w ⊓ W).1 ⊆ U.1) (b : F.obj U),
      toAround hj F (V w ⊓ W) (F.res U (jO hj (V w ⊓ W)) hU b) =
        (rawInverseOpen j F).res (V w) (V w ⊓ W) inf_le_left (a w) := by
    intro w
    obtain ⟨U, hU, b, hb⟩ := exists_rep F (j '' (V w ⊓ W).1)
      ((rawInverseOpen j F).res (V w) (V w ⊓ W) inf_le_left (a w))
    exact ⟨U, hU, b, by rw [toAround_restrict hj F U hU b]; exact hb⟩
  choose U hU b hb using hrep
  have hg : ∀ (w y : W) (hy : y.val ∈ V w ⊓ W),
      openGerm (rawInverseOpen j F) (V w ⊓ W) y.val hy
        (toAround hj F (V w ⊓ W) (F.res (U w) (jO hj (V w ⊓ W)) (hU w) (b w))) = s.val y := by
    intro w y hy
    rw [hb w]
    exact (ha' w y hy).symm
  have hcov : ∀ x ∈ (jO hj W).1, ∃ w : W, x ∈ jO hj (V w ⊓ W) := by
    intro x hx
    obtain ⟨y0, hy0, hyx⟩ := (Set.mem_image (⇑j) _ _).mp hx
    refine ⟨⟨y0, hy0⟩, ?_⟩
    rw [← hyx]
    exact (Set.mem_image (⇑j) _ _).mpr ⟨y0, opens_mem_inf (hw ⟨y0, hy0⟩) hy0, rfl⟩
  have hcompat : ∀ w w' : W,
      F.res (jO hj (V w ⊓ W)) (jO hj (V w ⊓ W ⊓ (V w' ⊓ W))) (jO_mono hj inf_le_left)
          (F.res (U w) (jO hj (V w ⊓ W)) (hU w) (b w)) =
      F.res (jO hj (V w' ⊓ W)) (jO hj (V w ⊓ W ⊓ (V w' ⊓ W))) (jO_mono hj inf_le_right)
          (F.res (U w') (jO hj (V w' ⊓ W)) (hU w') (b w')) := by
    intro w w'
    apply (sectionMap_injective hj F hF (V w ⊓ W ⊓ (V w' ⊓ W)))
    apply Subtype.ext
    funext y
    show openGerm (rawInverseOpen j F) (V w ⊓ W ⊓ (V w' ⊓ W)) y.val y.property
        (toAround hj F (V w ⊓ W ⊓ (V w' ⊓ W))
          (F.res (jO hj (V w ⊓ W)) (jO hj (V w ⊓ W ⊓ (V w' ⊓ W))) (jO_mono hj inf_le_left)
            (F.res (U w) (jO hj (V w ⊓ W)) (hU w) (b w)))) =
      openGerm (rawInverseOpen j F) (V w ⊓ W ⊓ (V w' ⊓ W)) y.val y.property
        (toAround hj F (V w ⊓ W ⊓ (V w' ⊓ W))
          (F.res (jO hj (V w' ⊓ W)) (jO hj (V w ⊓ W ⊓ (V w' ⊓ W))) (jO_mono hj inf_le_right)
            (F.res (U w') (jO hj (V w' ⊓ W)) (hU w') (b w'))))
    have e1 := germ_restrict hj F inf_le_left
      (F.res (U w) (jO hj (V w ⊓ W)) (hU w) (b w)) _ rfl y
    have e2 := hg w ⟨y.val, opens_mem_inf_right (opens_mem_inf_left y.property)⟩
      (opens_mem_inf_left y.property)
    have e1' := germ_restrict hj F inf_le_right
      (F.res (U w') (jO hj (V w' ⊓ W)) (hU w') (b w')) _ rfl y
    have e2' := hg w' ⟨y.val, opens_mem_inf_right (opens_mem_inf_left y.property)⟩
      (opens_mem_inf_right y.property)
    exact (e1.symm.trans e2).trans (e1'.symm.trans e2').symm
  obtain ⟨t, ht, -⟩ := glue_of_cover hF (jO hj W) (fun w => jO hj (V w ⊓ W))
    (fun w => jO_mono hj inf_le_right) hcov (fun w => F.res (U w) (jO hj (V w ⊓ W)) (hU w) (b w))
    (fun w w' => jO hj (V w ⊓ W ⊓ (V w' ⊓ W))) (fun _ _ => jO_mono hj inf_le_left)
    (fun _ _ => jO_mono hj inf_le_right) (fun w w' => (jO_inf hj _ _).le) hcompat
  refine ⟨t, ?_⟩
  apply Subtype.ext
  funext y
  show openGerm (rawInverseOpen j F) W y.val y.property (toAround hj F W t) = s.val y
  have e := germ_restrict hj F inf_le_right t (F.res (U y) (jO hj (V y ⊓ W)) (hU y) (b y)) (ht y)
    ⟨y.val, opens_mem_inf (hw y) y.property⟩
  have e' := hg y ⟨y.val, y.property⟩ (opens_mem_inf (hw y) y.property)
  exact e.trans e'

/-- For an open embedding, sections of the inverse image over `W` are sections over the image. -/
theorem inverseOpenSection_bijective {F : OpenModule R X} (hF : OpenSheafCondition F) (W : Opens Y) :
    Function.Bijective ⇑(inverseOpenSection j F W ⟨j '' W.1, hj.isOpenMap W.1 W.2⟩ subset_rfl) :=
  ⟨sectionMap_injective hj F hF W, sectionMap_surjective hj F hF W⟩

end ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections

end
