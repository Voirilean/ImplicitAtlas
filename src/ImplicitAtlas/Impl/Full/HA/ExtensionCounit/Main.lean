import Mathlib
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Impl.Full.HA.OpenEmbeddingSections.Main

/-!
# The counit `j_! j^* F → F` for an open embedding (VO02DOP-E)

Let `j : Y → X` be an open embedding and `F` a sheaf of `R`-modules on `X`. There is a
morphism of presheaves `φ : extensionByZero j hj (inverseOpen j F) ⟶ F` such that for every open
`U ⊆ X`, every section `a` of the extension by zero over `U` and every section `t` of `F` over
`U`, `φ_U a = t` if and only if `t` induces `a` on `j⁻¹(U)` and `t` vanishes on a neighborhood
of every point of `U` outside the range of `j` (Pardon A.3.5(ii), Definition 4.1.3, first arrow).

## Proof
A section `a` of the extension by zero over `U` carries a section `a.val` of `inverseOpen j F`
over `j⁻¹(U)`, which by VO02DOP-D is a section `t0` of `F` over `j(j⁻¹ U)`. Cover `U` by the
open `j(j⁻¹ U)` and by neighborhoods `V_y` on which `a` vanishes (`zeroNearOutside`). On the
overlap `j(j⁻¹ U) ∩ V_y` the section `t0` vanishes (`vanish_on_image`): restricting `a.val` to
`j⁻¹(V_y)` gives zero and `inverseOpenSection` is injective there. The sheaf condition glues
`t0` and the zero sections into `φ_U a` (`glue_image_zeros`). Uniqueness: a section `t` with the
two properties agrees with `φ_U a` on `j(j⁻¹ U)` (injectivity on `j⁻¹ U`) and vanishes on each
`V_y` (`res_eq_zero_of_image_and_neighbors`: it vanishes on `j(j⁻¹ V_y)` by injectivity and near
every exterior point). Linearity and naturality of `φ` follow from the characterization.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.HA.Impl.ExtensionCounit

open ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j)

/-- Preimages of opens are monotone. -/
theorem comap_le {U V : Opens X} (h : V ≤ U) : Opens.comap j V ≤ Opens.comap j U := by
  intro x hx
  exact h (show j x ∈ V.1 from hx)

/-- The value of a restriction in the extension by zero is the restriction of the value. -/
theorem extensionByZero_res_val (G : OpenModule R Y) {U V : Opens X} (h : V ≤ U)
    (a : (extensionByZero j hj G).obj U) :
    ((extensionByZero j hj G).res U V h a).val =
      G.res (Opens.comap j U) (Opens.comap j V) (comap_le h) a.val := rfl

/-- The cover of `U` by the image `j(j⁻¹ U)` and chosen neighborhoods `Vy y` of exterior points. -/
def coverOf (U : Opens X) (Vy : X → Opens X) :
    Option {y : X // y ∈ U.1 ∧ y ∉ Set.range j} → Opens X :=
  Option.rec (jO hj (Opens.comap j U)) (fun y => Vy y.1)

/-- The local data on `coverOf`: `t0` over the image open and zero over the neighborhoods. -/
def coverSection (F : OpenModule R X) (U : Opens X) (Vy : X → Opens X)
    (t0 : F.obj (jO hj (Opens.comap j U))) (w : Option {y : X // y ∈ U.1 ∧ y ∉ Set.range j}) :
    F.obj (coverOf hj U Vy w) :=
  Option.rec t0 (fun _ => 0) w

/-- A section vanishing on every member of an open cover of `W` vanishes on `W`. -/
theorem res_eq_zero_of_cover {E : OpenModule R X} (hE : OpenSheafCondition E) {A : Type}
    (U : Opens X) (W : Opens X) (hW : W ≤ U) (V : A → Opens X) (hV : ∀ a, V a ≤ W)
    (hcov : ∀ x ∈ W.1, ∃ a, x ∈ V a) (t : E.obj U)
    (h : ∀ a, E.res U (V a) ((hV a).trans hW) t = 0) : E.res U W hW t = 0 := by
  have hcov' : (⨆ a, V a) = W := by
    refine le_antisymm (iSup_le hV) ?_
    intro x hx
    obtain ⟨a, ha⟩ := hcov x hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  subst hcov'
  obtain ⟨z, -, hzu⟩ := hE A V (fun _ => 0) (by intro a b; rw [map_zero, map_zero])
  have h0 : E.res U (⨆ a, V a) hW t = z :=
    hzu _ fun a => by
      have e1 : E.res (⨆ a, V a) (V a) (le_iSup V a) (E.res U (⨆ a, V a) hW t) =
          E.res U (V a) ((le_iSup V a).trans hW) t :=
        ConcreteCategory.congr_hom (E.res_comp U (⨆ a, V a) (V a) hW (le_iSup V a)) t
      rw [e1]
      exact h a
  rw [h0]
  exact (hzu 0 (fun a => map_zero _)).symm

/-- If `a` vanishes on `j⁻¹ V`, then its representative `t0` vanishes on `j(j⁻¹ V)`. -/
theorem vanish_on_image (F : OpenModule R X) (hF : OpenSheafCondition F) {U V : Opens X}
    (hV : V ≤ U) {a : (inverseOpen j F).obj (Opens.comap j U)}
    (t0 : F.obj (jO hj (Opens.comap j U)))
    (ht0 : inverseOpenSection j F (Opens.comap j U) (jO hj (Opens.comap j U)) subset_rfl t0 = a)
    (hz : (inverseOpen j F).res (Opens.comap j U) (Opens.comap j V) (comap_le hV) a = 0) :
    F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j V)) (jO_mono hj (comap_le hV)) t0 = 0 := by
  apply (sectionMap_injective hj F hF (Opens.comap j V))
  rw [map_zero]
  have e2 : inverseOpenSection j F (Opens.comap j V) (jO hj (Opens.comap j V)) subset_rfl
      (F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j V)) (jO_mono hj (comap_le hV)) t0) =
      inverseOpenSection j F (Opens.comap j V) (jO hj (Opens.comap j U)) (jO_mono hj (comap_le hV)) t0 :=
    ConcreteCategory.congr_hom
      (inverseOpenSection_representative j F (Opens.comap j V) (jO_mono hj (comap_le hV)) subset_rfl) t0
  have e1 : (inverseOpen j F).res (Opens.comap j U) (Opens.comap j V) (comap_le hV)
      (inverseOpenSection j F (Opens.comap j U) (jO hj (Opens.comap j U)) subset_rfl t0) =
      inverseOpenSection j F (Opens.comap j V) (jO hj (Opens.comap j U)) (jO_mono hj (comap_le hV)) t0 :=
    ConcreteCategory.congr_hom
      (inverseOpenSection_res j F (comap_le hV) (jO hj (Opens.comap j U)) subset_rfl) t0
  rw [e2, ← e1, ht0]
  exact hz

/-- Gluing `t0` on the image open with zero on the neighborhoods of the exterior points. -/
theorem glue_image_zeros (F : OpenModule R X) (hF : OpenSheafCondition F) (U : Opens X)
    (Vy : X → Opens X)
    (hVU : ∀ y : X, y ∈ U.1 → y ∉ Set.range j → Vy y ≤ U)
    (hyV : ∀ x : X, x ∈ U.1 → x ∉ Set.range j → x ∈ Vy x)
    (t0 : F.obj (jO hj (Opens.comap j U)))
    (hzero : ∀ y : X, ∀ hy : y ∈ U.1, ∀ ho : y ∉ Set.range j,
      F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j (Vy y)))
        (jO_mono hj (comap_le (hVU y hy ho))) t0 = 0) :
    ∃! t : F.obj U,
      F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) t = t0 ∧
        ∀ y : X, ∀ hy : y ∈ U.1, ∀ ho : y ∉ Set.range j, F.res U (Vy y) (hVU y hy ho) t = 0 := by
  have hres0 : ∀ y : X, ∀ hy : y ∈ U.1, ∀ ho : y ∉ Set.range j, ∀ (P : Opens X) (hP : P ≤ jO hj (Opens.comap j U) ⊓ Vy y),
      F.res (jO hj (Opens.comap j U)) P (hP.trans inf_le_left) t0 = 0 := by
    intro y hy ho P hP
    have hQ : P ≤ jO hj (Opens.comap j (Vy y)) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := (Set.mem_inter_iff x _ _).mp (hP hx)
      obtain ⟨y0, hy0, rfl⟩ := (Set.mem_image (⇑j) _ _).mp hx1
      exact (Set.mem_image (⇑j) _ _).mpr ⟨y0, hx2, rfl⟩
    have e : F.res (jO hj (Opens.comap j (Vy y))) P (hQ)
        (F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j (Vy y)))
          (jO_mono hj (comap_le (hVU y hy ho))) t0) =
        F.res (jO hj (Opens.comap j U)) P (hP.trans inf_le_left) t0 :=
      ConcreteCategory.congr_hom
        (F.res_comp (jO hj (Opens.comap j U)) (jO hj (Opens.comap j (Vy y)))
          P (jO_mono hj (comap_le (hVU y hy ho))) (hQ)) t0
    rw [← e, hzero y hy ho, map_zero]
  have hVle : ∀ w : Option {y : X // y ∈ U.1 ∧ y ∉ Set.range j}, coverOf hj U Vy w ≤ U := by
    intro w
    cases w with
    | none => exact Set.image_preimage_subset j U.1
    | some y => exact hVU y.1 y.2.1 y.2.2
  have hcov : ∀ x ∈ U.1, ∃ w : Option {y : X // y ∈ U.1 ∧ y ∉ Set.range j},
      x ∈ coverOf hj U Vy w := by
    intro x hx
    by_cases hxr : x ∈ Set.range j
    · obtain ⟨y0, hy0⟩ := Set.mem_range.mp hxr
      subst hy0
      refine ⟨none, ?_⟩
      show ⇑j y0 ∈ j '' (Opens.comap j U).1
      exact (Set.mem_image (⇑j) _ _).mpr ⟨y0, hx, rfl⟩
    · exact ⟨some ⟨x, hx, hxr⟩, hyV x hx hxr⟩
  have hcompat : ∀ w w' : Option {y : X // y ∈ U.1 ∧ y ∉ Set.range j},
      F.res (coverOf hj U Vy w) (coverOf hj U Vy w ⊓ coverOf hj U Vy w') inf_le_left
          (coverSection hj F U Vy t0 w) =
        F.res (coverOf hj U Vy w') (coverOf hj U Vy w ⊓ coverOf hj U Vy w') inf_le_right
          (coverSection hj F U Vy t0 w') := by
    intro w w'
    cases w with
    | none =>
      cases w' with
      | none => rfl
      | some y' =>
        show F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j U) ⊓ Vy y'.1) inf_le_left t0 =
          F.res (Vy y'.1) (jO hj (Opens.comap j U) ⊓ Vy y'.1) inf_le_right 0
        rw [map_zero]
        exact hres0 y'.1 y'.2.1 y'.2.2 _ le_rfl
    | some y =>
      cases w' with
      | none =>
        show F.res (Vy y.1) (Vy y.1 ⊓ jO hj (Opens.comap j U)) inf_le_left 0 =
          F.res (jO hj (Opens.comap j U)) (Vy y.1 ⊓ jO hj (Opens.comap j U)) inf_le_right t0
        rw [map_zero]
        exact (hres0 y.1 y.2.1 y.2.2 _ (le_of_eq (inf_comm _ _))).symm
      | some y' =>
        show F.res (Vy y.1) (Vy y.1 ⊓ Vy y'.1) inf_le_left 0 =
          F.res (Vy y'.1) (Vy y.1 ⊓ Vy y'.1) inf_le_right 0
        rw [map_zero, map_zero]
  obtain ⟨t, ht, htu⟩ := glue_of_cover hF U (coverOf hj U Vy) hVle hcov (coverSection hj F U Vy t0)
    (fun w w' => coverOf hj U Vy w ⊓ coverOf hj U Vy w') (fun _ _ => inf_le_left)
    (fun _ _ => inf_le_right) (fun _ _ => le_rfl) hcompat
  refine ⟨t, ⟨ht none, fun y hy ho => ht (some ⟨y, hy, ho⟩)⟩, ?_⟩
  rintro t' ⟨h1, h2⟩
  apply htu
  intro w
  cases w with
  | none => exact h1
  | some y => exact h2 y.1 y.2.1 y.2.2

/-- A section vanishing on `j(j⁻¹ V)` and near every exterior point of `V` vanishes on `V`. -/
theorem res_eq_zero_of_image_and_neighbors (F : OpenModule R X) (hF : OpenSheafCondition F)
    {U V : Opens X} (hV : V ≤ U) (s : F.obj U)
    (himg : F.res U (jO hj (Opens.comap j V))
      ((Set.image_preimage_subset j V.1).trans (show V.1 ⊆ U.1 from hV)) s = 0)
    (hnei : ∀ z ∈ V.1, z ∉ Set.range j →
      ∃ (W : Opens X) (_ : z ∈ W) (h : W ≤ U), F.res U W h s = 0) :
    F.res U V hV s = 0 := by
  have hnei' : ∀ z : X, ∃ W : Opens X, ∃ (hWV : W ≤ V), z ∈ V.1 → z ∉ Set.range j →
      ∃ (_ : z ∈ W), F.res U W (hWV.trans hV) s = 0 := by
    intro z
    by_cases hz : z ∈ V.1
    · by_cases ho : z ∉ Set.range j
      · obtain ⟨W0, hyW, hWU, hzero⟩ := hnei z hz ho
        refine ⟨W0 ⊓ V, inf_le_right, fun _ _ => ⟨(Set.mem_inter_iff z _ _).mpr ⟨hyW, hz⟩, ?_⟩⟩
        have e : F.res W0 (W0 ⊓ V) inf_le_left (F.res U W0 hWU s) =
            F.res U (W0 ⊓ V) (inf_le_right.trans hV) s :=
          ConcreteCategory.congr_hom (F.res_comp U W0 (W0 ⊓ V) hWU inf_le_left) s
        rw [← e, hzero, map_zero]
      · exact ⟨V, le_rfl, fun _ h => absurd h ho⟩
    · exact ⟨V, le_rfl, fun h _ => absurd h hz⟩
  choose W hWV hWmem hW using hnei'
  have hVle : ∀ w : Option {z : X // z ∈ V.1 ∧ z ∉ Set.range j},
      coverOf hj V W w ≤ V := by
    intro w
    cases w with
    | none => exact Set.image_preimage_subset j V.1
    | some z => exact hWV z.1
  have hcov : ∀ x ∈ V.1, ∃ w : Option {z : X // z ∈ V.1 ∧ z ∉ Set.range j},
      x ∈ coverOf hj V W w := by
    intro x hx
    by_cases hxr : x ∈ Set.range j
    · obtain ⟨y0, hy0⟩ := Set.mem_range.mp hxr
      subst hy0
      refine ⟨none, ?_⟩
      show ⇑j y0 ∈ j '' (Opens.comap j V).1
      exact (Set.mem_image (⇑j) _ _).mpr ⟨y0, hx, rfl⟩
    · exact ⟨some ⟨x, hx, hxr⟩, hWmem x hx hxr⟩
  have hres : ∀ w : Option {z : X // z ∈ V.1 ∧ z ∉ Set.range j},
      F.res U (coverOf hj V W w) ((hVle w).trans hV) s = 0 := by
    intro w
    cases w with
    | none => exact himg
    | some z => exact hW z.1 z.2.1 z.2.2
  exact res_eq_zero_of_cover hF U V hV (coverOf hj V W) hVle hcov s hres

/-- Existence of the section over `U` attached to a section `a` of the extension by zero. -/
theorem exists_glued (F : OpenModule R X) (hF : OpenSheafCondition F) (U : Opens X)
    (a : (extensionByZero j hj (inverseOpen j F)).obj U) :
    ∃ t : F.obj U,
      inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
        ∀ y ∈ U, y ∉ Set.range j →
          ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0 := by
  have hz : ∀ y : X, ∃ V : Opens X, y ∈ U.1 → y ∉ Set.range j →
      ∃ (_ : y ∈ V) (h : V ≤ U),
        (inverseOpen j F).res (Opens.comap j U) (Opens.comap j V) (comap_le h) a.val = 0 := by
    intro y
    by_cases hy : y ∈ U.1
    · by_cases ho : y ∉ Set.range j
      · obtain ⟨V, hyV, hVU, hzero⟩ := a.property y hy ho
        exact ⟨V, fun _ _ => ⟨hyV, hVU, hzero⟩⟩
      · exact ⟨U, fun _ h => absurd h ho⟩
    · exact ⟨U, fun h h' => absurd h hy⟩
  choose Vy hyV hVU hzero using hz
  obtain ⟨t0, ht0⟩ := (inverseOpenSection_bijective hj hF (Opens.comap j U)).surjective a.val
  obtain ⟨t, ⟨htn, hts⟩, -⟩ := glue_image_zeros hj F hF U Vy hVU hyV t0
    (fun y hy ho => vanish_on_image hj F hF (hVU y hy ho) t0 ht0 (hzero y hy ho))
  refine ⟨t, ?_, fun y hy ho => ⟨Vy y, hyV y hy ho, hVU y hy ho, hts y hy ho⟩⟩
  have e : inverseOpenSection j F (Opens.comap j U) (jO hj (Opens.comap j U)) subset_rfl
      (F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) t) =
      inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t :=
    ConcreteCategory.congr_hom
      (inverseOpenSection_representative j F (Opens.comap j U) (Set.image_preimage_subset j U.1)
        subset_rfl) t
  rw [← e, htn]
  exact ht0

/-- Uniqueness of the section attached to `a`. -/
theorem glued_unique (F : OpenModule R X) (hF : OpenSheafCondition F) (U : Opens X)
    (a : (extensionByZero j hj (inverseOpen j F)).obj U) {t t' : F.obj U}
    (ht : inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
      ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0)
    (ht' : inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t' = a.val ∧
      ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t' = 0) :
    t = t' := by
  have hz : ∀ y : X, ∃ V : Opens X, y ∈ U.1 → y ∉ Set.range j →
      ∃ (_ : y ∈ V) (h : V ≤ U),
        (inverseOpen j F).res (Opens.comap j U) (Opens.comap j V) (comap_le h) a.val = 0 := by
    intro y
    by_cases hy : y ∈ U.1
    · by_cases ho : y ∉ Set.range j
      · obtain ⟨V, hyV, hVU, hzero⟩ := a.property y hy ho
        exact ⟨V, fun _ _ => ⟨hyV, hVU, hzero⟩⟩
      · exact ⟨U, fun _ h => absurd h ho⟩
    · exact ⟨U, fun h h' => absurd h hy⟩
  choose Vy hyV hVU hzero using hz
  obtain ⟨t0, ht0⟩ := (inverseOpenSection_bijective hj hF (Opens.comap j U)).surjective a.val
  obtain ⟨_, -, htu⟩ := glue_image_zeros hj F hF U Vy hVU hyV t0
    (fun y hy ho => vanish_on_image hj F hF (hVU y hy ho) t0 ht0 (hzero y hy ho))
  have factR : ∀ s : F.obj U,
      inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) s = a.val →
      F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) s = t0 := by
    intro s hs
    apply (inverseOpenSection_bijective hj hF (Opens.comap j U)).injective
    have e : inverseOpenSection j F (Opens.comap j U) (jO hj (Opens.comap j U)) subset_rfl
        (F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) s) =
        inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) s :=
      ConcreteCategory.congr_hom
        (inverseOpenSection_representative j F (Opens.comap j U) (Set.image_preimage_subset j U.1)
          subset_rfl) s
    exact e.trans (hs.trans ht0.symm)
  have claim : ∀ s : F.obj U,
      (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) s = a.val ∧
        ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h s = 0) →
      ∀ y : X, ∀ hy : y ∈ U.1, ∀ ho : y ∉ Set.range j, F.res U (Vy y) (hVU y hy ho) s = 0 := by
    intro s ⟨hs1, hs2⟩ y hy ho
    have hR : inverseOpenSection j F (Opens.comap j U) (jO hj (Opens.comap j U)) subset_rfl
        (F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) s) = a.val :=
      (ConcreteCategory.congr_hom
        (inverseOpenSection_representative j F (Opens.comap j U) (Set.image_preimage_subset j U.1)
          subset_rfl) s).trans hs1
    have himg : F.res U (jO hj (Opens.comap j (Vy y)))
        ((Set.image_preimage_subset j (Vy y).1).trans (show (Vy y).1 ⊆ U.1 from hVU y hy ho)) s = 0 := by
      have e : F.res (jO hj (Opens.comap j U)) (jO hj (Opens.comap j (Vy y)))
          (jO_mono hj (comap_le (hVU y hy ho)))
          (F.res U (jO hj (Opens.comap j U)) (Set.image_preimage_subset j U.1) s) =
          F.res U (jO hj (Opens.comap j (Vy y)))
          ((Set.image_preimage_subset j (Vy y).1).trans (show (Vy y).1 ⊆ U.1 from hVU y hy ho)) s :=
        ConcreteCategory.congr_hom
          (F.res_comp U (jO hj (Opens.comap j U)) (jO hj (Opens.comap j (Vy y)))
            (Set.image_preimage_subset j U.1) (jO_mono hj (comap_le (hVU y hy ho)))) s
      rw [← e]
      exact vanish_on_image hj F hF (hVU y hy ho) _ hR (hzero y hy ho)
    exact res_eq_zero_of_image_and_neighbors hj F hF (hVU y hy ho) s himg
      (fun z hz ho' => hs2 z ((hVU y hy ho) hz) ho')
  exact (htu t ⟨factR t ht.1, claim t ht⟩).trans (htu t' ⟨factR t' ht'.1, claim t' ht'⟩).symm

/-- The counit of `j_! j^*` at an open embedding, characterized sectionwise. -/
theorem exists_counit {F : OpenModule R X} (hF : OpenSheafCondition F) :
    ∃ φ : (extensionByZero j hj (inverseOpen j F)).Hom F,
      ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U) (t : F.obj U),
        φ.app (op U) a = t ↔
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
            ∀ y ∈ U, y ∉ Set.range j →
              ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0) := by
  have key : ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U),
      ∃ t : F.obj U,
        (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
          ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0) ∧
        ∀ t', (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t' = a.val ∧
          ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t' = 0) →
          t' = t := by
    intro U a
    obtain ⟨t, ht⟩ := exists_glued hj F hF U a
    exact ⟨t, ht, fun t' ht' => glued_unique hj F hF U a ht' ht⟩
  choose φU hφU using key
  have hchar : ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U) (t : F.obj U),
      φU U a = t ↔
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
            ∀ y ∈ U, y ∉ Set.range j →
              ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0) := by
    intro U a t
    exact ⟨fun h => h ▸ (hφU U a).1, fun h => ((hφU U a).2 t h).symm⟩
  have hadd : ∀ (U : Opens X) (a b : (extensionByZero j hj (inverseOpen j F)).obj U),
      φU U (a + b) = φU U a + φU U b := by
    intro U a b
    rw [hchar U (a + b)]
    refine ⟨?_, ?_⟩
    · rw [map_add, (hφU U a).1.1, (hφU U b).1.1]
      rfl
    · intro y hy ho
      obtain ⟨Va, hya, hVa, hza⟩ := (hφU U a).1.2 y hy ho
      obtain ⟨Vb, hyb, hVb, hzb⟩ := (hφU U b).1.2 y hy ho
      refine ⟨Va ⊓ Vb, ⟨hya, hyb⟩, inf_le_left.trans hVa, ?_⟩
      rw [map_add]
      have e1 : F.res Va (Va ⊓ Vb) inf_le_left (F.res U Va hVa (φU U a)) =
          F.res U (Va ⊓ Vb) (inf_le_left.trans hVa) (φU U a) :=
        ConcreteCategory.congr_hom (F.res_comp U Va (Va ⊓ Vb) hVa inf_le_left) (φU U a)
      have e2 : F.res Vb (Va ⊓ Vb) inf_le_right (F.res U Vb hVb (φU U b)) =
          F.res U (Va ⊓ Vb) (inf_le_left.trans hVa) (φU U b) :=
        ConcreteCategory.congr_hom (F.res_comp U Vb (Va ⊓ Vb) hVb inf_le_right) (φU U b)
      rw [← e1, ← e2, hza, hzb, map_zero, map_zero, add_zero]
  have hsmul : ∀ (U : Opens X) (r : R) (a : (extensionByZero j hj (inverseOpen j F)).obj U),
      φU U (r • a) = r • φU U a := by
    intro U r a
    rw [hchar U (r • a)]
    refine ⟨?_, ?_⟩
    · rw [map_smul, (hφU U a).1.1]
      rfl
    · intro y hy ho
      obtain ⟨V, hyV, hV, hz⟩ := (hφU U a).1.2 y hy ho
      exact ⟨V, hyV, hV, by rw [map_smul, hz, smul_zero]⟩
  have hnat : ∀ {U U' : Opens X} (h : U' ≤ U) (a : (extensionByZero j hj (inverseOpen j F)).obj U),
      φU U' ((extensionByZero j hj (inverseOpen j F)).res U U' h a) = F.res U U' h (φU U a) := by
    intro U U' h a
    rw [hchar U' ((extensionByZero j hj (inverseOpen j F)).res U U' h a)]
    refine ⟨?_, ?_⟩
    · show inverseOpenSection j F (Opens.comap j U') U' (Set.image_preimage_subset j U'.1)
        (F.res U U' h (φU U a)) = ((extensionByZero j hj (inverseOpen j F)).res U U' h a).val
      rw [extensionByZero_res_val hj (inverseOpen j F) h a]
      have e : inverseOpenSection j F (Opens.comap j U') U' (Set.image_preimage_subset j U'.1)
          (F.res U U' h (φU U a)) =
          inverseOpenSection j F (Opens.comap j U') U
            ((Set.image_preimage_subset j U'.1).trans (show U'.1 ⊆ U.1 from h))
            (φU U a) :=
        ConcreteCategory.congr_hom
          (inverseOpenSection_representative j F (Opens.comap j U') h (Set.image_preimage_subset j U'.1))
          (φU U a)
      rw [e]
      have e2 : (inverseOpen j F).res (Opens.comap j U) (Opens.comap j U') (comap_le h)
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) (φU U a)) =
          inverseOpenSection j F (Opens.comap j U') U
            ((Set.image_mono (show (Opens.comap j U').1 ⊆ (Opens.comap j U).1 from comap_le h)).trans
              (Set.image_preimage_subset j U.1)) (φU U a) :=
        ConcreteCategory.congr_hom
          (inverseOpenSection_res j F (comap_le h) U (Set.image_preimage_subset j U.1)) (φU U a)
      rw [← e2, (hφU U a).1.1]
    · intro y hy ho
      obtain ⟨V, hyV, hV, hz⟩ := (hφU U a).1.2 y ((show U'.1 ⊆ U.1 from h) hy) ho
      refine ⟨V ⊓ U', ⟨hyV, hy⟩, inf_le_right, ?_⟩
      have e : F.res U' (V ⊓ U') inf_le_right (F.res U U' h (φU U a)) =
          F.res U (V ⊓ U') (inf_le_right.trans h) (φU U a) :=
        ConcreteCategory.congr_hom (F.res_comp U U' (V ⊓ U') h inf_le_right) (φU U a)
      have e2 : F.res V (V ⊓ U') inf_le_left (F.res U V hV (φU U a)) =
          F.res U (V ⊓ U') (inf_le_right.trans h) (φU U a) :=
        ConcreteCategory.congr_hom (F.res_comp U V (V ⊓ U') hV inf_le_left) (φU U a)
      rw [e, ← e2, hz, map_zero]
  refine ⟨NatTrans.mk
    (fun U : (Opens X)ᵒᵖ => ModuleCat.ofHom
      (LinearMap.mk (AddHom.mk (φU U.unop) (hadd U.unop)) (fun r x => hsmul U.unop r x))) ?_,
    fun U a t => hchar U a t⟩
  intro U U' i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact hnat (leOfHom i.unop) a

end ImplicitAtlas.Full.HA.Impl.ExtensionCounit

end
