import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-! Pardon, Definition A.3.5(ii). Extension by zero for open embeddings.
The vanishing condition uses neighborhoods in the given open set. -/
open CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable (j : C(X,Y)) (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X)

private theorem restrict_twice (D : OpenModule R Y) {U V W : Opens Y}
    (h : V ≤ U) (k : W ≤ V) (s : D.obj U) :
    D.res V W k (D.res U V h s) = D.res U W (k.trans h) s :=
  ConcreteCategory.congr_hom (D.res_comp U V W h k) s

/-- Vanishing of the direct image section on a neighborhood of every exterior point. -/
def zeroNearOutside (U : Opens Y) (s : (directOpen j F).obj U) : Prop :=
  ∀ y ∈ U, y ∉ Set.range j → ∃ (V : Opens Y) (_ : y ∈ V) (h : V ≤ U),
    (directOpen j F).res U V h s = 0

private theorem zero_on_smaller (D : OpenModule R Y) {U V W : Opens Y}
    (h : V ≤ U) (k : W ≤ V) {s : D.obj U} (hs : D.res U V h s = 0) :
    D.res U W (k.trans h) s = 0 := by
  rw [← restrict_twice D h k, hs, map_zero]

/-- Pointwise choices of vanishing neighborhoods may be intersected for sums. -/
def extensionSubmodule (U : Opens Y) : Submodule R ((directOpen j F).obj U) where
  carrier := {s | zeroNearOutside j F U s}
  zero_mem' := fun _ hy _ => ⟨U, hy, le_rfl, map_zero _⟩
  add_mem' := by
    intro s t hs ht y hy hout
    obtain ⟨V, hyV, hV, hzV⟩ := hs y hy hout
    obtain ⟨W, hyW, hW, hzW⟩ := ht y hy hout
    refine ⟨V ⊓ W, ⟨hyV, hyW⟩, inf_le_left.trans hV, ?_⟩
    rw [map_add, zero_on_smaller (directOpen j F) hV (inf_le_left (b := W)) hzV,
      zero_on_smaller (directOpen j F) hW (inf_le_right (a := V)) hzW, zero_add]
  smul_mem' := by
    intro r s hs y hy hout
    obtain ⟨V, hyV, hV, hz⟩ := hs y hy hout
    exact ⟨V, hyV, hV, by rw [map_smul, hz, smul_zero]⟩

theorem zeroNearOutside_res {U V : Opens Y} (h : V ≤ U) {s : (directOpen j F).obj U}
    (hs : zeroNearOutside j F U s) :
    zeroNearOutside j F V ((directOpen j F).res U V h s) := by
  intro y hy hout
  obtain ⟨W, hyW, hW, hz⟩ := hs y (h hy) hout
  refine ⟨V ⊓ W, ⟨hy, hyW⟩, inf_le_left, ?_⟩
  rw [restrict_twice]
  exact zero_on_smaller (directOpen j F) hW inf_le_right hz

/-- The restriction is induced by the actual restriction of the direct image. -/
def extensionByZero (_hj : Topology.IsOpenEmbedding j) : OpenModule R X → OpenModule R Y :=
  fun G => {
    obj := fun U => ModuleCat.of R (extensionSubmodule j G U)
    res := fun U V h => ModuleCat.ofHom
      ((((directOpen j G).res U V h).hom.comp (extensionSubmodule j G U).subtype).codRestrict
        (extensionSubmodule j G V) (fun s => zeroNearOutside_res j G h s.property))
    res_id := by
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((directOpen j G).res_id U) s.val
    res_comp := by
      intro U V W h k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      exact restrict_twice (directOpen j G) h k s.val }

/-- The natural inclusion into the ordinary direct image. -/
def extensionInclusion : (extensionByZero j hj F).Hom (directOpen j F) where
  app U := ModuleCat.ofHom (extensionSubmodule j F U.unop).subtype
  naturality _ _ _ := rfl

instance extensionInclusion_mono : Mono (extensionInclusion j hj F) := by
  haveI : ∀ U, Mono ((extensionInclusion j hj F).app U) := fun U =>
    (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
  exact NatTrans.mono_of_mono_app _

variable {F} {G H : OpenModule R X}

private theorem comap_mono : Monotone (Opens.comap j) := by
  intro U V h x hx
  exact h (show j x ∈ U from hx)

/-- Push an arrow forward along the same inverse-image order map as directOpen. -/
def extensionDirectMap (u : F.Hom G) : (directOpen j F).Hom (directOpen j G) :=
  ModuleDiagram.alongMap (F := F) (G := G) ⟨Opens.comap j, comap_mono j⟩ u

theorem zeroNearOutside_map (u : F.Hom G) {U : Opens Y} {s : (directOpen j F).obj U}
    (hs : zeroNearOutside j F U s) :
    zeroNearOutside j G U ((extensionDirectMap j u).app (op U) s) := by
  intro y hy hout
  obtain ⟨V, hyV, hV, hz⟩ := hs y hy hout
  refine ⟨V, hyV, hV, ?_⟩
  refine (ConcreteCategory.congr_hom
    ((extensionDirectMap j u).naturality (homOfLE hV).op).symm s).trans ?_
  change (extensionDirectMap j u).app (op V) ((directOpen j F).res U V hV s) = 0
  rw [hz, map_zero]

def extensionByZeroMap (u : F.Hom G) :
    (extensionByZero j hj F).Hom (extensionByZero j hj G) where
  app U := ModuleCat.ofHom
    ((((extensionDirectMap j u).app U).hom.comp (extensionSubmodule j F U.unop).subtype).codRestrict
      (extensionSubmodule j G U.unop) (fun s => zeroNearOutside_map j u s.property))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((extensionDirectMap j u).naturality i) s.val

theorem extensionInclusion_naturality (u : F.Hom G) :
    extensionByZeroMap j hj u ≫ extensionInclusion j hj G =
      extensionInclusion j hj F ≫ extensionDirectMap j u := rfl

theorem extensionByZeroMap_id (A : OpenModule R X) :
    extensionByZeroMap j hj (F := A) (G := A) (𝟙 A.diagram) =
      𝟙 (extensionByZero j hj A).diagram := rfl

theorem extensionByZeroMap_comp (u : F.Hom G) (v : G.Hom H) :
    extensionByZeroMap j hj (u ≫ v) =
      extensionByZeroMap j hj u ≫ extensionByZeroMap j hj v := rfl

private theorem glue_at_union (hF : OpenSheafCondition F) {A : Type}
    (U : A → Opens X) (W : Opens X) (hW : W = ⨆ a, U a)
    (inc : ∀ a, U a ≤ W) (s : ∀ a, F.obj (U a))
    (hs : ∀ a b, F.res (U a) (U a ⊓ U b) inf_le_left (s a) =
      F.res (U b) (U a ⊓ U b) inf_le_right (s b)) :
    ∃! t : F.obj W, ∀ a, F.res W (U a) (inc a) t = s a := by
  subst W
  exact hF A U s hs

/-- The preimages of an open cover cover the preimage, including for empty covers. -/
theorem openSheafCondition_directOpen (hF : OpenSheafCondition F) :
    OpenSheafCondition (directOpen j F) := by
  intro A U s hs
  let V : A → Opens X := fun a => Opens.comap j (U a)
  have hW : Opens.comap j (⨆ a, U a) = ⨆ a, V a := map_iSup (Opens.comap j) U
  exact glue_at_union hF V _ hW (fun a => comap_mono j (le_iSup U a)) s hs

/-- Preservation statement for the exceptional pushforward in A.3.5(ii). -/
def ExtensionByZeroPreservesSheaves (R : Type) [CommRing R] : Prop :=
  ∀ A : OpenModule R X, OpenSheafCondition A → OpenSheafCondition (extensionByZero j hj A)

/-- The direct image glue vanishes locally at every exterior point, as one
member of the covering already supplies the required neighborhood. -/
theorem openSheafCondition_extensionByZero (hF : OpenSheafCondition F) :
    OpenSheafCondition (extensionByZero j hj F) := by
  intro A U s hs
  let D := directOpen j F
  let t : ∀ a, D.obj (U a) := fun a => (s a).val
  have ht : ∀ a b, D.res (U a) (U a ⊓ U b) inf_le_left (t a) =
      D.res (U b) (U a ⊓ U b) inf_le_right (t b) :=
    fun a b => congrArg Subtype.val (hs a b)
  obtain ⟨g, hg, unique⟩ := openSheafCondition_directOpen j hF A U t ht
  have hz : zeroNearOutside j F (⨆ a, U a) g := by
    intro y hy hout
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    have hlocal : zeroNearOutside j F (U a) (t a) := (s a).property
    obtain ⟨V, hyV, hV, hzero⟩ := hlocal y ha hout
    refine ⟨V, hyV, hV.trans (le_iSup U a), ?_⟩
    rw [← restrict_twice D (le_iSup U a) hV g, hg a]
    exact hzero
  refine ⟨⟨g, hz⟩, fun a => Subtype.ext (hg a), ?_⟩
  intro z hz'
  exact Subtype.ext (unique z.val (fun a => congrArg Subtype.val (hz' a)))

theorem extensionByZero_preservesSheaves :
    ExtensionByZeroPreservesSheaves j hj R :=
  fun _ h => openSheafCondition_extensionByZero j hj h

end ImplicitAtlas.Full.HA
end
