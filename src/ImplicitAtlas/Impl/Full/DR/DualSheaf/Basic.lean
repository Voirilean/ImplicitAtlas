import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Impl.Full.DR.LocalDual.Laws

/-! Germs along sets, constant sheaves and inverse images of sheaves to open subspaces. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.DualSheaf
open ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ### Germs along a set -/

instance (S : Set X) : Nonempty (OpenAround S) := ⟨⟨⊤, Set.subset_univ S⟩⟩

instance (S : Set X) : IsDirected (OpenAround S) (· ≥ ·) :=
  ⟨fun U V => ⟨⟨U.1 ⊓ V.1, Set.subset_inter U.2 V.2⟩,
    show U.1 ⊓ V.1 ≤ U.1 from inf_le_left, show U.1 ⊓ V.1 ≤ V.1 from inf_le_right⟩⟩

/-- The germ along `S` of a section over an open containing `S`. -/
def germι (G : OpenModule R X) (S : Set X) (U : Opens X) (h : S ⊆ U.1) :
    G.obj U ⟶ aroundSections G S :=
  colimit.ι (openAroundDiagram G S) (op ⟨U, h⟩)

theorem germι_res (G : OpenModule R X) (S : Set X) {U V : Opens X} (i : V ≤ U)
    (h : S ⊆ V.1) (a : G.obj U) :
    germι G S V h (G.res U V i a) = germι G S U (h.trans i) a :=
  ConcreteCategory.congr_hom (colimit.w (openAroundDiagram G S)
    (homOfLE (show (⟨V, h⟩ : OpenAround S) ≤ ⟨U, h.trans i⟩ from i)).op) a

theorem germ_exists (G : OpenModule R X) (S : Set X) (z : aroundSections G S) :
    ∃ (U : Opens X) (h : S ⊆ U.1) (a : G.obj U), germι G S U h a = z := by
  obtain ⟨j, a, ha⟩ := Concrete.colimit_exists_rep (openAroundDiagram G S) z
  exact ⟨j.unop.1, j.unop.2, a, ha⟩

theorem germ_eq_zero (G : OpenModule R X) (S : Set X) (U : Opens X) (h : S ⊆ U.1)
    (a : G.obj U) (ha : germι G S U h a = 0) :
    ∃ (V : Opens X) (i : V ≤ U) (_ : S ⊆ V.1), G.res U V i a = 0 := by
  let a' : (openAroundDiagram G S).obj (op ⟨U, h⟩) := a
  have e : colimit.ι (openAroundDiagram G S) (op ⟨U, h⟩) a' =
      colimit.ι (openAroundDiagram G S) (op ⟨U, h⟩) 0 := by
    rw [map_zero]
    exact ha
  obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq (openAroundDiagram G S) a' 0 e
  refine ⟨k.unop.1, leOfHom f.unop, k.unop.2, ?_⟩
  exact hfg.trans (map_zero ((openAroundDiagram G S).map g).hom)

/-! ### Stalks of a constant presheaf -/

variable (M : ModuleCat.{0} R)

def stalkCocone (x : X) : Cocone (openAroundDiagram (constantPresheaf (X := X) M) {x}) where
  pt := M
  ι := { app := fun _ => 𝟙 M, naturality := fun _ _ _ => rfl }

def stalkC (x : X) : openStalk (constantPresheaf (X := X) M) x ⟶ M :=
  colimit.desc _ (stalkCocone M x)

theorem stalkC_germ (U : Opens X) (x : X) (hx : x ∈ U) (m : M) :
    stalkC M x (openGerm (constantPresheaf M) U x hx m) = m :=
  ConcreteCategory.congr_hom (colimit.ι_desc (stalkCocone M x)
    (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)) m

theorem germ_stalkC (x : X) (z : openStalk (constantPresheaf (X := X) M) x)
    (U : Opens X) (hx : x ∈ U) :
    openGerm (constantPresheaf M) U x hx (stalkC M x z) = z := by
  obtain ⟨V, h, a, rfl⟩ := germ_exists _ _ z
  have hV : x ∈ V := h rfl
  change openGerm (constantPresheaf M) U x hx
      (stalkC M x (openGerm (constantPresheaf M) V x hV a)) =
    openGerm (constantPresheaf M) V x hV a
  rw [stalkC_germ]
  have e1 := openGerm_res (constantPresheaf (X := X) M) (show U ⊓ V ≤ U from inf_le_left)
    x ⟨hx, hV⟩ a
  have e2 := openGerm_res (constantPresheaf (X := X) M) (show U ⊓ V ≤ V from inf_le_right)
    x ⟨hx, hV⟩ a
  exact e1.symm.trans e2

theorem germ_const (U V : Opens X) (x : X) (hU : x ∈ U) (hV : x ∈ V) (a : M) :
    openGerm (constantPresheaf M) U x hU a = openGerm (constantPresheaf M) V x hV a := by
  have := germ_stalkC M x (openGerm (constantPresheaf M) V x hV a) U hU
  rwa [stalkC_germ] at this

/-! ### Sections of the constant sheaf -/

/-- The value at a point of a section of the constant sheaf. -/
def cval (V : Opens X) (y : X) (hy : y ∈ V) : (constantOpen (X := X) M).obj V →ₗ[R] M where
  toFun g := stalkC M y ((g : germSections (constantPresheaf M) V).val ⟨y, hy⟩)
  map_add' a b := map_add (stalkC M y).hom _ _
  map_smul' r a := map_smul (stalkC M y).hom r _

theorem cval_res {V W : Opens X} (h : W ≤ V) (y : X) (hy : y ∈ W)
    (g : (constantOpen (X := X) M).obj V) :
    cval M W y hy ((constantOpen M).res V W h g) = cval M V y (h hy) g := rfl

theorem c_ext (V : Opens X) (g g' : (constantOpen (X := X) M).obj V)
    (h : ∀ (y : X) (hy : y ∈ V), cval M V y hy g = cval M V y hy g') : g = g' := by
  apply Subtype.ext
  funext z
  obtain ⟨y, hy⟩ := z
  have inj : Function.Injective (stalkC (X := X) M y) := fun a b e => by
    rw [← germ_stalkC M y a V hy, ← germ_stalkC M y b V hy, e]
  exact inj (h y hy)

theorem cval_toConstant (V : Opens X) (y : X) (hy : y ∈ V) (m : M) :
    cval M V y hy ((toConstantOpen M).app (op V) m) = m :=
  stalkC_germ M V y hy m

theorem cval_locallyConstant (V : Opens X) (g : (constantOpen (X := X) M).obj V) :
    IsLocallyConstant (fun y : V => cval M V y.1 y.2 g) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  obtain ⟨W, hW, a, ha⟩ := (g : germSections (constantPresheaf M) V).property y
  have key : ∀ z : V, z.1 ∈ W → cval M V z.1 z.2 g = a := by
    intro z hz
    change stalkC M z.1 ((g : germSections (constantPresheaf M) V).val z) = a
    rw [ha z hz, stalkC_germ]
  exact ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val, hW,
    fun z hz => (key z hz).trans (key y hW).symm⟩

/-- A locally constant function gives a section of the constant sheaf. -/
def ofLC (V : Opens X) (f : LocallyConstant V M) : (constantOpen (X := X) M).obj V :=
  (⟨fun y => openGerm (constantPresheaf M) V y.1 y.2 (f y), by
    intro y
    refine ⟨⟨Subtype.val '' (f ⁻¹' {f y}),
      V.2.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩,
      ⟨y, rfl, rfl⟩, f y, ?_⟩
    rintro z ⟨w, hw, hwz⟩
    have e : w = z := Subtype.ext hwz
    subst e
    have hw' : f w = f y := hw
    refine (congrArg (openGerm (constantPresheaf M) V w.1 w.2) hw').trans ?_
    exact germ_const M _ _ _ _ _ _⟩ : germSections (constantPresheaf M) V)

theorem cval_ofLC (V : Opens X) (f : LocallyConstant V M) (y : X) (hy : y ∈ V) :
    cval M V y hy (ofLC M V f) = f ⟨y, hy⟩ :=
  stalkC_germ M V y hy (f ⟨y, hy⟩)

def cEquiv (V : Opens X) : (constantOpen (X := X) M).obj V ≃ₗ[R] LocallyConstant V M where
  toFun g := ⟨fun y => cval M V y.1 y.2 g, cval_locallyConstant M V g⟩
  invFun f := ofLC M V f
  map_add' a b := LocallyConstant.ext fun y => map_add (cval M V y.1 y.2) a b
  map_smul' r a := LocallyConstant.ext fun y => map_smul (cval M V y.1 y.2) r a
  left_inv g := c_ext M V _ _ fun y hy => cval_ofLC M V _ y hy
  right_inv f := LocallyConstant.ext fun y => cval_ofLC M V f y.1 y.2

theorem const_germ_eq (x : X) (U : Opens X) (h : ({x} : Set X) ⊆ U.1)
    (g g' : (constantOpen (X := X) M).obj U)
    (e : cval M U x (h rfl) g = cval M U x (h rfl) g') :
    germι (constantOpen M) {x} U h g = germι (constantOpen M) {x} U h g' := by
  have hg := cval_locallyConstant M U g
  have hg' := cval_locallyConstant M U g'
  have ho : IsOpen {z : U | cval M U z.1 z.2 g = cval M U z.1 z.2 g'} := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨O, hO, hzO, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp hg z
    obtain ⟨O', hO', hzO', hc'⟩ := (IsLocallyConstant.iff_exists_open _).mp hg' z
    exact ⟨O ∩ O', fun w hw => (hc w hw.1).trans (hz.trans (hc' w hw.2).symm),
      hO.inter hO', hzO, hzO'⟩
  let N : Opens X := ⟨Subtype.val '' {z : U | cval M U z.1 z.2 g = cval M U z.1 z.2 g'},
    U.2.isOpenMap_subtype_val _ ho⟩
  have hN : N ≤ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hx : ({x} : Set X) ⊆ N.1 := Set.singleton_subset_iff.mpr ⟨⟨x, h rfl⟩, e, rfl⟩
  have er : (constantOpen M).res U N hN g = (constantOpen M).res U N hN g' := by
    apply c_ext
    intro y hy
    rw [cval_res, cval_res]
    obtain ⟨w, hw, rfl⟩ := hy
    exact hw
  rw [← germι_res _ _ hN hx g, ← germι_res _ _ hN hx g', er]

/-! ### Sheaves -/

theorem sheaf_sep {E : OpenModule R X} (hE : OpenSheafCondition E) {U : Opens X} {I : Type}
    (V : I → Opens X) (h : ∀ i, V i ≤ U) (cover : U ≤ ⨆ i, V i) (a b : E.obj U)
    (hab : ∀ i, E.res U (V i) (h i) a = E.res U (V i) (h i) b) : a = b := by
  have e : U = ⨆ i, V i := le_antisymm cover (iSup_le h)
  subst e
  have compat (i j : I) :
      E.res (V i) (V i ⊓ V j) inf_le_left (E.res _ (V i) (h i) a) =
      E.res (V j) (V i ⊓ V j) inf_le_right (E.res _ (V j) (h j) a) :=
    (ConcreteCategory.congr_hom (E.res_comp _ _ _ (h i) inf_le_left) a).trans
      (ConcreteCategory.congr_hom (E.res_comp _ _ _ (h j) inf_le_right) a).symm
  exact (hE I V _ compat).unique (fun _ => rfl) (fun i => (hab i).symm)

theorem sheaf_glue {E : OpenModule R X} (hE : OpenSheafCondition E) {U : Opens X} {I : Type}
    (V : I → Opens X) (h : ∀ i, V i ≤ U) (cover : U ≤ ⨆ i, V i) (s : ∀ i, E.obj (V i))
    (compat : ∀ i j, E.res (V i) (V i ⊓ V j) inf_le_left (s i) =
      E.res (V j) (V i ⊓ V j) inf_le_right (s j)) :
    ∃ t : E.obj U, ∀ i, E.res U (V i) (h i) t = s i := by
  have e : U = ⨆ i, V i := le_antisymm cover (iSup_le h)
  subst e
  obtain ⟨t, ht, _⟩ := hE I V s compat
  exact ⟨t, ht⟩

theorem germFamily_injective {D : OpenModule R X} (hD : OpenSheafCondition D) (W : Opens X) :
    Function.Injective (germFamilyMap D W) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h (y : W) : ∃ (N : Opens X) (i : N ≤ W) (_ : y.1 ∈ N), D.res W N i a = 0 := by
    have e : germι D {y.1} W (Set.singleton_subset_iff.mpr y.2) a = 0 :=
      congrFun (congrArg Subtype.val ha) y
    obtain ⟨N, i, hN, hz⟩ := germ_eq_zero D _ _ _ a e
    exact ⟨N, i, hN rfl, hz⟩
  choose N i hy hz using h
  refine sheaf_sep hD N i (fun y hyW => Opens.mem_iSup.mpr ⟨⟨y, hyW⟩, hy ⟨y, hyW⟩⟩) a 0 ?_
  intro y
  rw [hz y, map_zero]

theorem germFamily_surjective {D : OpenModule R X} (hD : OpenSheafCondition D) (W : Opens X) :
    Function.Surjective (germFamilyMap D W) := by
  intro s
  choose V hx t ht using (s : germSections D W).property
  let N := fun y : W => W ⊓ V y
  have hN (y : W) : N y ≤ W := inf_le_left
  let b := fun y : W => D.res (V y) (N y) inf_le_right (t y)
  have germb (y : W) (z : X) (hz : z ∈ N y) :
      openGerm D (N y) z hz (b y) = (s : germSections D W).val ⟨z, hz.1⟩ :=
    (openGerm_res D (show N y ≤ V y from inf_le_right) z hz (t y)).trans
      (ht y ⟨z, hz.1⟩ hz.2).symm
  have compat (y y' : W) : D.res (N y) (N y ⊓ N y') inf_le_left (b y) =
      D.res (N y') (N y ⊓ N y') inf_le_right (b y') := by
    apply germFamily_injective hD
    apply Subtype.ext
    funext z
    change openGerm D (N y ⊓ N y') z.1 z.2 (D.res (N y) _ inf_le_left (b y)) =
      openGerm D (N y ⊓ N y') z.1 z.2 (D.res (N y') _ inf_le_right (b y'))
    exact ((openGerm_res D (show N y ⊓ N y' ≤ N y from inf_le_left) z.1 z.2 (b y)).trans
      (germb y z.1 z.2.1)).trans
      ((openGerm_res D (show N y ⊓ N y' ≤ N y' from inf_le_right) z.1 z.2 (b y')).trans
      (germb y' z.1 z.2.2)).symm
  obtain ⟨a, ha⟩ := sheaf_glue hD N hN
    (fun y hyW => Opens.mem_iSup.mpr ⟨⟨y, hyW⟩, hyW, hx ⟨y, hyW⟩⟩) b compat
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext y
  change openGerm D W y.1 y.2 a = (s : germSections D W).val y
  have hyN : y.1 ∈ N y := ⟨y.2, hx y⟩
  rw [← openGerm_res D (hN y) y.1 hyN a, ha y, germb y y.1 hyN]

/-! ### Inverse image of a sheaf to an open subspace -/

/-- The image of an open of an open subspace. -/
def img (U : Opens X) (W : Opens U) : Opens X :=
  ⟨Subtype.val '' W.1, U.2.isOpenMap_subtype_val _ W.2⟩

theorem img_le (U : Opens X) (W : Opens U) : img U W ≤ U := by
  rintro _ ⟨z, _, rfl⟩
  exact z.2

theorem img_mono (U : Opens X) {W W' : Opens U} (h : W' ≤ W) : img U W' ≤ img U W :=
  Set.image_mono (show W'.1 ⊆ W.1 from h)

theorem germι_bijective_open (E : OpenModule R X) (V : Opens X) (S : Set X) (e : V.1 = S)
    (h : S ⊆ V.1) : Function.Bijective (germι E S V h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨V', i, hS, hz⟩ := germ_eq_zero E S V h a ha
    have eV : V' = V := le_antisymm i (show V.1 ⊆ V'.1 from e ▸ hS)
    subst eV
    have : E.res V' V' i a = a := ConcreteCategory.congr_hom (E.res_id V') a
    exact this.symm.trans hz
  · intro z
    obtain ⟨V', h', a, rfl⟩ := germ_exists E S z
    have i : V ≤ V' := show V.1 ⊆ V'.1 from e.symm ▸ h'
    exact ⟨E.res V' V i a, germι_res E S i h a⟩

section Inverse

variable {E : OpenModule R X} (hE : OpenSheafCondition E) (U : Opens X)

def kappa (E : OpenModule R X) (W : Opens U) :
    E.obj (img U W) ⟶ (rawInverseOpen (openInclusion U) E).obj W :=
  germι E (openInclusion U '' W.1) (img U W) subset_rfl

theorem kappa_bijective (E : OpenModule R X) (W : Opens U) :
    Function.Bijective (kappa U E W) :=
  germι_bijective_open E _ _ rfl _

theorem kappa_res (E : OpenModule R X) {W W' : Opens U} (h : W' ≤ W) (a : E.obj (img U W)) :
    (rawInverseOpen (openInclusion U) E).res W W' h (kappa U E W a) =
      kappa U E W' (E.res (img U W) (img U W') (img_mono U h) a) := by
  have e1 : (rawInverseOpen (openInclusion U) E).res W W' h (kappa U E W a) =
      germι E (openInclusion U '' W'.1) (img U W) (img_mono U h) a :=
    ConcreteCategory.congr_hom (aroundRes_ι E
      (Set.image_mono (show W'.1 ⊆ W.1 from h)) (op ⟨img U W, subset_rfl⟩)) a
  exact e1.trans (germι_res E _ (img_mono U h) subset_rfl a).symm

include hE in
theorem raw_sheaf : OpenSheafCondition (rawInverseOpen (openInclusion U) E) := by
  intro A W s hs
  choose e he using fun a => (kappa_bijective U E (W a)).2 (s a)
  have le (a : A) : img U (W a) ≤ img U (⨆ a, W a) := img_mono U (le_iSup W a)
  have cover : img U (⨆ a, W a) ≤ ⨆ a, img U (W a) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨a, z, ha, rfl⟩
  have compat (a b : A) :
      E.res (img U (W a)) (img U (W a) ⊓ img U (W b)) inf_le_left (e a) =
      E.res (img U (W b)) (img U (W a) ⊓ img U (W b)) inf_le_right (e b) := by
    have i : img U (W a) ⊓ img U (W b) ≤ img U (W a ⊓ W b) := by
      rintro x ⟨⟨z, hz, rfl⟩, ⟨w, hw, e'⟩⟩
      have : w = z := Subtype.ext e'
      subst this
      exact ⟨w, ⟨hz, hw⟩, rfl⟩
    have h1 := hs a b
    rw [← he a, ← he b, kappa_res, kappa_res] at h1
    have h2 := (kappa_bijective U E (W a ⊓ W b)).1 h1
    have h3 := congrArg (E.res _ (img U (W a) ⊓ img U (W b)) i) h2
    have c1 := ConcreteCategory.congr_hom
      (E.res_comp _ _ _ (img_mono U (inf_le_left : W a ⊓ W b ≤ W a)) i) (e a)
    have c2 := ConcreteCategory.congr_hom
      (E.res_comp _ _ _ (img_mono U (inf_le_right : W a ⊓ W b ≤ W b)) i) (e b)
    exact c1.symm.trans (h3.trans c2)
  obtain ⟨t, ht⟩ := sheaf_glue hE (fun a => img U (W a)) le cover e compat
  refine ⟨kappa U E _ t, fun a => ?_, fun t' ht' => ?_⟩
  · rw [kappa_res, ← he a]
    exact congrArg _ (ht a)
  · obtain ⟨u, rfl⟩ := (kappa_bijective U E _).2 t'
    refine congrArg _ (sheaf_sep hE (fun a => img U (W a)) le cover u t fun a => ?_)
    have h1 := ht' a
    rw [kappa_res, ← he a] at h1
    exact ((kappa_bijective U E (W a)).1 h1).trans (ht a).symm

include hE in
theorem inverseOpenSection_bijective (W : Opens U) :
    Function.Bijective (inverseOpenSection (openInclusion U) E W (img U W) subset_rfl) := by
  have hD := raw_sheaf hE U
  have h1 := kappa_bijective U E W
  have h2 : Function.Bijective (germFamilyMap (rawInverseOpen (openInclusion U) E) W) :=
    ⟨germFamily_injective hD W, germFamily_surjective hD W⟩
  exact h2.comp h1

end Inverse

end ImplicitAtlas.Full.DR.DualSheaf
end
