import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-! Local coefficients in Pardon, Definitions A.9.9 and A.9.11.
Triviality on a closed piece means triviality of the restricted sheaf.
The descent condition on a whole closed overlap is imposed separately. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ImplicitAtlas.Full.SA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

def nerveGerm (F : HA.OpenModule R X) (U : Opens X) (x : X) (hx : x ∈ U) :
    F.obj U ⟶ HA.openStalk F x :=
  colimit.ι (HA.openAroundDiagram F {x})
    (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)

/-- Every section is locally constant in these coordinates on S, and
each constant value is locally represented by an ambient section. -/
structure StalkChart (F : HA.OpenModule R X) (S : Set X) (M : ModuleCat.{0} R) where
  coord : ∀ x, x ∈ S → (HA.openStalk F x ≅ M)
  locally : ∀ (U : Opens X) (s : F.obj U) (x : X) (h : x ∈ S) (hx : x ∈ U),
    ∃ V : Opens X, x ∈ V ∧ ∀ y (k : y ∈ S) (hy : y ∈ U), y ∈ V →
      (coord y k).hom (nerveGerm F U y hy s) =
        (coord x h).hom (nerveGerm F U x hx s)
  realized : ∀ (m : M) x, x ∈ S →
    ∃ (U : Opens X) (_ : x ∈ U) (s : F.obj U), ∀ y (k : y ∈ S) (hy : y ∈ U),
      (coord y k).hom (nerveGerm F U y hy s) = m


/-- The sections of the inverse image on S are the families of germs
which locally come from sections on ambient open sets. -/
def LocallyRepresented {F : HA.OpenModule R X} {S : Set X}
    (t : ∀ x : S, HA.openStalk F x.val) : Prop :=
  ∀ x : S, ∃ (U : Opens X) (_ : x.val ∈ U) (s : F.obj U),
    ∀ (y : S) (hy : y.val ∈ U), nerveGerm F U y.val hy s = t y

theorem StalkChart.sections_iff {F : HA.OpenModule R X} {S : Set X}
    {M : ModuleCat.{0} R} (C : StalkChart F S M)
    (t : ∀ x : S, HA.openStalk F x.val) :
    LocallyRepresented (F := F) t ↔
    ∀ x : S, ∃ V : Opens X, x.val ∈ V ∧ ∀ y : S, y.val ∈ V →
      (C.coord y.val y.property).hom (t y) = (C.coord x.val x.property).hom (t x) := by
  constructor
  · intro h x
    obtain ⟨U,hx,s,g⟩ := h x
    obtain ⟨V,hv,e⟩ := C.locally U s x.val x.property hx
    refine ⟨U ⊓ V,⟨hx,hv⟩,fun y hy => ?_⟩
    rw [← g x hx, ← g y hy.1]
    exact e y.val y.property hy.1 hy.2
  · intro h x
    obtain ⟨V,hv,e⟩ := h x
    obtain ⟨U,hx,s,g⟩ := C.realized ((C.coord x.val x.property).hom (t x)) x.val x.property
    refine ⟨U ⊓ V,⟨hx,hv⟩,F.res _ _ inf_le_left s,fun y hy => ?_⟩
    let A : HA.OpenAround ({y.val} : Set X) := ⟨U,Set.singleton_subset_iff.mpr hy.1⟩
    let B : HA.OpenAround ({y.val} : Set X) := ⟨U ⊓ V,Set.singleton_subset_iff.mpr hy⟩
    have hh : nerveGerm F (U ⊓ V) y.val hy (F.res U _ inf_le_left s) =
        nerveGerm F U y.val hy.1 s :=
      ConcreteCategory.congr_hom (colimit.w (HA.openAroundDiagram F {y.val})
        (homOfLE (show B ≤ A from (show U ⊓ V ≤ U from inf_le_left))).op) s
    rw [hh]
    apply (ConcreteCategory.bijective_of_isIso (C.coord y.val y.property).hom).1
    exact (g y.val y.property hy.1).trans (e y hy.2).symm

structure LocalModuleSheaf (R X : Type) [CommRing R] [TopologicalSpace X] where
  presheaf : HA.OpenModule R X
  sheaf : HA.OpenSheafCondition presheaf
  trivial : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : ModuleCat.{0} R),
    Nonempty (StalkChart presheaf U.1 M)

namespace ConstantSections
variable (M : ModuleCat.{0} R)

def sections (U : Opens X) : Submodule R (U → M) where
  carrier := {s | ∀ x : U, ∃ V : Opens X, x.val ∈ V ∧ ∀ y : U, y.val ∈ V → s y = s x}
  zero_mem' := fun _ => ⟨⊤, trivial, fun _ _ => rfl⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V,hv,f⟩ := hs x
    obtain ⟨W,hw,g⟩ := ht x
    exact ⟨V ⊓ W, ⟨hv,hw⟩, fun y hy => congrArg₂ (· + ·) (f y hy.1) (g y hy.2)⟩
  smul_mem' := by
    intro r s hs x
    obtain ⟨V,hv,f⟩ := hs x
    exact ⟨V,hv,fun y hy => congrArg (r • ·) (f y hy)⟩

def res (U V : Opens X) (h : V ≤ U) : sections M U →ₗ[R] sections M V where
  toFun s := ⟨fun x => s.val ⟨x.val,h x.property⟩, by
    intro x
    obtain ⟨W,hW,k⟩ := s.property ⟨x.val,h x.property⟩
    exact ⟨W,hW,fun y hy => k ⟨y.val,h y.property⟩ hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def system (X : Type) [TopologicalSpace X] : HA.OpenModule R X where
  obj U := ModuleCat.of R (sections M U)
  res U V h := ModuleCat.ofHom (res M U V h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

theorem gluing : HA.OpenSheafCondition (system M X) := by
  intro I U s hs
  let T := ⨆ i, U i
  change ∀ i, sections M (U i) at s
  have cover : ∀ x : T, ∃ i, x.val ∈ U i :=
    fun x => (Opens.mem_iSup.mp x.property)
  choose idx hidx using cover
  let t : T → M := fun x => (s (idx x)).val ⟨x.val,hidx x⟩
  have eq : ∀ (x : T) (i) (h : x.val ∈ U i), t x = (s i).val ⟨x.val,h⟩ := by
    intro x i h
    exact congrArg (fun z : sections M (U (idx x) ⊓ U i) =>
      z.val ⟨x.val, hidx x, h⟩) (hs (idx x) i)
  have ht : t ∈ sections M T := by
    intro x
    obtain ⟨W,hw,f⟩ := (s (idx x)).property ⟨x.val,hidx x⟩
    exact ⟨W ⊓ U (idx x), ⟨hw,hidx x⟩, fun y hy =>
      (eq y (idx x) hy.2).trans (f ⟨y.val,hy.2⟩ hy.1)⟩
  refine ⟨(⟨t,ht⟩ : sections M T), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext y
    exact eq ⟨y.val,le_iSup U i y.property⟩ i y.property
  · intro v hv
    apply Subtype.ext
    funext x
    exact congrArg (fun z : sections M (U (idx x)) => z.val ⟨x.val,hidx x⟩) (hv (idx x))

def eval (x : X) (U : HA.OpenAround ({x} : Set X)) :
    sections M U.val →ₗ[R] M where
  toFun s := s.val ⟨x,U.property rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def const (U : Opens X) : M →ₗ[R] sections M U where
  toFun m := ⟨fun _ => m, fun _ => ⟨⊤, trivial, fun _ _ => rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cocone (x : X) : Cocone (HA.openAroundDiagram (system M X) {x}) where
  pt := M
  ι :=
    { app := fun U => ModuleCat.ofHom (eval M x U.unop)
      naturality := by intros; rfl }

def value (x : X) : HA.openStalk (system M X) x ⟶ M :=
  colimit.desc _ (cocone M x)

theorem value_germ (U : Opens X) (x : X) (h : x ∈ U) (s : sections M U) :
    value M x (nerveGerm (system M X) U x h s) = s.val ⟨x,h⟩ := by
  exact ConcreteCategory.congr_hom (colimit.ι_desc (cocone M x)
    (op ⟨U,Set.singleton_subset_iff.mpr h⟩)) s


theorem restrict_germ {U V : Opens X} (i : V ≤ U) (x : X) (h : x ∈ V)
    (s : sections M U) :
    nerveGerm (system M X) V x h (res M U V i s) =
      nerveGerm (system M X) U x (i h) s := by
  let A : HA.OpenAround ({x} : Set X) := ⟨U,Set.singleton_subset_iff.mpr (i h)⟩
  let B : HA.OpenAround ({x} : Set X) := ⟨V,Set.singleton_subset_iff.mpr h⟩
  exact ConcreteCategory.congr_hom
    (colimit.w (HA.openAroundDiagram (system M X) {x}) (homOfLE (show B ≤ A from i)).op) s

theorem germ_constant (U : Opens X) (x : X) (h : x ∈ U) (s : sections M U) :
    nerveGerm (system M X) U x h s =
      nerveGerm (system M X) ⊤ x trivial (const M ⊤ (s.val ⟨x,h⟩)) := by
  obtain ⟨W,hw,g⟩ := s.property ⟨x,h⟩
  let V := U ⊓ W
  have hx : x ∈ V := ⟨h,hw⟩
  have e : res M U V inf_le_left s = res M ⊤ V le_top (const M ⊤ (s.val ⟨x,h⟩)) := by
    apply Subtype.ext
    funext y
    exact g ⟨y.val,y.property.1⟩ y.property.2
  exact (restrict_germ M (show V ≤ U from inf_le_left) x hx s).symm.trans
    ((congrArg (fun z : sections M V => nerveGerm (system M X) V x hx z) e).trans
    (restrict_germ M (show V ≤ ⊤ from le_top) x hx _))

def stalkIso (x : X) : HA.openStalk (system M X) x ≅ M where
  hom := value M x
  inv := ModuleCat.ofHom (const M ⊤) ≫ nerveGerm (system M X) ⊤ x trivial
  hom_inv_id := by
    apply colimit.hom_ext
    intro U
    let h : x ∈ U.unop.val := U.unop.property rfl
    ext s
    change nerveGerm (system M X) ⊤ x trivial (const M ⊤
      (value M x (nerveGerm (system M X) U.unop.val x h s))) =
        nerveGerm (system M X) U.unop.val x h s
    rw [value_germ]
    exact (germ_constant M _ x h s).symm
  inv_hom_id := by
    ext m
    exact value_germ M ⊤ x trivial (const M ⊤ m)

def chart (S : Set X) : StalkChart (system M X) S M where
  coord x _ := stalkIso M x
  locally := by
    intro U s x _ hx
    change sections M U at s
    obtain ⟨V,hv,f⟩ := s.property ⟨x,hx⟩
    refine ⟨V,hv,fun y _ hy hyv => ?_⟩
    exact (value_germ M _ y hy s).trans
      ((f ⟨y,hy⟩ hyv).trans (value_germ M _ x hx s).symm)
  realized := fun m _ _ => ⟨⊤,trivial,const M ⊤ m,
    fun y _ hy => value_germ M ⊤ y hy (const M ⊤ m)⟩

def constantSheaf (X : Type) [TopologicalSpace X] : LocalModuleSheaf R X :=
  ⟨system M X, gluing M, fun _ => ⟨⊤,trivial,M,⟨chart M _⟩⟩⟩

end ConstantSections

/-- A descent datum. Pointwise changes of frame must be constant on the
entire closed overlap, including across its connected components. -/
structure AdaptedPartition (R X : Type) [CommRing R] [TopologicalSpace X] where
  coeff : LocalModuleSheaf R X
  base : Pieces X
  model : ↥base.parts → ModuleCat.{0} R
  chart : ∀ a : ↥base.parts, StalkChart coeff.presheaf (closure a.val) (model a)
  descent : ∀ a b x y (ha : x ∈ closure a.val) (hb : x ∈ closure b.val)
    (ka : y ∈ closure a.val) (kb : y ∈ closure b.val),
    ((chart a).coord x ha).symm ≪≫ (chart b).coord x hb =
    ((chart a).coord y ka).symm ≪≫ (chart b).coord y kb

namespace AdaptedPartition
variable (A : AdaptedPartition R X)
abbrev Refines := {P : Pieces X // A.base ≤ P}

def forget : A.Refines →o Pieces X := ⟨Subtype.val, fun _ _ h => h⟩

theorem cofinal : CofinalIndices A.forget := fun Q =>
  ⟨⟨A.base.commonRefinement Q, Pieces.le_commonRefinement_left _ _⟩,
    Pieces.le_commonRefinement_right _ _⟩

theorem directed : DirectedIndices A.Refines :=
  ⟨⟨⟨A.base, le_rfl⟩⟩,fun V W =>
    ⟨⟨V.val.commonRefinement W.val,V.property.trans (Pieces.le_commonRefinement_left _ _)⟩,
      Pieces.le_commonRefinement_left _ _,Pieces.le_commonRefinement_right _ _⟩⟩

def key (P : A.Refines) (v : ↥P.val.parts) := Pieces.coarseOf P.property v

theorem incl (P : A.Refines) (v : ↥P.val.parts) :
    closure v.val ⊆ closure (A.key P v).val :=
  closure_mono (Pieces.subset_coarseOf P.property v)

def change (a b : ↥A.base.parts) (h : (closure a.val ∩ closure b.val).Nonempty) :
    A.model a ≅ A.model b :=
  ((A.chart a).coord h.choose h.choose_spec.1).symm ≪≫ (A.chart b).coord h.choose h.choose_spec.2

theorem change_at (a b : ↥A.base.parts) (x : X) (ha : x ∈ closure a.val)
    (hb : x ∈ closure b.val) :
    A.change a b ⟨x,ha,hb⟩ =
      ((A.chart a).coord x ha).symm ≪≫ (A.chart b).coord x hb :=
  A.descent a b _ x _ _ ha hb

def transport (P : A.Refines) : NerveTransport R P.val where
  fiber v := A.model (A.key P v)
  edge v w h := A.change (A.key P v) (A.key P w)
    ⟨h.choose,A.incl P v h.choose_spec.1,A.incl P w h.choose_spec.2⟩
  unit := by
    intro v h
    exact Iso.ext (Iso.inv_hom_id _)
  triangle := by
    intro v w u x hv hw hu
    dsimp only
    rw [A.change_at _ _ x (A.incl P v hv) (A.incl P w hw),
      A.change_at _ _ x (A.incl P w hw) (A.incl P u hu),
      A.change_at _ _ x (A.incl P v hv) (A.incl P u hu)]
    simp


variable {V W Z : A.Refines}

theorem key_refine (h : V ≤ W) (v : ↥W.val.parts) (hv : v.val.Nonempty) :
    A.key W v = A.key V ((NerveArrow.refine (show V.val ≤ W.val from h)).vertex v) := by
  obtain ⟨x,hx⟩ := hv
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp (A.base.pairwiseDisjoint (A.key W v).2
    (A.key V ((NerveArrow.refine (show V.val ≤ W.val from h)).vertex v)).2 ne)
    (Pieces.subset_coarseOf W.property v hx)
    (Pieces.subset_coarseOf V.property _ (Pieces.subset_coarseOf (show V.val ≤ W.val from h) v hx))

/-- Compare two copies of the same model. The zero branch only ever occurs
outside the nerve, e.g. at an empty piece in a common refinement. -/
def identify (a b : ↥A.base.parts) : A.model a ⟶ A.model b := by
  classical
  exact if e : a = b then eqToHom (congrArg A.model e) else 0

theorem identify_eq {a b : ↥A.base.parts} (e : a = b) :
    A.identify a b = eqToHom (congrArg A.model e) := by
  classical
  exact dif_pos e

theorem identify_change (a b c d : ↥A.base.parts) (e : a = c) (f : b = d)
    (h : (closure a.val ∩ closure b.val).Nonempty)
    (k : (closure c.val ∩ closure d.val).Nonempty) :
    (A.change a b h).hom ≫ A.identify b d =
      A.identify a c ≫ (A.change c d k).hom := by
  subst c d
  rw [A.identify_eq (rfl : b = b), A.identify_eq (rfl : a = a)]
  simp

theorem vertex_nonempty {P : Pieces X} (v : ↥P.parts) {x : X}
    (h : x ∈ closure v.val) : v.val.Nonempty := by
  by_contra e
  rw [Set.not_nonempty_iff_eq_empty.mp e,closure_empty] at h
  exact h

def step (h : V ≤ W) :
    TransportMap (NerveArrow.refine (show V.val ≤ W.val from h))
      (A.transport W) (A.transport V) where
  app v := A.identify (A.key W v)
    (A.key V ((NerveArrow.refine (show V.val ≤ W.val from h)).vertex v))
  naturality := by
    intro v w g k
    exact A.identify_change _ _ _ _
      (A.key_refine h v (vertex_nonempty v g.choose_spec.1))
      (A.key_refine h w (vertex_nonempty w g.choose_spec.2))
      ⟨g.choose,A.incl W v g.choose_spec.1,A.incl W w g.choose_spec.2⟩
      ⟨k.choose,A.incl V _ k.choose_spec.1,A.incl V _ k.choose_spec.2⟩

theorem step_app (h : V ≤ W) (v : ↥W.val.parts) (hv : v.val.Nonempty) :
    (A.step h).app v = eqToHom (congrArg A.model (A.key_refine h v hv)) :=
  A.identify_eq (A.key_refine h v hv)

theorem coarse_id {P : Pieces X} (v : ↥P.parts) (hv : v.val.Nonempty) :
    v = Pieces.coarseOf (show P ≤ P from le_rfl) v :=
  NerveArrow.agree_over (NerveArrow.identity P) (NerveArrow.refine (show P ≤ P from le_rfl))
    id (fun _ _ hx => hx) (fun a _ hx => Pieces.subset_coarseOf (show P ≤ P from le_rfl) a hx) v hv

theorem coarse_comp {P Q T : Pieces X} (h : P ≤ Q) (k : Q ≤ T)
    (v : ↥T.parts) (hv : v.val.Nonempty) :
    Pieces.coarseOf h (Pieces.coarseOf k v) = Pieces.coarseOf (h.trans k) v :=
  NerveArrow.agree_over ((NerveArrow.refine k).comp (NerveArrow.refine h))
    (NerveArrow.refine (h.trans k)) id
    (fun a _ hx => Pieces.subset_coarseOf h _ (Pieces.subset_coarseOf k a hx))
    (fun a _ hx => Pieces.subset_coarseOf (h.trans k) a hx) v hv

theorem step_id (v : ↥V.val.parts) (hv : v.val.Nonempty) :
    (A.step (show V ≤ V from le_rfl)).app v =
      eqToHom (congrArg (A.transport V).fiber (coarse_id v hv)) :=
  A.step_app _ _ hv

theorem step_comp (h : V ≤ W) (k : W ≤ Z) (v : ↥Z.val.parts) (hv : v.val.Nonempty) :
    (A.step k).app v ≫ (A.step h).app (Pieces.coarseOf (show W.val ≤ Z.val from k) v) ≫
      eqToHom (congrArg (A.transport V).fiber
        (coarse_comp (show V.val ≤ W.val from h) (show W.val ≤ Z.val from k) v hv)) =
      (A.step (h.trans k)).app v := by
  rw [A.step_app k v hv, A.step_app h _ (hv.mono (Pieces.subset_coarseOf
    (show W.val ≤ Z.val from k) v)), A.step_app (h.trans k) v hv]
  simp only [eqToHom_trans]

/-- Existence of a partition with descending frames. This is a separate
statement, not input to the local system. -/
def Existence (F : LocalModuleSheaf R X) : Prop :=
  ∃ B : AdaptedPartition R X, B.coeff = F

/-- The two induced sets of constant sections agree on each finer closed
piece if a single isomorphism compares their coordinates throughout it. -/
def CompareOn (B : AdaptedPartition R X) (e : A.coeff = B.coeff)
    (P : Pieces X) (h : A.base ≤ P) (k : B.base ≤ P) : Prop :=
  ∀ v : ↥P.parts, v.val.Nonempty →
    ∃ i : A.model (A.key ⟨P,h⟩ v) ≅ B.model (B.key ⟨P,k⟩ v),
    ∀ x (hx : x ∈ closure v.val),
      (A.chart _).coord x (A.incl ⟨P,h⟩ v hx) ≪≫ i =
        eqToIso (congrArg (fun F : LocalModuleSheaf R X => HA.openStalk F.presheaf x) e) ≪≫
          (B.chart _).coord x (B.incl ⟨P,k⟩ v hx)

def Comparable (B : AdaptedPartition R X) (e : A.coeff = B.coeff) : Prop :=
  ∃ (P : Pieces X) (h : A.base ≤ P) (k : B.base ≤ P), A.CompareOn B e P h k

end AdaptedPartition


def indiscretePieces (X : Type) : Pieces X where
  parts := {Set.univ}
  pairwiseDisjoint := by
    intro E h F k ne
    exact (ne ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp k).symm)).elim
  covers x := ⟨Set.univ,Finset.mem_singleton_self _,Set.mem_univ _⟩

def constantAdaptation (R X : Type) [CommRing R] [TopologicalSpace X]
    (M : ModuleCat.{0} R) : AdaptedPartition R X where
  coeff := ConstantSections.constantSheaf M X
  base := indiscretePieces X
  model _ := M
  chart _ := ConstantSections.chart M _
  descent := by
    intro a b x y ha hb ka kb
    change (ConstantSections.stalkIso M x).symm ≪≫ ConstantSections.stalkIso M x =
      (ConstantSections.stalkIso M y).symm ≪≫ ConstantSections.stalkIso M y
    simp


theorem constantAdaptation_edge (M : ModuleCat.{0} R) (P : (constantAdaptation R X M).Refines)
    (a b : ↥P.val.parts) (h : (closure a.val ∩ closure b.val).Nonempty) :
    ((constantAdaptation R X M).transport P).edge a b h = Iso.refl M := by
  exact Iso.ext (Iso.inv_hom_id _)

theorem constantAdaptation_step (M : ModuleCat.{0} R) {V W : (constantAdaptation R X M).Refines}
    (h : V ≤ W) (v : ↥W.val.parts) (hv : v.val.Nonempty) :
    ((constantAdaptation R X M).step h).app v = 𝟙 M :=
  (constantAdaptation R X M).step_app h v hv

/-- The issue of finding descending data is independent of their use.
No claim of simultaneous constancy for an infinite family of sections. -/
def AdaptationExistenceStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : LocalModuleSheaf R X, AdaptedPartition.Existence F

def AdaptationComparisonStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (A B : AdaptedPartition R X) (e : A.coeff = B.coeff), A.Comparable B e

end ImplicitAtlas.Full.SA
end
