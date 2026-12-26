import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush.Basic

/-!
# Pardon Def. A.9.11 · restriction of a local system to a subspace

Pardon, arXiv:1309.2370v6, Def. A.9.11, pp. 132–133: the relative theory of a pair `(X, Z)` uses
the restriction of the coefficient sheaf to `Z`.  Its sections over an open `U ⊆ Z` are the
families of germs which locally come from sections on opens of `X`
(`StalkChart.sections_iff` describes them in a chart).  Its stalks are the stalks of the original
sheaf, so charts, the descent datum and the lift of the inclusion are inherited.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem germ_res (F : HA.OpenModule R X) {U V : Opens X} (i : V ≤ U) (x : X) (h : x ∈ V)
    (s : F.obj U) : nerveGerm F V x h (F.res U V i s) = nerveGerm F U x (i h) s := by
  let A : HA.OpenAround ({x} : Set X) := ⟨U, Set.singleton_subset_iff.mpr (i h)⟩
  let B : HA.OpenAround ({x} : Set X) := ⟨V, Set.singleton_subset_iff.mpr h⟩
  exact ConcreteCategory.congr_hom
    (colimit.w (HA.openAroundDiagram F {x}) (homOfLE (show B ≤ A from i)).op) s

variable (F : HA.OpenModule R X) (Z : Set X)

def trace (W : Opens X) : Opens ↥Z :=
  ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val⟩

/-- Sections of the inverse image of `F` on `Z`. -/
def traceSections (U : Opens ↥Z) : Submodule R (∀ y : U, HA.openStalk F y.val.val) where
  carrier := {t | ∀ x : U, ∃ (W : Opens X) (_ : x.val.val ∈ W) (s : F.obj W),
    ∀ (y : U) (hy : y.val.val ∈ W), nerveGerm F W y.val.val hy s = t y}
  zero_mem' := fun x => ⟨⊤, trivial, 0, fun y _ => map_zero _⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨W, hw, a, f⟩ := hs x
    obtain ⟨V, hv, b, g⟩ := ht x
    refine ⟨W ⊓ V, ⟨hw, hv⟩, F.res W _ inf_le_left a + F.res V _ inf_le_right b,
      fun y hy => ?_⟩
    refine (map_add _ _ _).trans ?_
    exact congrArg₂ (· + ·) ((germ_res F _ _ _ _).trans (f y hy.1))
      ((germ_res F _ _ _ _).trans (g y hy.2))
  smul_mem' := by
    intro r t ht x
    obtain ⟨W, hw, a, f⟩ := ht x
    refine ⟨W, hw, r • a, fun y hy => ?_⟩
    exact (map_smul _ _ _).trans (congrArg (r • ·) (f y hy))

def traceRes (U V : Opens ↥Z) (h : V ≤ U) : traceSections F Z U →ₗ[R] traceSections F Z V where
  toFun t := ⟨fun y => t.val ⟨y.val, h y.property⟩, by
    intro x
    obtain ⟨W, hw, s, f⟩ := t.property ⟨x.val, h x.property⟩
    exact ⟨W, hw, s, fun y hy => f ⟨y.val, h y.property⟩ hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def traceSystem : HA.OpenModule R ↥Z where
  obj U := ModuleCat.of R (traceSections F Z U)
  res U V h := ModuleCat.ofHom (traceRes F Z U V h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

theorem traceSystem_sheaf : HA.OpenSheafCondition (traceSystem F Z) := by
  intro I U s hs
  change ∀ i, traceSections F Z (U i) at s
  have cover : ∀ x : (⨆ i, U i : Opens ↥Z), ∃ i, x.val ∈ U i :=
    fun x => (Opens.mem_iSup.mp x.property)
  choose idx hidx using cover
  let t : ∀ x : (⨆ i, U i : Opens ↥Z), HA.openStalk F x.val.val :=
    fun x => (s (idx x)).val ⟨x.val, hidx x⟩
  have eq : ∀ (x : (⨆ i, U i : Opens ↥Z)) (i) (h : x.val ∈ U i), t x = (s i).val ⟨x.val, h⟩ := by
    intro x i h
    exact congrArg (fun z : traceSections F Z (U (idx x) ⊓ U i) =>
      z.val ⟨x.val, hidx x, h⟩) (hs (idx x) i)
  have ht : t ∈ traceSections F Z (⨆ i, U i) := by
    intro x
    obtain ⟨W, hw, a, f⟩ := (s (idx x)).property ⟨x.val, hidx x⟩
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp (U (idx x)).isOpen
    have mem : ∀ z : ↥Z, z.val ∈ O ↔ z ∈ U (idx x) := fun z => by
      change z ∈ Subtype.val ⁻¹' O ↔ z ∈ (U (idx x) : Set ↥Z)
      rw [hOU]
    refine ⟨W ⊓ ⟨O, hO⟩, ⟨hw, (mem _).mpr (hidx x)⟩, F.res W _ inf_le_left a, fun y hy => ?_⟩
    have hy' : y.val ∈ U (idx x) := (mem _).mp hy.2
    rw [eq y (idx x) hy']
    exact (germ_res F _ _ _ _).trans (f ⟨y.val, hy'⟩ hy.1)
  refine ⟨(⟨t, ht⟩ : traceSections F Z (⨆ i, U i)), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext y
    exact eq ⟨y.val, le_iSup U i y.property⟩ i y.property
  · intro v hv
    apply Subtype.ext
    funext x
    exact congrArg (fun z : traceSections F Z (U (idx x)) => z.val ⟨x.val, hidx x⟩) (hv (idx x))

/-- The sections on the trace of an ambient open given by an ambient section. -/
def traceOf (W : Opens X) : F.obj W →ₗ[R] traceSections F Z (trace Z W) where
  toFun s := ⟨fun y => nerveGerm F W y.val.val y.property s, fun _ =>
    ⟨W, by
      rename_i x
      exact x.property, s, fun _ _ => rfl⟩⟩
  map_add' a b := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun _ => map_smul _ _ _)

def stalkEval (z : ↥Z) (U : HA.OpenAround ({z} : Set ↥Z)) :
    traceSections F Z U.val →ₗ[R] HA.openStalk F z.val where
  toFun t := t.val ⟨z, U.property rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def valueCocone (z : ↥Z) : Cocone (HA.openAroundDiagram (traceSystem F Z) {z}) where
  pt := HA.openStalk F z.val
  ι :=
    { app := fun U => ModuleCat.ofHom (stalkEval F Z z U.unop)
      naturality := by intros; rfl }

def stalkValue (z : ↥Z) : HA.openStalk (traceSystem F Z) z ⟶ HA.openStalk F z.val :=
  colimit.desc _ (valueCocone F Z z)

theorem stalkValue_germ (z : ↥Z) (U : Opens ↥Z) (h : z ∈ U) (t : traceSections F Z U) :
    stalkValue F Z z (nerveGerm (traceSystem F Z) U z h t) = t.val ⟨z, h⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (valueCocone F Z z)
    (op ⟨U, Set.singleton_subset_iff.mpr h⟩)) t

def backCocone (z : ↥Z) : Cocone (HA.openAroundDiagram F {z.val}) where
  pt := HA.openStalk (traceSystem F Z) z
  ι :=
    { app := fun W => ModuleCat.ofHom (traceOf F Z W.unop.val) ≫
        nerveGerm (traceSystem F Z) (trace Z W.unop.val) z (W.unop.property rfl)
      naturality := by
        intro W V f
        have hVW : V.unop.val ≤ W.unop.val := leOfHom f.unop
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        change nerveGerm (traceSystem F Z) (trace Z V.unop.val) z (V.unop.property rfl)
            (traceOf F Z V.unop.val (F.res W.unop.val V.unop.val hVW s)) =
          nerveGerm (traceSystem F Z) (trace Z W.unop.val) z (W.unop.property rfl)
            (traceOf F Z W.unop.val s)
        have hle : trace Z V.unop.val ≤ trace Z W.unop.val := fun y hy => hVW hy
        have e : traceOf F Z V.unop.val (F.res W.unop.val V.unop.val hVW s) =
            (traceSystem F Z).res _ _ hle (traceOf F Z W.unop.val s) := by
          apply Subtype.ext
          funext y
          exact germ_res F _ _ _ _
        rw [e]
        exact germ_res (traceSystem F Z) hle z _ _ }

def stalkBack (z : ↥Z) : HA.openStalk F z.val ⟶ HA.openStalk (traceSystem F Z) z :=
  colimit.desc _ (backCocone F Z z)

theorem stalkBack_germ (z : ↥Z) (W : Opens X) (h : z.val ∈ W) (s : F.obj W) :
    stalkBack F Z z (nerveGerm F W z.val h s) =
      nerveGerm (traceSystem F Z) (trace Z W) z h (traceOf F Z W s) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (backCocone F Z z)
    (op ⟨W, Set.singleton_subset_iff.mpr h⟩)) s

/-- The stalks of the inverse image are the stalks of `F`. -/
def traceStalk (z : ↥Z) : HA.openStalk (traceSystem F Z) z ≅ HA.openStalk F z.val where
  hom := stalkValue F Z z
  inv := stalkBack F Z z
  hom_inv_id := by
    apply colimit.hom_ext
    intro U
    have h : z ∈ U.unop.val := U.unop.property rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change stalkBack F Z z (stalkValue F Z z (nerveGerm (traceSystem F Z) U.unop.val z h t)) =
      nerveGerm (traceSystem F Z) U.unop.val z h t
    rw [stalkValue_germ]
    change traceSections F Z U.unop.val at t
    obtain ⟨W, hw, s, f⟩ := t.property ⟨z, h⟩
    rw [← f ⟨z, h⟩ hw, stalkBack_germ]
    have h1 : U.unop.val ⊓ trace Z W ≤ U.unop.val := inf_le_left
    have h2 : U.unop.val ⊓ trace Z W ≤ trace Z W := inf_le_right
    have e : (traceSystem F Z).res _ _ h1 t = (traceSystem F Z).res _ _ h2 (traceOf F Z W s) := by
      apply Subtype.ext
      funext y
      exact (f ⟨y.val, y.property.1⟩ y.property.2).symm
    have hz : z ∈ U.unop.val ⊓ trace Z W := ⟨h, hw⟩
    exact (germ_res (traceSystem F Z) h2 z hz _).symm.trans
      ((congrArg (nerveGerm (traceSystem F Z) _ z hz) e.symm).trans
      (germ_res (traceSystem F Z) h1 z hz _))
  inv_hom_id := by
    apply colimit.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have h : z.val ∈ W.unop.val := W.unop.property rfl
    change stalkValue F Z z (stalkBack F Z z (nerveGerm F W.unop.val z.val h s)) =
      nerveGerm F W.unop.val z.val h s
    rw [stalkBack_germ, stalkValue_germ]
    rfl

variable {F Z}

/-- A chart of `F` gives a chart of the inverse image. -/
def traceChart {S : Set X} {M : ModuleCat.{0} R} (C : StalkChart F S M) (T : Set ↥Z)
    (hT : ∀ z ∈ T, z.val ∈ S) : StalkChart (traceSystem F Z) T M where
  coord z hz := traceStalk F Z z ≪≫ C.coord z.val (hT z hz)
  locally := by
    intro U t x hx hxU
    change traceSections F Z U at t
    obtain ⟨W, hw, s, f⟩ := t.property ⟨x, hxU⟩
    obtain ⟨V, hv, e⟩ := C.locally W s x.val (hT x hx) hw
    refine ⟨trace Z (V ⊓ W), ⟨hv, hw⟩, fun y hy hyU hyV => ?_⟩
    change (C.coord y.val (hT y hy)).hom (stalkValue F Z y (nerveGerm (traceSystem F Z) U y hyU t))
      = (C.coord x.val (hT x hx)).hom (stalkValue F Z x (nerveGerm (traceSystem F Z) U x hxU t))
    rw [stalkValue_germ, stalkValue_germ, ← f ⟨y, hyU⟩ hyV.2, ← f ⟨x, hxU⟩ hw]
    exact e y.val (hT y hy) hyV.2 hyV.1
  realized := by
    intro m x hx
    obtain ⟨W, hw, s, f⟩ := C.realized m x.val (hT x hx)
    refine ⟨trace Z W, hw, traceOf F Z W s, fun y hy hyW => ?_⟩
    change (C.coord y.val (hT y hy)).hom (stalkValue F Z y
      (nerveGerm (traceSystem F Z) (trace Z W) y hyW (traceOf F Z W s))) = m
    rw [stalkValue_germ]
    exact f y.val (hT y hy) hyW

/-- The inverse image of a local system. -/
def traceSheaf (L : LocalModuleSheaf R X) (Z : Set X) : LocalModuleSheaf R ↥Z where
  presheaf := traceSystem L.presheaf Z
  sheaf := traceSystem_sheaf L.presheaf Z
  trivial z := by
    obtain ⟨W, hz, M, ⟨C⟩⟩ := L.trivial z.val
    exact ⟨trace Z W, hz, M, ⟨traceChart C _ (fun _ h => h)⟩⟩

section Partition

variable (A : AdaptedPartition R X) (Z : Set X)

theorem mem_restrict (Q : Pieces X) (a : ↥(Pieces.restrict Z Q).parts) :
    ∃ E : ↥Q.parts, (Subtype.val : ↥Z → X) ⁻¹' E.val = a.val := by
  classical
  obtain ⟨E, hE, h⟩ := Finset.mem_image.mp a.property
  exact ⟨⟨E, hE⟩, h⟩

/-- A piece of `Q` with the given trace. -/
def pieceOf (Q : Pieces X) (a : ↥(Pieces.restrict Z Q).parts) : ↥Q.parts :=
  (mem_restrict Z Q a).choose

theorem pieceOf_spec (Q : Pieces X) (a : ↥(Pieces.restrict Z Q).parts) :
    (Subtype.val : ↥Z → X) ⁻¹' (pieceOf Z Q a).val = a.val :=
  (mem_restrict Z Q a).choose_spec

theorem closure_pieceOf (Q : Pieces X) (a : ↥(Pieces.restrict Z Q).parts) (z : ↥Z)
    (h : z ∈ closure a.val) : z.val ∈ closure (pieceOf Z Q a).val := by
  rw [← pieceOf_spec Z Q a] at h
  exact continuous_subtype_val.closure_preimage_subset _ h

theorem symm_trans_cancel.{u, v} {C : Type u} [Category.{v} C] {a b c d : C} (e : a ≅ b) (f : b ≅ c)
    (g : b ≅ d) : (e ≪≫ f).symm ≪≫ (e ≪≫ g) = f.symm ≪≫ g := by
  apply Iso.ext
  simp

/-- The chart of a restricted piece. -/
def restrictedChart (a : ↥(Pieces.restrict Z A.base).parts) :
    StalkChart (traceSheaf A.coeff Z).presheaf (closure a.val) (A.model (pieceOf Z A.base a)) :=
  traceChart (A.chart (pieceOf Z A.base a)) (closure a.val)
    (fun z h => closure_pieceOf Z A.base a z h)

/-- The restriction of an adapted partition to a subspace. -/
def restrictedAdaptation : AdaptedPartition R ↥Z where
  coeff := traceSheaf A.coeff Z
  base := Pieces.restrict Z A.base
  model a := A.model (pieceOf Z A.base a)
  chart := restrictedChart A Z
  descent := by
    intro a b x y ha hb ka kb
    refine (symm_trans_cancel _ _ _).trans (Eq.trans ?_ (symm_trans_cancel _ _ _).symm)
    exact A.descent _ _ x.val y.val _ _ _ _

theorem restricted_change (a b : ↥(Pieces.restrict Z A.base).parts)
    (h : (closure a.val ∩ closure b.val).Nonempty)
    (k : (closure (pieceOf Z A.base a).val ∩ closure (pieceOf Z A.base b).val).Nonempty) :
    (restrictedAdaptation A Z).change a b h =
      A.change (pieceOf Z A.base a) (pieceOf Z A.base b) k := by
  obtain ⟨x, ha, hb⟩ := h
  rw [(restrictedAdaptation A Z).change_at a b x ha hb,
    A.change_at _ _ x.val (closure_pieceOf Z A.base a x ha) (closure_pieceOf Z A.base b x hb)]
  exact symm_trans_cancel _ _ _

theorem restricted_identify_change (a b : ↥(Pieces.restrict Z A.base).parts)
    (c d : ↥A.base.parts) (e : pieceOf Z A.base a = c) (f : pieceOf Z A.base b = d)
    (h : (closure a.val ∩ closure b.val).Nonempty)
    (k : (closure (pieceOf Z A.base a).val ∩ closure (pieceOf Z A.base b).val).Nonempty)
    (k' : (closure c.val ∩ closure d.val).Nonempty) :
    ((restrictedAdaptation A Z).change a b h).hom ≫ A.identify (pieceOf Z A.base b) d =
      A.identify (pieceOf Z A.base a) c ≫ (A.change c d k').hom := by
  refine (congrArg (fun m : A.model (pieceOf Z A.base a) ≅ A.model (pieceOf Z A.base b) =>
    m.hom ≫ A.identify (pieceOf Z A.base b) d) (restricted_change A Z a b h k)).trans ?_
  exact A.identify_change _ _ _ _ e f k k'

/-- The inclusion on the nerves. -/
def inclusionArrow (Q : A.Refines) : NerveArrow (Pieces.restrict Z Q.val) Q.val :=
  NerveArrow.over (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, X)) (pieceOf Z Q.val)
    (fun v x hx => by
      rw [← pieceOf_spec Z Q.val v] at hx
      exact hx)

theorem inclusionArrow_over (Q : A.Refines) (v : ↥(Pieces.restrict Z Q.val).parts) :
    Set.MapsTo (Subtype.val : ↥Z → X) v.val ((inclusionArrow A Z Q).vertex v).val := by
  intro x hx
  rw [← pieceOf_spec Z Q.val v] at hx
  exact hx

theorem key_pieceOf (Q : A.Refines) (v : ↥(Pieces.restrict Z Q.val).parts)
    (hv : v.val.Nonempty) :
    pieceOf Z A.base ((restrictedAdaptation A Z).key (AdaptedPartition.restrictSource R A Z Q) v)
      = A.key Q ((inclusionArrow A Z Q).vertex v) := by
  obtain ⟨x, hx⟩ := hv
  have h1 : x ∈ ((restrictedAdaptation A Z).key
      (AdaptedPartition.restrictSource R A Z Q) v).val :=
    Pieces.subset_coarseOf (AdaptedPartition.restrictSource R A Z Q).property v hx
  rw [← pieceOf_spec Z A.base] at h1
  have h2 : x.val ∈ (A.key Q ((inclusionArrow A Z Q).vertex v)).val :=
    Pieces.subset_coarseOf Q.property _ (inclusionArrow_over A Z Q v hx)
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp (A.base.pairwiseDisjoint (pieceOf Z A.base _).2
    (A.key Q _).2 ne) h1 h2

/-- The coefficient maps of the inclusion are the identifications of the models. -/
def inclusionPush (Q : A.Refines) :
    TransportMap (inclusionArrow A Z Q)
      ((restrictedAdaptation A Z).transport (AdaptedPartition.restrictSource R A Z Q))
      (A.transport Q) where
  app v := A.identify
    (pieceOf Z A.base ((restrictedAdaptation A Z).key (AdaptedPartition.restrictSource R A Z Q) v))
    (A.key Q ((inclusionArrow A Z Q).vertex v))
  naturality v w g k := by
    have hv : v.val.Nonempty := AdaptedPartition.vertex_nonempty v g.choose_spec.1
    have hw : w.val.Nonempty := AdaptedPartition.vertex_nonempty w g.choose_spec.2
    have c : (closure (pieceOf Z A.base ((restrictedAdaptation A Z).key
          (AdaptedPartition.restrictSource R A Z Q) v)).val ∩
        closure (pieceOf Z A.base ((restrictedAdaptation A Z).key
          (AdaptedPartition.restrictSource R A Z Q) w)).val).Nonempty := by
      obtain ⟨x, hxv, hxw⟩ := g
      exact ⟨x.val,
        closure_pieceOf Z A.base _ x
          ((restrictedAdaptation A Z).incl (AdaptedPartition.restrictSource R A Z Q) v hxv),
        closure_pieceOf Z A.base _ x
          ((restrictedAdaptation A Z).incl (AdaptedPartition.restrictSource R A Z Q) w hxw)⟩
    have c' : (closure (A.key Q ((inclusionArrow A Z Q).vertex v)).val ∩
        closure (A.key Q ((inclusionArrow A Z Q).vertex w)).val).Nonempty := by
      obtain ⟨y, hyv, hyw⟩ := k
      exact ⟨y, A.incl Q _ hyv, A.incl Q _ hyw⟩
    exact restricted_identify_change A Z _ _ _ _ (key_pieceOf A Z Q v hv)
      (key_pieceOf A Z Q w hw) _ c c'

/-- The lift of the inclusion over the restriction of refinements. -/
def inclusionLift : LocalLift R (restrictedAdaptation A Z) A
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, X))
    (AdaptedPartition.restrictSource R A Z) where
  arrow Q := inclusionArrow A Z Q
  over Q v := inclusionArrow_over A Z Q v
  push Q := inclusionPush A Z Q
  coherent := by
    intro Q Q' h
    refine Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush.transportSquare R
      ((restrictedAdaptation A Z).step ((AdaptedPartition.restrictSource R A Z).mono h))
      (A.step h) (inclusionPush A Z Q') (inclusionPush A Z Q) ?_ ?_
    · intro x hx
      refine NerveArrow.agree_over
        ((NerveArrow.refine (show Pieces.restrict Z Q.val ≤ Pieces.restrict Z Q'.val from
          (AdaptedPartition.restrictSource R A Z).mono h)).comp (inclusionArrow A Z Q))
        ((inclusionArrow A Z Q').comp (NerveArrow.refine (show Q.val ≤ Q'.val from h)))
        (Subtype.val : ↥Z → X) ?_ ?_ x hx
      · intro v y hy
        exact inclusionArrow_over A Z Q _ (Pieces.subset_coarseOf
          (show Pieces.restrict Z Q.val ≤ Pieces.restrict Z Q'.val from
            (AdaptedPartition.restrictSource R A Z).mono h) v hy)
      · intro v y hy
        exact Pieces.subset_coarseOf (show Q.val ≤ Q'.val from h) _
          (inclusionArrow_over A Z Q' v hy)
    · intro x hx
      have hxa : ((NerveArrow.refine (show Pieces.restrict Z Q.val ≤ Pieces.restrict Z Q'.val from
          (AdaptedPartition.restrictSource R A Z).mono h)).vertex x).val.Nonempty :=
        hx.mono (Pieces.subset_coarseOf
          (show Pieces.restrict Z Q.val ≤ Pieces.restrict Z Q'.val from
            (AdaptedPartition.restrictSource R A Z).mono h) x)
      have hxb : ((inclusionArrow A Z Q').vertex x).val.Nonempty :=
        (hx.image (Subtype.val : ↥Z → X)).mono
          (Set.image_subset_iff.mpr (inclusionArrow_over A Z Q' x))
      have e1 := (restrictedAdaptation A Z).step_app
        ((AdaptedPartition.restrictSource R A Z).mono h) x hx
      have e2 := A.identify_eq (key_pieceOf A Z Q _ hxa)
      have e3 := A.identify_eq (key_pieceOf A Z Q' x hx)
      have e4 := A.step_app h _ hxb
      rw [e1, e4]
      change _ ≫ A.identify _ _ ≫ _ = A.identify _ _ ≫ _
      rw [e2, e3]
      erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]

theorem restrictedModel : ∀ {X : Type} [TopologicalSpace X] (A : AdaptedPartition R X)
    (Z : Set X), IsClosed Z →
    ∃ (coeff : LocalModuleSheaf R ↥Z)
      (model : ↥(Pieces.restrict Z A.base).parts → ModuleCat.{0} R)
      (chart : ∀ a : ↥(Pieces.restrict Z A.base).parts,
        StalkChart coeff.presheaf (closure a.val) (model a))
      (descent : ∀ a b x y (ha : x ∈ closure a.val) (hb : x ∈ closure b.val)
        (ka : y ∈ closure a.val) (kb : y ∈ closure b.val),
        ((chart a).coord x ha).symm ≪≫ (chart b).coord x hb =
          ((chart a).coord y ka).symm ≪≫ (chart b).coord y kb),
      ∃ L : LocalLift R
          (⟨coeff, Pieces.restrict Z A.base, model, chart, descent⟩ : AdaptedPartition R ↥Z) A
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, X)))
          (AdaptedPartition.restrictSource R A Z),
        ∀ (P : A.Refines) (v : ↥(Pieces.restrict Z P.val).parts), v.val.Nonempty →
          (Subtype.val : ↥Z → X) ⁻¹' ((L.arrow P).vertex v).val = v.val := by
  intro X _ A Z _
  exact ⟨(restrictedAdaptation A Z).coeff, (restrictedAdaptation A Z).model,
    (restrictedAdaptation A Z).chart, (restrictedAdaptation A Z).descent, inclusionLift A Z,
    fun P v _ => pieceOf_spec Z P.val v⟩

end Partition

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
end
