import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic

/-!
# The descent presheaf is a locally constant sheaf of rank one (Pardon Def. 4.1.3, A.1)

`gluedOpen` satisfies the sheaf condition (compatibility is a local condition on the regular zero
sets), and near every point it is isomorphic to the constant sheaf `R`, through the local frames of
`SheafSection`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf

open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection

/-! ## Representatives in the neighbourhood colimits -/

section Colimit

variable {R Y : Type} [CommRing R] [TopologicalSpace Y]

theorem ι_res (F : HA.OpenModule R Y) (S : Set Y) {A B : HA.OpenAround S} (h : B.1 ≤ A.1)
    (a : F.obj A.1) :
    colimit.ι (HA.openAroundDiagram F S) (op B) (F.res A.1 B.1 h a) =
      colimit.ι (HA.openAroundDiagram F S) (op A) a :=
  ConcreteCategory.congr_hom
    (colimit.w (HA.openAroundDiagram F S) (homOfLE (show B ≤ A from h)).op) a

theorem exists_rep (F : HA.OpenModule R Y) (S : Set Y) (x : HA.aroundSections F S) :
    ∃ (W : HA.OpenAround S) (a : F.obj W.1),
      colimit.ι (HA.openAroundDiagram F S) (op W) a = x := by
  let M : Submodule R (HA.aroundSections F S) :=
    { carrier := {x | ∃ (W : HA.OpenAround S) (a : F.obj W.1),
        colimit.ι (HA.openAroundDiagram F S) (op W) a = x}
      zero_mem' := ⟨⟨⊤, Set.subset_univ _⟩, 0, map_zero (colimit.ι (HA.openAroundDiagram F S)
        (op ⟨⊤, Set.subset_univ _⟩)).hom⟩
      add_mem' := by
        rintro x y ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨⟨A.1 ⊓ B.1, Set.subset_inter A.2 B.2⟩,
          F.res A.1 (A.1 ⊓ B.1) inf_le_left a + F.res B.1 (A.1 ⊓ B.1) inf_le_right b, ?_⟩
        refine (map_add (colimit.ι (HA.openAroundDiagram F S)
          (op ⟨A.1 ⊓ B.1, Set.subset_inter A.2 B.2⟩)).hom _ _).trans ?_
        exact congrArg₂ (· + ·) (ι_res F S (A := A) (B := ⟨A.1 ⊓ B.1, _⟩) inf_le_left a)
          (ι_res F S (A := B) (B := ⟨A.1 ⊓ B.1, _⟩) inf_le_right b)
      smul_mem' := by
        rintro r x ⟨A, a, rfl⟩
        exact ⟨A, r • a, map_smul (colimit.ι (HA.openAroundDiagram F S) (op A)).hom r a⟩ }
  have h0 : ModuleCat.ofHom M.mkQ =
      (0 : HA.aroundSections F S ⟶ ModuleCat.of R (HA.aroundSections F S ⧸ M)) := by
    apply colimit.hom_ext
    rintro ⟨A⟩
    rw [comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (Submodule.Quotient.mk_eq_zero M).mpr ⟨A, a, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero M).mp
    (congrArg (fun f : HA.aroundSections F S ⟶ ModuleCat.of R (HA.aroundSections F S ⧸ M) =>
      f.hom x) h0)

/-- A presheaf map with injective stalk maps and locally surjective sections induces bijections
on the sections of the associated sheaves. -/
theorem bijective_germSectionsMap {D E : HA.OpenModule R Y} (φ : D.Hom E)
    (hinj : ∀ y : Y, Function.Injective (HA.aroundStalkMap φ {y}))
    (hsurj : ∀ (V : Opens Y) (a : E.obj V) (y : Y), y ∈ V →
      ∃ (W : Opens Y) (_ : y ∈ W) (hW : W ≤ V) (b : D.obj W),
        E.res V W hW a = φ.app (op W) b)
    (V : Opens Y) : Function.Bijective (HA.germSectionsMap φ V) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext x
    exact hinj x.1 (congrFun (congrArg Subtype.val h) x)
  · intro t
    have key : ∀ x : V, ∃ (W : Opens Y) (_ : x.1 ∈ W) (b : D.obj W),
        ∀ (y : V) (hy : y.1 ∈ W),
          t.val y = HA.aroundStalkMap φ {y.1} (HA.openGerm D W y.1 hy b) := by
      intro x
      obtain ⟨V1, hx, a, ha⟩ := t.property x
      obtain ⟨W, hxW, hW, b, e⟩ := hsurj V1 a x.1 hx
      refine ⟨W, hxW, b, fun y hy => ?_⟩
      rw [HA.openGerm_map, ← e, HA.openGerm_res]
      exact ha y (hW hy)
    have pre : ∀ x : V, ∃ g : HA.openStalk D x.1, HA.aroundStalkMap φ {x.1} g = t.val x := by
      intro x
      obtain ⟨W, hx, b, h⟩ := key x
      exact ⟨HA.openGerm D W x.1 hx b, (h x hx).symm⟩
    choose g hg using pre
    refine ⟨⟨g, fun x => ?_⟩, Subtype.ext (funext hg)⟩
    obtain ⟨W, hx, b, h⟩ := key x
    exact ⟨W, hx, b, fun y hy => hinj y.1 ((hg y).trans (h y hy))⟩

end Colimit

/-! ## The sheaf condition -/

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
  (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
  (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
  (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
  (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
  (F : OrientationFibreData A R u)

theorem gluedSheafCondition :
    ImplicitAtlas.Full.HA.OpenSheafCondition (gluedOpen A R hU hO hm hlines u hF F) := by
  intro α U s hs
  have agree : ∀ (a b : α) (x : X) (ha : x ∈ U a) (hb : x ∈ U b),
      gluedValue A R hU hO hm hlines u hF F (U a) x ha (s a) =
        gluedValue A R hU hO hm hlines u hF F (U b) x hb (s b) := by
    intro a b x ha hb
    exact congrArg (gluedValue A R hU hO hm hlines u hF F (U a ⊓ U b) x ⟨ha, hb⟩) (hs a b)
  have cover : ∀ x : (⨆ a, U a : Opens X), ∃ a, x.1 ∈ U a := fun x => Opens.mem_iSup.mp x.2
  choose a ha using cover
  let t : ∀ x : (⨆ a, U a : Opens X), F.fibre x.1 := fun x =>
    gluedValue A R hU hO hm hlines u hF F (U (a x)) x.1 (ha x) (s (a x))
  have ht : ∀ (i : α) (x : X) (hx : x ∈ U i) (hx' : x ∈ (⨆ a, U a : Opens X)),
      t ⟨x, hx'⟩ = gluedValue A R hU hO hm hlines u hF F (U i) x hx (s i) :=
    fun i x hx _ => agree _ _ _ _ _
  have htc : t ∈ compatibleFamilies A R F (⨆ a, U a) := by
    intro I
    refine isRegularSection_of_eq_smul A R I _ _ fun z0 => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp z0.2
    obtain ⟨N, hN, hz0N, hN'⟩ := exists_nbhd_base A I z0.1 (U i) (U i).2 hi
    have si : compatibleFamilies A R F (U i) := s i
    refine ⟨N, hN, hz0N, overSet A I (U i),
      chartFamily A R F (U i) (s i : compatibleFamilies A R F (U i)).1 I,
      (s i : compatibleFamilies A R F (U i)).2 I, 1, fun z hz => ⟨hN' z.1 hz, ?_⟩⟩
    rw [one_smul]
    exact congrArg (F.identify I z.1.base z.1.chart z.1.foot)
      (ht i z.1.base (hN' z.1 hz) z.2)
  refine ⟨(⟨t, htc⟩ : compatibleFamilies A R F (⨆ a, U a)), fun i => ?_, fun t' ht' => ?_⟩
  · refine gluedValue_ext A R hU hO hm hlines u hF F (U i) _ _ fun x hx => ?_
    exact ht i x hx (le_iSup U i hx)
  · refine gluedValue_ext A R hU hO hm hlines u hF F (⨆ a, U a) _ _ fun x hx => ?_
    exact congrArg (gluedValue A R hU hO hm hlines u hF F (U (a ⟨x, hx⟩)) x (ha ⟨x, hx⟩))
      (ht' (a ⟨x, hx⟩))

/-! ## Local triviality -/

/-- The value at a point of the image of a neighbourhood section. -/
def evalAt (S : Set X) (x : X) (hx : x ∈ S) :
    HA.aroundSections (gluedOpen A R hU hO hm hlines u hF F) S ⟶ F.fibre x :=
  colimit.desc (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F) S)
    { pt := F.fibre x
      ι :=
        { app := fun W => ModuleCat.ofHom
            (gluedValue A R hU hO hm hlines u hF F W.unop.1 x (W.unop.2 hx))
          naturality := by
            intro V W i
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro a
            rfl } }

theorem evalAt_ι (S : Set X) (x : X) (hx : x ∈ S) (W : HA.OpenAround S)
    (a : (gluedOpen A R hU hO hm hlines u hF F).obj W.1) :
    evalAt A R hU hO hm hlines u hF F S x hx
        (colimit.ι (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F) S) (op W) a) =
      gluedValue A R hU hO hm hlines u hF F W.1 x (W.2 hx) a := by
  change (colimit.ι (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F) S) (op W) ≫
    evalAt A R hU hO hm hlines u hF F S x hx) a = _
  unfold evalAt
  rw [colimit.ι_desc]
  rfl

section Trivial

variable (U : Opens X) (σ0 : (gluedOpen A R hU hO hm hlines u hF F).obj U)

/-- The image in `X` of an open subset of `U`. -/
def img (V : Opens U) : Opens X :=
  ⟨Subtype.val '' V.1, U.2.isOpenMap_subtype_val _ V.2⟩

theorem img_le (V : Opens U) : img U V ≤ U := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

/-- The restriction of the frame. -/
def frameAt (V : Opens U) : (gluedOpen A R hU hO hm hlines u hF F).obj (img U V) :=
  (gluedOpen A R hU hO hm hlines u hF F).res U (img U V) (img_le U V) σ0

/-- The class of the restricted frame in the neighbourhood colimit. -/
def frameClass (V : Opens U) :
    HA.aroundSections (gluedOpen A R hU hO hm hlines u hF F) (HA.openInclusion U '' V.1) :=
  colimit.ι (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F)
      (HA.openInclusion U '' V.1)) (op ⟨img U V, subset_rfl⟩)
    (frameAt A R hU hO hm hlines u hF F U σ0 V)

theorem aroundRes_frameClass {V W : Opens U} (h : W ≤ V) :
    HA.aroundRes (gluedOpen A R hU hO hm hlines u hF F)
        (Set.image_mono (show W.1 ⊆ V.1 from h))
        (frameClass A R hU hO hm hlines u hF F U σ0 V) =
      frameClass A R hU hO hm hlines u hF F U σ0 W := by
  have h1 := ConcreteCategory.congr_hom
    (HA.aroundRes_ι (gluedOpen A R hU hO hm hlines u hF F)
      (Set.image_mono (f := HA.openInclusion U) (show W.1 ⊆ V.1 from h))
      (op ⟨img U V, subset_rfl⟩)) (frameAt A R hU hO hm hlines u hF F U σ0 V)
  refine h1.trans ?_
  have hle : img U W ≤ img U V := Set.image_mono (show W.1 ⊆ V.1 from h)
  have h2 := ι_res (gluedOpen A R hU hO hm hlines u hF F) (HA.openInclusion U '' W.1)
    (A := ⟨img U V, Set.image_mono (show W.1 ⊆ V.1 from h)⟩) (B := ⟨img U W, subset_rfl⟩) hle
    (frameAt A R hU hO hm hlines u hF F U σ0 V)
  have h3 : (gluedOpen A R hU hO hm hlines u hF F).res (img U V) (img U W) hle
      (frameAt A R hU hO hm hlines u hF F U σ0 V) =
      frameAt A R hU hO hm hlines u hF F U σ0 W :=
    ConcreteCategory.congr_hom
      ((gluedOpen A R hU hO hm hlines u hF F).res_comp U (img U V) (img U W) (img_le U V) hle) σ0
  rw [h3] at h2
  exact h2.symm

/-- The frame as a map from the constant presheaf. -/
def phi : (HA.constantPresheaf (X := U) (ModuleCat.of R R)).Hom
    (HA.rawInverseOpen (HA.openInclusion U) (gluedOpen A R hU hO hm hlines u hF F)) where
  app V := ModuleCat.ofHom (LinearMap.toSpanSingleton R
    (HA.aroundSections (gluedOpen A R hU hO hm hlines u hF F)
      (HA.openInclusion U '' V.unop.1))
    (frameClass A R hU hO hm hlines u hF F U σ0 V.unop))
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    show r • frameClass A R hU hO hm hlines u hF F U σ0 W.unop =
      HA.aroundRes (gluedOpen A R hU hO hm hlines u hF F)
        (Set.image_mono (show W.unop.1 ⊆ V.unop.1 from leOfHom i.unop))
        (r • frameClass A R hU hO hm hlines u hF F U σ0 V.unop)
    rw [map_smul, aroundRes_frameClass A R hU hO hm hlines u hF F U σ0 (leOfHom i.unop)]

variable
  (hgen : ∀ (y : X) (hy : y ∈ U),
    Function.Bijective (fun r : R => r • gluedValue A R hU hO hm hlines u hF F U y hy σ0))
include hgen

theorem germ_phi_eq_zero (V : Opens U) (x : U) (hx : x ∈ V) (r : R)
    (h : HA.openGerm (HA.rawInverseOpen (HA.openInclusion U)
        (gluedOpen A R hU hO hm hlines u hF F)) V x hx
      ((phi A R hU hO hm hlines u hF F U σ0).app (op V) r) = 0) : r = 0 := by
  obtain ⟨N, hxN, hNV, h0⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff _ V x hx _).mp h
  have h1 := ConcreteCategory.congr_hom
    ((phi A R hU hO hm hlines u hF F U σ0).naturality (homOfLE hNV).op) r
  have h2 : (phi A R hU hO hm hlines u hF F U σ0).app (op N) r = 0 := h1.trans h0
  have hxS : x.1 ∈ HA.openInclusion U '' N.1 := ⟨x, hxN, rfl⟩
  have h3 := congrArg (evalAt A R hU hO hm hlines u hF F _ x.1 hxS) h2
  rw [map_zero] at h3
  have h4 : evalAt A R hU hO hm hlines u hF F _ x.1 hxS
      ((phi A R hU hO hm hlines u hF F U σ0).app (op N) r) =
      r • gluedValue A R hU hO hm hlines u hF F U x.1 x.2 σ0 := by
    refine (map_smul (evalAt A R hU hO hm hlines u hF F _ x.1 hxS).hom r
      (frameClass A R hU hO hm hlines u hF F U σ0 N)).trans ?_
    exact congrArg (fun t => r • t) (evalAt_ι A R hU hO hm hlines u hF F _ x.1 hxS
      ⟨img U N, subset_rfl⟩ (frameAt A R hU hO hm hlines u hF F U σ0 N))
  apply (hgen x.1 x.2).injective
  show r • gluedValue A R hU hO hm hlines u hF F U x.1 x.2 σ0 =
    (0 : R) • gluedValue A R hU hO hm hlines u hF F U x.1 x.2 σ0
  rw [zero_smul]
  exact h4.symm.trans h3

theorem phi_stalk_injective (x : U) :
    Function.Injective (HA.aroundStalkMap (phi A R hU hO hm hlines u hF F U σ0) {x}) := by
  intro g1 g2 h
  obtain ⟨W1, r1, rfl⟩ := exists_rep _ _ g1
  obtain ⟨W2, r2, rfl⟩ := exists_rep _ _ g2
  have hx1 : x ∈ W1.1 := W1.2 (Set.mem_singleton x)
  have hx2 : x ∈ W2.1 := W2.2 (Set.mem_singleton x)
  have hxW : x ∈ W1.1 ⊓ W2.1 := ⟨hx1, hx2⟩
  have e1 := HA.openGerm_res (HA.constantPresheaf (X := U) (ModuleCat.of R R))
    (inf_le_left : W1.1 ⊓ W2.1 ≤ W1.1) x hxW r1
  have e2 := HA.openGerm_res (HA.constantPresheaf (X := U) (ModuleCat.of R R))
    (inf_le_right : W1.1 ⊓ W2.1 ≤ W2.1) x hxW r2
  change HA.openGerm (HA.constantPresheaf (X := U) (ModuleCat.of R R)) (W1.1 ⊓ W2.1) x hxW r1 =
    colimit.ι (HA.openAroundDiagram (HA.constantPresheaf (X := U) (ModuleCat.of R R)) {x})
      (op W1) r1 at e1
  change HA.openGerm (HA.constantPresheaf (X := U) (ModuleCat.of R R)) (W1.1 ⊓ W2.1) x hxW r2 =
    colimit.ι (HA.openAroundDiagram (HA.constantPresheaf (X := U) (ModuleCat.of R R)) {x})
      (op W2) r2 at e2
  rw [← e1, ← e2] at h ⊢
  rw [HA.openGerm_map, HA.openGerm_map] at h
  let s1 : R := r1
  let s2 : R := r2
  have h0 : HA.openGerm (HA.rawInverseOpen (HA.openInclusion U)
        (gluedOpen A R hU hO hm hlines u hF F)) (W1.1 ⊓ W2.1) x hxW
      ((phi A R hU hO hm hlines u hF F U σ0).app (op (W1.1 ⊓ W2.1)) (s1 - s2)) = 0 := by
    have es : (phi A R hU hO hm hlines u hF F U σ0).app (op (W1.1 ⊓ W2.1)) (s1 - s2) =
        (phi A R hU hO hm hlines u hF F U σ0).app (op (W1.1 ⊓ W2.1)) s1 -
          (phi A R hU hO hm hlines u hF F U σ0).app (op (W1.1 ⊓ W2.1)) s2 :=
      map_sub ((phi A R hU hO hm hlines u hF F U σ0).app (op (W1.1 ⊓ W2.1))).hom s1 s2
    rw [es, map_sub]
    exact sub_eq_zero.mpr h
  have h12 : s1 - s2 = 0 :=
    germ_phi_eq_zero A R hU hO hm hlines u hF F U σ0 hgen _ x hxW _ h0
  have h12' : r1 = r2 := sub_eq_zero.mp h12
  rw [h12']

variable
  (hiff : ∀ (V : Opens X) (hV : V ≤ U) (f : V → R) (σ : ∀ y : V, F.fibre y.1),
    (∀ y : V, σ y = f y • gluedValue A R hU hO hm hlines u hF F U y.1 (hV y.2) σ0) →
      (σ ∈ compatibleFamilies A R F V ↔ IsLocallyConstant f))
include hiff

theorem phi_locally_surjective (V : Opens U)
    (a : (HA.rawInverseOpen (HA.openInclusion U) (gluedOpen A R hU hO hm hlines u hF F)).obj V)
    (x : U) (hx : x ∈ V) :
    ∃ (W : Opens U) (_ : x ∈ W) (hW : W ≤ V) (r : R),
      (HA.rawInverseOpen (HA.openInclusion U)
          (gluedOpen A R hU hO hm hlines u hF F)).res V W hW a =
        (phi A R hU hO hm hlines u hF F U σ0).app (op W) r := by
  obtain ⟨⟨W0, hW0⟩, b, rfl⟩ := exists_rep (gluedOpen A R hU hO hm hlines u hF F)
    (HA.openInclusion U '' V.1) a
  let b1 : compatibleFamilies A R F (W0 ⊓ U) :=
    familyRes A R F (inf_le_left : W0 ⊓ U ≤ W0) b
  have hW1U : W0 ⊓ U ≤ U := inf_le_right
  have hgen' : ∀ y : (W0 ⊓ U : Opens X), ∃ r : R,
      b1.1 y = r • gluedValue A R hU hO hm hlines u hF F U y.1 (hW1U y.2) σ0 := by
    intro y
    obtain ⟨r, hr⟩ := (hgen y.1 (hW1U y.2)).surjective (b1.1 y)
    exact ⟨r, hr.symm⟩
  choose f hf using hgen'
  have hfc : IsLocallyConstant f := (hiff (W0 ⊓ U) hW1U f b1.1 hf).mp b1.2
  have hxW1 : x.1 ∈ W0 ⊓ U := ⟨hW0 ⟨x, hx, rfl⟩, x.2⟩
  have hOo : IsOpen (Subtype.val '' (f ⁻¹' {f ⟨x.1, hxW1⟩}) : Set X) :=
    (W0 ⊓ U).2.isOpenMap_subtype_val _ (hfc _)
  let W : Opens U := V ⊓ ⟨Subtype.val ⁻¹' (Subtype.val '' (f ⁻¹' {f ⟨x.1, hxW1⟩})),
    hOo.preimage continuous_subtype_val⟩
  have hxW : x ∈ W := ⟨hx, ⟨⟨x.1, hxW1⟩, rfl, rfl⟩⟩
  have himg : img U W ≤ W0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, _, e⟩ := hy.2
    rw [← e]
    exact z.2.1
  refine ⟨W, hxW, inf_le_left, f ⟨x.1, hxW1⟩, ?_⟩
  have key : (gluedOpen A R hU hO hm hlines u hF F).res W0 (img U W) himg b =
      f ⟨x.1, hxW1⟩ • frameAt A R hU hO hm hlines u hF F U σ0 W := by
    refine gluedValue_ext A R hU hO hm hlines u hF F (img U W) _ _ fun y hy => ?_
    rw [map_smul]
    have hyW0 : y ∈ W0 := himg hy
    have hyU : y ∈ U := img_le U W hy
    obtain ⟨w, hw, ew⟩ := hy
    obtain ⟨z, hz, ez⟩ := hw.2
    have aux : ∀ (y : X) (hy : y ∈ W0) (hyU : y ∈ U), z.1 = y →
        gluedValue A R hU hO hm hlines u hF F W0 y hy b =
          f ⟨x.1, hxW1⟩ • gluedValue A R hU hO hm hlines u hF F U y hyU σ0 := by
      intro y hy hyU e
      subst e
      have h1 := hf z
      have h2 : f z = f ⟨x.1, hxW1⟩ := hz
      rw [h2] at h1
      exact h1
    exact aux y hyW0 hyU (ez.trans ew)
  have e1 := ConcreteCategory.congr_hom
    (HA.aroundRes_ι (gluedOpen A R hU hO hm hlines u hF F)
      (Set.image_mono (f := HA.openInclusion U)
        (show W.1 ⊆ V.1 from (inf_le_left : W ≤ V)))
      (op ⟨W0, hW0⟩)) b
  have e2 := ι_res (gluedOpen A R hU hO hm hlines u hF F) (HA.openInclusion U '' W.1)
    (A := ⟨W0, (Set.image_mono (show W.1 ⊆ V.1 from (inf_le_left : W ≤ V))).trans hW0⟩)
    (B := ⟨img U W, subset_rfl⟩) himg b
  rw [key] at e2
  have e3 : colimit.ι (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F)
        (HA.openInclusion U '' W.1)) (op ⟨img U W, subset_rfl⟩)
        (f ⟨x.1, hxW1⟩ • frameAt A R hU hO hm hlines u hF F U σ0 W) =
      f ⟨x.1, hxW1⟩ • frameClass A R hU hO hm hlines u hF F U σ0 W :=
    map_smul (colimit.ι (HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F)
      (HA.openInclusion U '' W.1)) (op ⟨img U W, subset_rfl⟩)).hom _ _
  exact e1.trans (e2.symm.trans e3)

end Trivial

theorem gluedRankOne : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U),
    Nonempty ((HA.restrictOpen (gluedOpen A R hU hO hm hlines u hF F) U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) := by
  intro x
  obtain ⟨U, hxU, σ0, hgen, hiff⟩ := exists_glued_frame A R hU hO hm hlines u hF F x
  have hbij : ∀ V : Opens U, Function.Bijective
      (HA.germSectionsMap (phi A R hU hO hm hlines u hF F U σ0) V) :=
    bijective_germSectionsMap _ (phi_stalk_injective A R hU hO hm hlines u hF F U σ0 hgen)
      (fun V a y hy => by
        obtain ⟨W, hyW, hW, r, e⟩ :=
          phi_locally_surjective A R hU hO hm hlines u hF F U σ0 hgen hiff V a y hy
        exact ⟨W, hyW, hW, r, e⟩)
  have : ∀ V, IsIso ((HA.sheafifyOpenMap (phi A R hU hO hm hlines u hF F U σ0)).app V) :=
    fun V => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij V.unop)
  have : IsIso (HA.sheafifyOpenMap (phi A R hU hO hm hlines u hF F U σ0)) :=
    NatIso.isIso_of_isIso_app _
  exact ⟨U, hxU, ⟨(asIso (HA.sheafifyOpenMap (phi A R hU hO hm hlines u hF F U σ0))).symm⟩⟩

/-- The orientation system glued from the fibre data. -/
def gluedSystem : ImplicitAtlas.Full.GA.OrientationSystem X R :=
  ⟨gluedOpen A R hU hO hm hlines u hF F, gluedSheafCondition A R hU hO hm hlines u hF F,
    gluedRankOne A R hU hO hm hlines u hF F⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf

end
