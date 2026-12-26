import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.HA.OpenEmbeddingSections.Main
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# Pullback of orientation systems and local sections

Orientation sheaves of the restricted atlases are pullbacks of the given ones along the
identifications of the regular loci. This file constructs the pulled back rank-one local system,
identifies its stalks, and shows that the normal identifications and their inverses preserve
local sections.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set Function
open ImplicitAtlas ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

/-! ### Stalks of the constant sheaf -/

section ConstStalk

variable (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]

def constEvalCocone (y : Y) :
    Cocone (HA.openAroundDiagram (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) {y}) where
  pt := ModuleCat.of R R
  ι :=
    { app := fun _ => 𝟙 (ModuleCat.of R R)
      naturality := fun _ _ _ => by
        show 𝟙 (ModuleCat.of R R) ≫ 𝟙 (ModuleCat.of R R) = 𝟙 (ModuleCat.of R R)
        exact Category.id_comp _ }

def constEval (y : Y) :
    HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) y →ₗ[R] R :=
  (colimit.desc _ (constEvalCocone R y)).hom

theorem constEval_openGerm (y : Y) (V : Opens Y) (hy : y ∈ V) (r : R) :
    constEval R y (HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) V y hy r) = r := by
  have h := ConcreteCategory.congr_hom
    (colimit.ι_desc (constEvalCocone R y) (op ⟨V, Set.singleton_subset_iff.mpr hy⟩)) r
  exact h

def constStalkEquiv (y : Y) :
    HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) y ≃ₗ[R] R :=
  LinearEquiv.ofLinear (constEval R y)
    (HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) ⊤ y trivial).hom
    (LinearMap.ext fun r => constEval_openGerm R y ⊤ trivial r)
    (LinearMap.ext fun g => by
      obtain ⟨V, hV, r, rfl⟩ :=
        HA.Impl.AroundKernel.exists_rep (F := HA.constantPresheaf (X := Y) (ModuleCat.of R R))
          (S := {y}) g
      have hy : y ∈ V := Set.singleton_subset_iff.mp hV
      show HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) ⊤ y trivial
          (constEval R y (HA.openGerm _ V y hy r)) = HA.openGerm _ V y hy r
      rw [constEval_openGerm]
      exact (HA.openGerm_res (HA.constantPresheaf (X := Y) (ModuleCat.of R R))
        (show V ≤ ⊤ from le_top) y hy r).symm)

theorem constStalk_symm (y : Y) (V : Opens Y) (hy : y ∈ V) (r : R) :
    (constStalkEquiv R y).symm r =
      HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) V y hy r :=
  (HA.openGerm_res (HA.constantPresheaf (X := Y) (ModuleCat.of R R))
    (show V ≤ ⊤ from le_top) y hy r).symm

/-- Push an open subset of `U` into `Opens Y`. -/
def openImg (U : Opens Y) (W : Opens U) : Opens Y :=
  ⟨Subtype.val '' W.1, U.2.isOpenMap_subtype_val W.1 W.2⟩

theorem openImg_le (U : Opens Y) (W : Opens U) : openImg U W ≤ U :=
  Subtype.coe_image_subset U.1 W.1

theorem openImg_mono (U : Opens Y) {W W' : Opens U} (h : W' ≤ W) :
    openImg U W' ≤ openImg U W :=
  Set.image_mono h

end ConstStalk

/-! ### Germs and local frames -/

section Frame

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

theorem capp {M N P : ModuleCat.{0} R} {f : M ⟶ N} {g : N ⟶ P} {k : M ⟶ P} (h : f ≫ g = k)
    (x : M) : g (f x) = k x :=
  ConcreteCategory.congr_hom h x

theorem capp₂ {M N N' P : ModuleCat.{0} R} {f : M ⟶ N} {g : N ⟶ P} {f' : M ⟶ N'} {g' : N' ⟶ P}
    (h : f ≫ g = f' ≫ g') (x : M) : g (f x) = g' (f' x) :=
  ConcreteCategory.congr_hom h x

/-- Equal germs come from equal sections on a smaller neighbourhood. -/
theorem germ_eq_local (F : HA.OpenModule R Y) {V₁ V₂ : Opens Y} (a : F.obj V₁) (b : F.obj V₂)
    (y : Y) (h₁ : y ∈ V₁) (h₂ : y ∈ V₂)
    (h : HA.openGerm F V₁ y h₁ a = HA.openGerm F V₂ y h₂ b) :
    ∃ W : Opens Y, y ∈ W ∧ ∃ (i₁ : W ≤ V₁) (i₂ : W ≤ V₂), F.res V₁ W i₁ a = F.res V₂ W i₂ b := by
  have hy : y ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
  have h0 : HA.openGerm F (V₁ ⊓ V₂) y hy
      (F.res V₁ _ inf_le_left a - F.res V₂ _ inf_le_right b) = 0 := by
    rw [map_sub, HA.openGerm_res, HA.openGerm_res]
    exact sub_eq_zero.2 h
  obtain ⟨W, hyW, hW, hz⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := F) (V₁ ⊓ V₂) y hy _).1 h0
  refine ⟨W, hyW, hW.trans inf_le_left, hW.trans inf_le_right, ?_⟩
  rw [map_sub] at hz
  have e₁ := capp (F.res_comp V₁ (V₁ ⊓ V₂) W inf_le_left hW) a
  have e₂ := capp (F.res_comp V₂ (V₁ ⊓ V₂) W inf_le_right hW) b
  rw [e₁, e₂] at hz
  exact sub_eq_zero.1 hz

/-- A rank-one local system has local generators. -/
theorem exists_frame (O : GA.OrientationSystem Y R) (y0 : Y) :
    ∃ V : Opens Y, y0 ∈ V ∧ ∃ σ : O.openModule.obj V, ∀ (y : Y) (hy : y ∈ V),
      Function.Bijective (fun r : R => r • HA.openGerm O.openModule V y hy σ) := by
  classical
  obtain ⟨U, hy0U, ⟨α⟩⟩ := O.rankOne y0
  have hj : Topology.IsOpenEmbedding (HA.openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  have hbij := fun N : Opens U =>
    HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj O.sheaf N
  let e1 : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj ⊤ :=
    HA.germFamilyMap (HA.constantPresheaf (X := U) (ModuleCat.of R R)) ⊤ (1 : R)
  let τ : (HA.restrictOpen O.openModule U).obj ⊤ := α.inv.app (op ⊤) e1
  obtain ⟨σ, hσ⟩ := (hbij ⊤).2 τ
  refine ⟨⟨(HA.openInclusion U) '' (⊤ : Opens U).1, hj.isOpenMap _ (⊤ : Opens U).2⟩,
    ⟨⟨y0, hy0U⟩, trivial, rfl⟩, σ, ?_⟩
  -- the generator after restriction
  have hτ : ∀ (N : Opens U) (W : Opens Y) (hW : W ≤ ⟨(HA.openInclusion U) '' (⊤ : Opens U).1,
      hj.isOpenMap _ (⊤ : Opens U).2⟩) (hN : Subtype.val '' N.1 ⊆ W.1),
      HA.restrictOpenSection O.openModule U N W hN (O.openModule.res _ W hW σ) =
        (HA.restrictOpen O.openModule U).res ⊤ N le_top τ := by
    intro N W hW hN
    have h1 := capp (HA.restrictOpenSection_representative O.openModule U N hW hN) σ
    have h2 := capp (HA.restrictOpenSection_res O.openModule U (le_top : N ≤ ⊤) _
      (subset_rfl : Subtype.val '' (⊤ : Opens U).1 ⊆ _)) σ
    rw [h1, ← h2]
    exact congrArg _ hσ
  have hα : ∀ (N : Opens U), α.hom.app (op N)
      ((HA.restrictOpen O.openModule U).res ⊤ N le_top τ) =
        (HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ N le_top e1 := by
    intro N
    have h1 := capp₂ (α.hom.naturality (homOfLE (le_top : N ≤ ⊤)).op) τ
    refine h1.trans ?_
    have h2 := capp (α.inv_hom_id_app (op ⊤)) e1
    exact congrArg _ h2
  have hev : ∀ (N : Opens U) (u : U) (hu : u ∈ N),
      constEval R u (((HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ N le_top e1).val
        ⟨u, hu⟩) = 1 := fun N u hu => constEval_openGerm R u ⊤ trivial 1
  intro y hy
  have hyU : y ∈ U := by
    obtain ⟨u, -, rfl⟩ := hy
    exact u.property
  constructor
  · intro r r' hrr
    have h0 : (r - r') • HA.openGerm O.openModule _ y hy σ = 0 := by
      rw [sub_smul]; exact sub_eq_zero.2 hrr
    rw [← map_smul] at h0
    obtain ⟨W, hyW, hW, hz⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := O.openModule) _ y hy _).1 h0
    let N : Opens U := Opens.comap (HA.openInclusion U) W
    have huN : (⟨y, hyU⟩ : U) ∈ N := hyW
    have hN : Subtype.val '' N.1 ⊆ W.1 := by
      rintro _ ⟨u, hu, rfl⟩; exact hu
    rw [map_smul] at hz
    have h1 := congrArg (HA.restrictOpenSection O.openModule U N W hN) hz
    rw [map_smul, map_zero, hτ N W hW hN] at h1
    have h2 := congrArg (α.hom.app (op N)) h1
    rw [map_smul, map_zero, hα] at h2
    have h3 := congrArg (fun s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj N =>
      constEval R (⟨y, hyU⟩ : U) (s.val ⟨⟨y, hyU⟩, huN⟩)) h2
    change constEval R (⟨y, hyU⟩ : U) ((r - r') •
        ((HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ N le_top e1).val ⟨⟨y, hyU⟩, huN⟩) =
      constEval R (⟨y, hyU⟩ : U) 0 at h3
    rw [map_smul, map_zero, hev, smul_eq_mul, mul_one] at h3
    exact sub_eq_zero.1 h3
  · intro g
    obtain ⟨W0, hW0, a, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {y}) g
    have hyW0 : y ∈ W0 := Set.singleton_subset_iff.mp hW0
    let V : Opens Y := ⟨(HA.openInclusion U) '' (⊤ : Opens U).1, hj.isOpenMap _ (⊤ : Opens U).2⟩
    let W : Opens Y := W0 ⊓ V
    have hyW : y ∈ W := ⟨hyW0, hy⟩
    let N : Opens U := Opens.comap (HA.openInclusion U) W
    have huN : (⟨y, hyU⟩ : U) ∈ N := hyW
    have hN : Subtype.val '' N.1 ⊆ W.1 := by
      rintro _ ⟨u, hu, rfl⟩; exact hu
    let a' : O.openModule.obj W := O.openModule.res W0 W inf_le_left a
    let c : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj N :=
      α.hom.app (op N) (HA.restrictOpenSection O.openModule U N W hN a')
    obtain ⟨M, huM, r, hr⟩ := c.property ⟨⟨y, hyU⟩, huN⟩
    let M' : Opens U := N ⊓ M
    have huM' : (⟨y, hyU⟩ : U) ∈ M' := ⟨huN, huM⟩
    have hc : (HA.constantOpen (X := U) (ModuleCat.of R R)).res N M' inf_le_left c =
        r • (HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ M' le_top e1 := by
      apply Subtype.ext
      funext u
      let r0 : R := r
      show c.val ⟨u.val, u.property.1⟩ = r0 • HA.openGerm
        (HA.constantPresheaf (X := U) (ModuleCat.of R R)) ⊤ u.val trivial (1 : R)
      rw [hr ⟨u.val, u.property.1⟩ u.property.2, ← map_smul]
      refine Eq.trans ?_ (HA.openGerm_res (HA.constantPresheaf (X := U) (ModuleCat.of R R))
        (show M ≤ ⊤ from le_top) u.val u.property.2 (r0 • (1 : R)))
      have h0 : r0 = r0 • (1 : R) := by rw [smul_eq_mul, mul_one]
      exact congrArg (HA.openGerm (HA.constantPresheaf (X := U) (ModuleCat.of R R)) M u.val
        u.property.2) h0
    have hN' : Subtype.val '' M'.1 ⊆ W.1 :=
      (Set.image_mono (show M'.1 ⊆ N.1 from fun _ h => h.1)).trans hN
    have hWV : W ≤ V := inf_le_right
    have h1 : HA.restrictOpenSection O.openModule U M' W hN' a' =
        r • HA.restrictOpenSection O.openModule U M' W hN' (O.openModule.res V W hWV σ) := by
      rw [hτ M' W hWV hN']
      have h2 : α.hom.app (op M') (HA.restrictOpenSection O.openModule U M' W hN' a') =
          α.hom.app (op M') (r • (HA.restrictOpen O.openModule U).res ⊤ M' le_top τ) := by
        rw [map_smul, hα, ← hc]
        have h3 := capp
          (HA.restrictOpenSection_res O.openModule U (inf_le_left : M' ≤ N) W hN) a'
        rw [← h3]
        exact capp₂ (α.hom.naturality (homOfLE (inf_le_left : M' ≤ N)).op)
          (HA.restrictOpenSection O.openModule U N W hN a')
      have h5 := congrArg (α.inv.app (op M')) h2
      have h6 := fun x => capp (α.hom_inv_id_app (op M')) x
      exact (h6 _).symm.trans (h5.trans (h6 _))
    -- transport to the image of `M'`
    let Wi : Opens Y := openImg U M'
    have hWi : Wi ≤ W := fun x hx => hN' hx
    have h7 : O.openModule.res W Wi hWi a' = r • O.openModule.res V Wi (hWi.trans hWV) σ := by
      apply (hbij M').1
      show HA.restrictOpenSection O.openModule U M' Wi subset_rfl (O.openModule.res W Wi hWi a') =
        HA.restrictOpenSection O.openModule U M' Wi subset_rfl
          (r • O.openModule.res V Wi (hWi.trans hWV) σ)
      rw [map_smul]
      have h8 := capp
        (HA.restrictOpenSection_representative O.openModule U M' hWi subset_rfl) a'
      rw [h8, h1]
      congr 1
      have h9 := capp
        (HA.restrictOpenSection_representative O.openModule U M' hWi subset_rfl)
        (O.openModule.res V W hWV σ)
      rw [← h9]
      have h10 := capp (O.openModule.res_comp V W Wi hWV hWi) σ
      rw [h10]
    have hyWi : y ∈ Wi := ⟨⟨y, hyU⟩, huM', rfl⟩
    refine ⟨r, ?_⟩
    show r • HA.openGerm O.openModule V y hy σ =
      colimit.ι (HA.openAroundDiagram O.openModule {y}) (op ⟨W0, hW0⟩) a
    have h11 := congrArg (HA.openGerm O.openModule Wi y hyWi) h7
    rw [map_smul, HA.openGerm_res, HA.openGerm_res, HA.openGerm_res] at h11
    exact h11.symm

end Frame

/-! ### Pullback of orientation systems -/

section Pullback

variable {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  (O : GA.OrientationSystem Y R) (f : Z → Y)

/-- Families of stalk elements along `f` locally represented by sections on `Y`. -/
def pbRep (U : Opens Z) (s : ∀ z : U, O.fiber (f z.val)) : Prop :=
  ∀ z : U, ∃ (V : Opens Y) (a : O.openModule.obj V) (W : Opens Z), z.val ∈ W ∧
    ∀ z' : U, z'.val ∈ W → ∃ h : f z'.val ∈ V, s z' = HA.openGerm O.openModule V (f z'.val) h a

def pbSub (U : Opens Z) : Submodule R (∀ z : U, O.fiber (f z.val)) where
  carrier := {s | pbRep O f U s}
  zero_mem' := fun _ => ⟨⊤, 0, ⊤, trivial, fun z' _ =>
    ⟨trivial, (map_zero (HA.openGerm O.openModule ⊤ (f z'.val) trivial).hom).symm⟩⟩
  add_mem' := by
    intro s t hs ht z
    obtain ⟨V, a, W, hz, h⟩ := hs z
    obtain ⟨V', b, W', hz', h'⟩ := ht z
    refine ⟨V ⊓ V', O.openModule.res V _ inf_le_left a + O.openModule.res V' _ inf_le_right b,
      W ⊓ W', ⟨hz, hz'⟩, fun z'' hz'' => ?_⟩
    obtain ⟨h1, e1⟩ := h z'' hz''.1
    obtain ⟨h2, e2⟩ := h' z'' hz''.2
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [Pi.add_apply, map_add, HA.openGerm_res, HA.openGerm_res, e1, e2]
  smul_mem' := by
    intro r s hs z
    obtain ⟨V, a, W, hz, h⟩ := hs z
    refine ⟨V, r • a, W, hz, fun z' hz' => ?_⟩
    obtain ⟨h1, e1⟩ := h z' hz'
    refine ⟨h1, ?_⟩
    rw [Pi.smul_apply, map_smul, e1]

def pbRes {U V : Opens Z} (h : V ≤ U) : pbSub O f U →ₗ[R] pbSub O f V where
  toFun s := ⟨fun z => s.val ⟨z.val, h z.property⟩, by
    intro z
    obtain ⟨V', a, W, hz, e⟩ := s.property ⟨z.val, h z.property⟩
    exact ⟨V', a, W, hz, fun z' hz' => e ⟨z'.val, h z'.property⟩ hz'⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pbModule : HA.OpenModule R Z where
  obj U := ModuleCat.of R (pbSub O f U)
  res _ _ h := ModuleCat.ofHom (pbRes O f h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

theorem pb_sheaf : HA.OpenSheafCondition (pbModule O f) := by
  classical
  intro A U s hcomp
  have hmem : ∀ z : (⨆ a, U a : Opens Z), ∃ a, z.val ∈ U a := fun z => Opens.mem_iSup.1 z.property
  have hagree : ∀ a b (z : Z) (ha : z ∈ U a) (hb : z ∈ U b),
      (s a : pbSub O f (U a)).val ⟨z, ha⟩ = (s b : pbSub O f (U b)).val ⟨z, hb⟩ := by
    intro a b z ha hb
    exact congrArg (fun t : pbSub O f (U a ⊓ U b) => t.val ⟨z, ⟨ha, hb⟩⟩) (hcomp a b)
  let t : ∀ z : (⨆ a, U a : Opens Z), O.fiber (f z.val) := fun z =>
    (s (hmem z).choose : pbSub O f _).val ⟨z.val, (hmem z).choose_spec⟩
  have ht : ∀ a (z : Z) (hz : z ∈ U a) (hz' : z ∈ (⨆ a, U a : Opens Z)),
      t ⟨z, hz'⟩ = (s a : pbSub O f (U a)).val ⟨z, hz⟩ := fun a z hz _ => hagree _ _ z _ hz
  have htrep : pbRep O f (⨆ a, U a) t := by
    intro z
    obtain ⟨a, ha⟩ := hmem z
    obtain ⟨V, b, W, hzW, h⟩ := (s a : pbSub O f (U a)).property ⟨z.val, ha⟩
    refine ⟨V, b, W ⊓ U a, ⟨hzW, ha⟩, fun z' hz' => ?_⟩
    obtain ⟨h1, e1⟩ := h ⟨z'.val, hz'.2⟩ hz'.1
    exact ⟨h1, (ht a z'.val hz'.2 z'.property).trans e1⟩
  refine ⟨(⟨t, htrep⟩ : pbSub O f (⨆ a, U a)), fun a => ?_, fun t' ht' => ?_⟩
  · apply Subtype.ext
    funext z
    exact ht a z.val z.property _
  · apply Subtype.ext
    funext z
    obtain ⟨a, ha⟩ := hmem z
    have h := congrArg (fun w : pbSub O f (U a) => w.val ⟨z.val, ha⟩) (ht' a)
    exact h.trans (ht a z.val ha z.property).symm

def pbEvalCocone (z : Z) : Cocone (HA.openAroundDiagram (pbModule O f) {z}) where
  pt := O.fiber (f z)
  ι :=
    { app := fun U => ModuleCat.ofHom (X := pbSub O f U.unop.val)
        { toFun := fun s => s.val ⟨z, Set.singleton_subset_iff.1 U.unop.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        rfl }

def pbEval (z : Z) : HA.openStalk (pbModule O f) z →ₗ[R] O.fiber (f z) :=
  (colimit.desc _ (pbEvalCocone O f z)).hom

theorem pbEval_germ (z : Z) (U : Opens Z) (hz : z ∈ U) (s : pbSub O f U) :
    pbEval O f z (HA.openGerm (pbModule O f) U z hz s) = s.val ⟨z, hz⟩ := by
  have h := ConcreteCategory.congr_hom
    (colimit.ι_desc (pbEvalCocone O f z) (op ⟨U, Set.singleton_subset_iff.mpr hz⟩)) s
  exact h

/-- The section of the pullback induced by a section on `Y`. -/
def pbOfSection (hf : Continuous f) (V : Opens Y) (a : O.openModule.obj V) (U : Opens Z)
    (hU : ∀ z ∈ U, f z ∈ V) : pbSub O f U :=
  ⟨fun z => HA.openGerm O.openModule V (f z.val) (hU z.val z.property) a,
    fun _ => ⟨V, a, ⟨f ⁻¹' V.1, V.2.preimage hf⟩, hU _ (Subtype.property _),
      fun z' _ => ⟨hU z'.val z'.property, rfl⟩⟩⟩

theorem pbEval_bijective (hf : Continuous f) (z : Z) : Function.Bijective (pbEval O f z) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨U, hU, s, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := pbModule O f) (S := {z}) x
    have hz : z ∈ U := Set.singleton_subset_iff.mp hU
    change pbEval O f z (HA.openGerm (pbModule O f) U z hz s) = 0 at hx
    change HA.openGerm (pbModule O f) U z hz s = 0
    rw [pbEval_germ] at hx
    obtain ⟨V, a, W, hzW, h⟩ := (s : pbSub O f U).property ⟨z, hz⟩
    obtain ⟨h1, e1⟩ := h ⟨z, hz⟩ hzW
    rw [e1] at hx
    obtain ⟨V', hzV', hV', hz0⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := O.openModule) V (f z) h1 a).1 hx
    let W' : Opens Z := U ⊓ W ⊓ ⟨f ⁻¹' V'.1, V'.2.preimage hf⟩
    have hzW' : z ∈ W' := ⟨⟨hz, hzW⟩, hzV'⟩
    have hW'U : W' ≤ U := fun _ h => h.1.1
    have h0 : (pbModule O f).res U W' hW'U s = 0 := by
      show pbRes O f hW'U s = 0
      apply Subtype.ext
      funext w
      obtain ⟨h2, e2⟩ := h ⟨w.val, hW'U w.property⟩ w.property.1.2
      show (s : pbSub O f U).val ⟨w.val, hW'U w.property⟩ = 0
      rw [e2]
      have h3 := HA.openGerm_res O.openModule hV' (f w.val) w.property.2 a
      rw [hz0, map_zero] at h3
      exact h3.symm
    rw [← HA.openGerm_res (pbModule O f) hW'U z hzW' s, h0, map_zero]
  · intro g
    obtain ⟨V, hV, a, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {f z}) g
    have hz : f z ∈ V := Set.singleton_subset_iff.mp hV
    let U : Opens Z := ⟨f ⁻¹' V.1, V.2.preimage hf⟩
    exact ⟨HA.openGerm (pbModule O f) U z hz (pbOfSection O f hf V a U fun _ h => h),
      pbEval_germ O f z U hz _⟩

theorem pb_rankOne (hf : Continuous f) : ∀ z0 : Z, ∃ (U : Opens Z) (_ : z0 ∈ U),
    Nonempty ((HA.restrictOpen (pbModule O f) U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) := by
  classical
  intro z0
  obtain ⟨V, hz0V, σ, hfree⟩ := exists_frame O (f z0)
  let U : Opens Z := ⟨f ⁻¹' V.1, V.2.preimage hf⟩
  have hj : Topology.IsOpenEmbedding (HA.openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  have hsheaf : HA.OpenSheafCondition (pbModule O f) := pb_sheaf O f
  let gen : ∀ x : Z, x ∈ U → O.fiber (f x) := fun x hx => HA.openGerm O.openModule V (f x) hx σ
  have hgen : ∀ x hx, Function.Bijective (fun r : R => r • gen x hx) := fun x hx => hfree (f x) hx
  let toU (W : Opens U) (x : openImg U W) : W :=
    ⟨⟨x.1, openImg_le U W x.2⟩, by
      rcases x.2 with ⟨y, hyW, hyx⟩
      have heq : y = ⟨x.1, openImg_le U W x.2⟩ := Subtype.ext hyx
      exact heq ▸ hyW⟩
  let Φfun (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W) :
      ∀ x : openImg U W, O.fiber (f x.1) := fun x =>
    constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2)
  have hΦ_mem : ∀ (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W),
      pbRep O f (openImg U W) (Φfun W s) := by
    intro W s x
    obtain ⟨N, hyN, r, hr⟩ := s.property (toU W x)
    refine ⟨V, r • σ, openImg U (W ⊓ N), ⟨(toU W x).1, ⟨(toU W x).2, hyN⟩, rfl⟩,
      fun z' hz' => ?_⟩
    have hz'U : z'.1 ∈ U := openImg_le U W z'.2
    have hz'N : (toU W z').1 ∈ N := by
      obtain ⟨y, hy, hyz⟩ := hz'
      have heq : (toU W z').1 = y := Subtype.ext hyz.symm
      rw [heq]; exact hy.2
    refine ⟨hz'U, ?_⟩
    have hc : constEval R (toU W z').1 (s.val (toU W z')) = r := by
      rw [hr (toU W z') hz'N]
      exact constEval_openGerm R _ N hz'N r
    show constEval R (toU W z').1 (s.val (toU W z')) • gen z'.1 _ = _
    rw [hc, map_smul]
  let Φ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W →ₗ[R]
        (pbModule O f).obj (openImg U W) :=
    { toFun := fun s => (⟨Φfun W s, hΦ_mem W s⟩ : pbSub O f (openImg U W))
      map_add' := fun s t => by
        refine Subtype.ext (funext fun x => ?_)
        show constEval R (toU W x).1 (s.val (toU W x) + t.val (toU W x)) •
            gen x.1 (openImg_le U W x.2) =
          constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2) +
          constEval R (toU W x).1 (t.val (toU W x)) • gen x.1 (openImg_le U W x.2)
        rw [map_add, add_smul]
      map_smul' := fun r s => by
        refine Subtype.ext (funext fun x => ?_)
        show constEval R (toU W x).1 (r • s.val (toU W x)) • gen x.1 (openImg_le U W x.2) =
          r • (constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2))
        rw [map_smul, smul_eq_mul, mul_smul] }
  have hΦ_bij : ∀ W : Opens U, Function.Bijective (Φ W) := by
    intro W
    constructor
    · intro s t hst
      apply Subtype.ext
      funext y
      have hyimg : y.1.1 ∈ openImg U W := ⟨y.1, y.2, rfl⟩
      have heq := congrArg (fun a : pbSub O f (openImg U W) => a.1 ⟨y.1.1, hyimg⟩) hst
      have htoU : toU W ⟨y.1.1, hyimg⟩ = y := Subtype.ext (Subtype.ext rfl)
      change Φfun W s ⟨y.1.1, hyimg⟩ = Φfun W t ⟨y.1.1, hyimg⟩ at heq
      dsimp only [Φfun] at heq
      rw [htoU] at heq
      exact (constStalkEquiv R y.1).injective ((hgen y.1.1 y.1.2).1 heq)
    · intro τ
      let τ' : pbSub O f (openImg U W) := τ
      let coeff : ∀ y : W, R := fun y =>
        ((hgen y.1.1 y.1.2).2 (τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose
      have hcoeff : ∀ y : W, coeff y • gen y.1.1 y.1.2 = τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ := fun y =>
        ((hgen y.1.1 y.1.2).2 (τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose_spec
      let sfun : HA.GermFamily (HA.constantPresheaf (X := U) (ModuleCat.of R R)) W :=
        fun y => (constStalkEquiv R y.1).symm (coeff y)
      have hsfun : HA.LocallyRepresented (HA.constantPresheaf (X := U) (ModuleCat.of R R))
          W sfun := by
        intro y
        obtain ⟨V', a, W', hyW', e⟩ := τ'.2 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        obtain ⟨h1, e1⟩ := e ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ hyW'
        have h2 : HA.openGerm O.openModule V' (f y.1.1) h1 a =
            HA.openGerm O.openModule V (f y.1.1) y.1.2 (coeff y • σ) := by
          rw [map_smul, ← e1]
          exact (hcoeff y).symm
        obtain ⟨V3, hyV3, i1, i2, h3⟩ := germ_eq_local O.openModule a (coeff y • σ) (f y.1.1)
          h1 y.1.2 h2
        let N : Opens U := Opens.comap (HA.openInclusion U)
          (W' ⊓ ⟨f ⁻¹' V3.1, V3.2.preimage hf⟩)
        refine ⟨N, ⟨hyW', hyV3⟩, coeff y, fun y' hy' => ?_⟩
        obtain ⟨h4, e4⟩ := e ⟨y'.1.1, ⟨y'.1, y'.2, rfl⟩⟩ hy'.1
        have h5 : coeff y' = coeff y := by
          apply (hgen y'.1.1 y'.1.2).1
          show coeff y' • gen y'.1.1 y'.1.2 = coeff y • gen y'.1.1 y'.1.2
          rw [hcoeff y', e4]
          have h6 := congrArg (HA.openGerm O.openModule V3 (f y'.1.1) hy'.2) h3
          rw [HA.openGerm_res, HA.openGerm_res, map_smul] at h6
          exact h6
        show (constStalkEquiv R y'.1).symm (coeff y') = HA.openGerm _ N y'.1 hy' (coeff y)
        rw [h5]
        exact constStalk_symm R y'.1 N hy' (coeff y)
      refine ⟨⟨sfun, hsfun⟩, ?_⟩
      show (⟨Φfun W ⟨sfun, hsfun⟩, _⟩ : pbSub O f (openImg U W)) = τ'
      refine Subtype.ext (funext fun x => ?_)
      show constEval R (toU W x).1 ((constStalkEquiv R (toU W x).1).symm (coeff (toU W x))) •
          gen x.1 (openImg_le U W x.2) = τ'.1 x
      have h7 : constEval R (toU W x).1 ((constStalkEquiv R (toU W x).1).symm (coeff (toU W x))) =
          coeff (toU W x) := (constStalkEquiv R (toU W x).1).apply_symm_apply _
      rw [h7]
      exact hcoeff (toU W x)
  let Ψ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W ⟶
        (HA.restrictOpen (pbModule O f) U).obj W :=
    ModuleCat.ofHom (Φ W) ≫
      HA.restrictOpenSection (pbModule O f) U W (openImg U W) subset_rfl
  have hΨ_bij : ∀ W : Opens U, Function.Bijective ⇑(Ψ W) := fun W =>
    (HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj hsheaf W).comp (hΦ_bij W)
  let compIso (W : (Opens U)ᵒᵖ) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W.unop ≅
        (HA.restrictOpen (pbModule O f) U).obj W.unop :=
    (LinearEquiv.ofBijective (Ψ W.unop).hom (hΨ_bij W.unop)).toModuleIso
  have hnat : ∀ {W W' : (Opens U)ᵒᵖ} (g : W ⟶ W'),
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram.map g ≫ (compIso W').hom =
        (compIso W).hom ≫ (HA.restrictOpen (pbModule O f) U).diagram.map g := by
    intro W W' g
    have hle : W'.unop ≤ W.unop := leOfHom g.unop
    change (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫ Ψ W'.unop =
      Ψ W.unop ≫ (HA.restrictOpen (pbModule O f) U).res W.unop W'.unop hle
    have hΦ_nat :
        (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫
          ModuleCat.ofHom (Φ W'.unop) =
        ModuleCat.ofHom (Φ W.unop) ≫
          (pbModule O f).res (openImg U W.unop) (openImg U W'.unop) (openImg_mono U hle) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      rfl
    unfold Ψ
    rw [← Category.assoc, hΦ_nat, Category.assoc,
      HA.restrictOpenSection_representative (pbModule O f) U W'.unop (openImg_mono U hle)
        subset_rfl,
      Category.assoc,
      HA.restrictOpenSection_res (pbModule O f) U hle (openImg U W.unop) subset_rfl]
  let iso : (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram ≅
      (HA.restrictOpen (pbModule O f) U).diagram :=
    NatIso.ofComponents compIso (fun g => hnat g)
  exact ⟨U, hz0V, ⟨iso.symm⟩⟩

/-- The pullback of an orientation system along a continuous map. -/
def pbSystem (hf : Continuous f) : GA.OrientationSystem Z R where
  openModule := pbModule O f
  sheaf := pb_sheaf O f
  rankOne := pb_rankOne O f hf

/-- Stalks of the pullback. -/
def pbFib (hf : Continuous f) (z : Z) : (pbSystem O f hf).fiber z ≃ₗ[R] O.fiber (f z) :=
  LinearEquiv.ofBijective (pbEval O f z) (pbEval_bijective O f hf z)

theorem pbFib_germ (hf : Continuous f) (z : Z) (U : Opens Z) (hz : z ∈ U) (s : pbSub O f U) :
    pbFib O f hf z (HA.openGerm (pbSystem O f hf).openModule U z hz s) = s.val ⟨z, hz⟩ :=
  pbEval_germ O f z U hz s

end Pullback

/-! ### Local sections along a map -/

section SecAlong

variable {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  (O : GA.OrientationSystem Y R) (j : Z → Y) (K : Set Z)

/-- A family of stalk elements along `j` on `K` which is locally a section. -/
def SecAlong (w : ∀ z : K, O.fiber (j z.val)) : Prop :=
  ∀ z : K, ∃ (V : Opens Y) (a : O.openModule.obj V) (W : Set Z), IsOpen W ∧ z.val ∈ W ∧
    ∀ z' : K, z'.val ∈ W → ∃ h : j z'.val ∈ V, w z' = HA.openGerm O.openModule V (j z'.val) h a

variable {O j K}

theorem secAlong_zero : SecAlong O j K (fun _ => 0) := fun _ =>
  ⟨⊤, 0, univ, isOpen_univ, trivial, fun z' _ =>
    ⟨trivial, (map_zero (HA.openGerm O.openModule ⊤ (j z'.val) trivial).hom).symm⟩⟩

theorem secAlong_add {w w' : ∀ z : K, O.fiber (j z.val)} (h : SecAlong O j K w)
    (h' : SecAlong O j K w') : SecAlong O j K (fun z => w z + w' z) := by
  intro z
  obtain ⟨V, a, W, hW, hz, e⟩ := h z
  obtain ⟨V', b, W', hW', hz', e'⟩ := h' z
  refine ⟨V ⊓ V', O.openModule.res V _ inf_le_left a + O.openModule.res V' _ inf_le_right b,
    W ∩ W', hW.inter hW', ⟨hz, hz'⟩, fun z'' hz'' => ?_⟩
  obtain ⟨h1, e1⟩ := e z'' hz''.1
  obtain ⟨h2, e2⟩ := e' z'' hz''.2
  refine ⟨⟨h1, h2⟩, ?_⟩
  show w z'' + w' z'' = _
  rw [map_add, HA.openGerm_res, HA.openGerm_res, e1, e2]

theorem secAlong_smul {w : ∀ z : K, O.fiber (j z.val)} (r : R) (h : SecAlong O j K w) :
    SecAlong O j K (fun z => r • w z) := by
  intro z
  obtain ⟨V, a, W, hW, hz, e⟩ := h z
  refine ⟨V, r • a, W, hW, hz, fun z' hz' => ?_⟩
  obtain ⟨h1, e1⟩ := e z' hz'
  refine ⟨h1, ?_⟩
  show r • w z' = _
  rw [map_smul, e1]

theorem secAlong_congr {w w' : ∀ z : K, O.fiber (j z.val)} (h : SecAlong O j K w)
    (e : ∀ z, w' z = w z) : SecAlong O j K w' := by
  have : w' = w := funext e
  rw [this]; exact h

/-- Sections of an inducing image. -/
theorem isSection_image (hj : IsInducing j) {w : ∀ z : K, O.fiber (j z.val)}
    (h : SecAlong O j K w) (F : ∀ y : ↥(j '' K), O.fiber y.val)
    (hF : ∀ z : K, F ⟨j z.val, mem_image_of_mem j z.property⟩ = w z) :
    GA.IsSection O (j '' K) F := by
  rintro ⟨x, z0, hz0, rfl⟩
  obtain ⟨V, a, W, hW, hzW, e⟩ := h ⟨z0, hz0⟩
  obtain ⟨W', hW', hWW⟩ := hj.isOpen_iff.1 hW
  have hz0W : j z0 ∈ W' := by
    have : z0 ∈ j ⁻¹' W' := by rw [hWW]; exact hzW
    exact this
  obtain ⟨h0, _⟩ := e ⟨z0, hz0⟩ hzW
  refine ⟨V ⊓ ⟨W', hW'⟩, ⟨h0, hz0W⟩, O.openModule.res V _ inf_le_left a, ?_⟩
  rintro ⟨y, z, hz, rfl⟩ hy
  have hzW' : z ∈ W := by rw [← hWW]; exact hy.2
  obtain ⟨h1, e1⟩ := e ⟨z, hz⟩ hzW'
  rw [HA.openGerm_res]
  exact (hF ⟨z, hz⟩).trans e1

theorem secAlong_pb {Y' : Type} [TopologicalSpace Y'] (f : Y → Y') (hf : Continuous f)
    (O' : GA.OrientationSystem Y' R) (hj : Continuous j)
    (w : ∀ z : K, (pbSystem O' f hf).fiber (j z.val)) :
    SecAlong (pbSystem O' f hf) j K w ↔
      SecAlong O' (fun z => f (j z)) K (fun z => pbFib O' f hf (j z.val) (w z)) := by
  constructor
  · intro h z
    obtain ⟨V, a, W, hW, hzW, e⟩ := h z
    let s : pbSub O' f V := a
    obtain ⟨h0, _⟩ := e z hzW
    obtain ⟨V', b, W', hzW', e'⟩ := s.2 ⟨j z.val, h0⟩
    refine ⟨V', b, W ∩ j ⁻¹' W'.1, hW.inter (W'.2.preimage hj), ⟨hzW, hzW'⟩, fun z' hz' => ?_⟩
    obtain ⟨h1, e1⟩ := e z' hz'.1
    obtain ⟨h2, e2⟩ := e' ⟨j z'.val, h1⟩ hz'.2
    refine ⟨h2, ?_⟩
    change pbFib O' f hf (j z'.val) (w z') = _
    rw [e1]
    exact (pbFib_germ O' f hf (j z'.val) V h1 s).trans e2
  · intro h z
    obtain ⟨V, a, W, hW, hzW, e⟩ := h z
    let U : Opens Y := ⟨f ⁻¹' V.1, V.2.preimage hf⟩
    let s : pbSub O' f U := pbOfSection O' f hf V a U fun _ h => h
    refine ⟨U, s, W, hW, hzW, fun z' hz' => ?_⟩
    obtain ⟨h1, e1⟩ := e z' hz'
    refine ⟨h1, (pbFib O' f hf (j z'.val)).injective ?_⟩
    exact e1.trans (pbFib_germ O' f hf (j z'.val) U h1 s).symm

end SecAlong

/-! ### The normal identifications preserve local sections -/

/-- Pairing the second tensor factor with a functional. -/
def lineEval {M L : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
    (φ : L →ₗ[ℤ] ℤ) : TensorProduct ℤ M L →ₗ[ℤ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℤ M ∘ₗ φ).flip)

theorem lineEval_tmul {M L : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
    (φ : L →ₗ[ℤ] ℤ) (m : M) (l : L) :
    lineEval φ (TensorProduct.tmul ℤ m l) =
      @SMul.smul ℤ M (inferInstance : Module ℤ M).toSMul (φ l) m := rfl

theorem zsmul_zsmul' {G : Type} [AddCommGroup G] (x : G) (m n : ℤ) :
    m • n • x = (m * n) • x := (mul_smul m n x).symm

/-- Integer scalars may be moved across the tensor product. -/
theorem tmul_zsmul_int {M L : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
    (m : M) (l : L) (n : ℤ) :
    TensorProduct.tmul ℤ m (n • l) = TensorProduct.tmul ℤ (n • m) l := by
  have h1 : @SMul.smul ℤ L (inferInstance : Module ℤ L).toSMul n l = n • l :=
    int_smul_eq_zsmul _ n l
  have h2 : @SMul.smul ℤ M (inferInstance : Module ℤ M).toSMul n m = n • m :=
    int_smul_eq_zsmul _ n m
  rw [← h1, ← h2]
  exact (TensorProduct.smul_tmul n m l).symm

theorem exists_frame_int {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y ℤ) (y0 : Y) :
    ∃ V : Opens Y, y0 ∈ V ∧ ∃ σ : O.openModule.obj V, ∀ (y : Y) (hy : y ∈ V),
      Function.Bijective (fun r : ℤ => r • HA.openGerm O.openModule V y hy σ) := by
  obtain ⟨V, hV, σ, h⟩ := exists_frame O y0
  refine ⟨V, hV, σ, fun y hy => ?_⟩
  convert h y hy using 1
  funext r
  exact (int_smul_eq_zsmul _ r _).symm

section Normal

open ImplicitAtlas.Full.VA

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} {S : Type} [PartialOrder S] {σ : Stratification X S} {A : GA.Atlas X ι d}
  {u : ∀ I, A.charts.space I → S} {O : StratumOrientationData S σ.dim}
  (N : NormalOrientationCompatibility σ A u O) (I : Finset ι) (s : S)
  {Z : Type} [TopologicalSpace Z] (j : Z → ↥(regClosedStratum A u I s)) (K : Set Z)

theorem normal_secAlong (hj : Continuous j)
    (sec : ∀ z : K, (N.stratumOrient I s).fiber (j z.val)) (v : (O.line s).carrier)
    (h : SecAlong (N.stratumOrient I s) j K sec) :
    SecAlong (N.regOrient I) (fun z => (j z).val) K
      (fun z => N.normalIso I s (j z.val) (TensorProduct.tmul ℤ (sec z) v)) := by
  intro z
  obtain ⟨V, a, W, hW, hzW, e⟩ := h z
  obtain ⟨h0, _⟩ := e z hzW
  -- apply the section compatibility to the germs of `a`
  let K0 : Set ↥(regClosedStratum A u I s) := V.1
  let sec0 : ∀ x : K0, (N.stratumOrient I s).fiber x.val := fun x =>
    HA.openGerm (N.stratumOrient I s).openModule V x.val x.property a
  have hsec0 : GA.IsSection (N.stratumOrient I s) K0 sec0 := fun x =>
    ⟨V, x.property, a, fun _ _ => rfl⟩
  have h1 := N.normalIso_sections I s K0 sec0 v hsec0
  obtain ⟨V', hV', b, e'⟩ := h1 ⟨(j z.val).val, j z.val, h0, rfl⟩
  refine ⟨V', b, W ∩ j ⁻¹' (V.1 ∩ Subtype.val ⁻¹' V'.1),
    hW.inter ((V.2.inter (V'.2.preimage continuous_subtype_val)).preimage hj),
    ⟨hzW, h0, hV'⟩, fun z' hz' => ?_⟩
  obtain ⟨h2, e2⟩ := e z' hz'.1
  refine ⟨hz'.2.2, ?_⟩
  have h3 := e' ⟨(j z'.val).val, j z'.val, h2, rfl⟩ hz'.2.2
  have key : ∀ (w : K0) (hw : w.val.val = (j z'.val).val),
      (hw ▸ N.normalIso I s w.val (TensorProduct.tmul ℤ (sec0 w) v) :
        (N.regOrient I).fiber (j z'.val).val) =
      N.normalIso I s (j z'.val) (TensorProduct.tmul ℤ (sec z') v) := by
    intro w hw
    have : w = ⟨j z'.val, h2⟩ := Subtype.ext (Subtype.ext hw)
    subst this
    rw [e2]
  exact (key _ _).symm.trans h3

theorem normal_inverse_secAlong (hj : Continuous j)
    (w : ∀ z : K, (N.regOrient I).fiber (j z.val).val) (φ : (O.line s).carrier →ₗ[ℤ] ℤ)
    (h : SecAlong (N.regOrient I) (fun z => (j z).val) K w) :
    SecAlong (N.stratumOrient I s) j K
      (fun z => lineEval φ ((N.normalIso I s (j z.val)).symm (w z))) := by
  intro z0
  obtain ⟨V, hzV, ρ, hρ⟩ := exists_frame_int (N.stratumOrient I s) (j z0.val)
  obtain ⟨e⟩ := (O.line s).rankOne
  let g : (O.line s).carrier := e.symm 1
  have hg : ∀ l : (O.line s).carrier, l = e l • g := by
    intro l
    have h1 : e (e l • g) = e l := by
      rw [map_zsmul, show e g = 1 from e.apply_symm_apply 1, smul_eq_mul, mul_one]
    exact (e.injective h1).symm
  -- the image of the generator is a section
  let germρ : ∀ x : (V.1 : Set ↥(regClosedStratum A u I s)), (N.stratumOrient I s).fiber x.val :=
    fun x => HA.openGerm (N.stratumOrient I s).openModule V x.val x.property ρ
  have hgerm : SecAlong (N.stratumOrient I s) id (V.1 : Set _) germρ := fun _ =>
    ⟨V, ρ, univ, isOpen_univ, trivial, fun x _ => ⟨x.property, rfl⟩⟩
  have hb := normal_secAlong N I s id (V.1 : Set _) continuous_id germρ g hgerm
  obtain ⟨V1, b, W1, hW1, hx1, e1⟩ := hb ⟨j z0.val, hzV⟩
  obtain ⟨V2, c, W2, hW2, hz2, e2⟩ := h z0
  obtain ⟨hb0, hbx⟩ := e1 ⟨j z0.val, hzV⟩ hx1
  obtain ⟨hc0, _⟩ := e2 z0 hz2
  obtain ⟨T, hxT, τ, hτ⟩ := exists_frame_int (N.regOrient I) (j z0.val).val
  obtain ⟨r, hr⟩ := (hτ _ hxT).2 (HA.openGerm (N.regOrient I).openModule V1 _ hb0 b)
  obtain ⟨r', hr'⟩ := (hτ _ hxT).2 (HA.openGerm (N.regOrient I).openModule V2 _ hc0 c)
  obtain ⟨T1, hxT1, i1, i1', eb⟩ := germ_eq_local (N.regOrient I).openModule b (r • τ)
    (j z0.val).val hb0 hxT (by rw [map_zsmul]; exact hr.symm)
  obtain ⟨T2, hxT2, i2, i2', ec⟩ := germ_eq_local (N.regOrient I).openModule c (r' • τ)
    (j z0.val).val hc0 hxT (by rw [map_zsmul]; exact hr'.symm)
  -- every element of the tensor product is a multiple of the generator
  let g1 := germρ ⟨j z0.val, hzV⟩
  have hspan : ∀ q : TensorProduct ℤ ((N.stratumOrient I s).fiber (j z0.val)) (O.line s).carrier,
      ∃ m : ℤ, q = TensorProduct.tmul ℤ (m • g1) g := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [zero_zsmul, TensorProduct.zero_tmul]⟩
    | tmul a l =>
      obtain ⟨α, hα⟩ := (hρ _ hzV).2 a
      have hα' : α • g1 = a := hα
      refine ⟨e l * α, ?_⟩
      conv_lhs => rw [hg l]
      rw [tmul_zsmul_int, ← hα', zsmul_zsmul']
    | add x y hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨m', hm'⟩ := hy
      exact ⟨m + m', by rw [hm, hm', add_zsmul, TensorProduct.add_tmul]⟩
  let Ng : (N.stratumOrient I s).fiber (j z0.val) →+ (N.regOrient I).fiber (j z0.val).val :=
    { toFun := fun a => N.normalIso I s (j z0.val) (TensorProduct.tmul ℤ a g)
      map_zero' := by
        show N.normalIso I s (j z0.val) (TensorProduct.tmul ℤ 0 g) = 0
        rw [TensorProduct.zero_tmul, map_zero]
      map_add' := fun a b => by
        show N.normalIso I s (j z0.val) (TensorProduct.tmul ℤ (a + b) g) =
          N.normalIso I s (j z0.val) (TensorProduct.tmul ℤ a g) +
            N.normalIso I s (j z0.val) (TensorProduct.tmul ℤ b g)
        rw [TensorProduct.add_tmul, map_add] }
  -- the coefficient of the generator is a unit
  have hr1 : r * r = 1 := by
    obtain ⟨m, hm⟩ := hspan ((N.normalIso I s (j z0.val)).symm
      (HA.openGerm (N.regOrient I).openModule T _ hxT τ))
    have h1 : HA.openGerm (N.regOrient I).openModule T _ hxT τ =
        m • (r • HA.openGerm (N.regOrient I).openModule T _ hxT τ) := by
      have h2 := congrArg (N.normalIso I s (j z0.val)) hm
      rw [LinearEquiv.apply_symm_apply] at h2
      have h3 : Ng (m • g1) = m • Ng g1 := map_zsmul Ng m g1
      refine h2.trans (h3.trans ?_)
      congr 1
      exact hbx.trans hr.symm
    have h3 : (1 : ℤ) • HA.openGerm (N.regOrient I).openModule T _ hxT τ =
        (m * r) • HA.openGerm (N.regOrient I).openModule T _ hxT τ := by
      rw [one_zsmul, ← zsmul_zsmul']; exact h1
    have h4 : (1 : ℤ) = m * r := (hτ _ hxT).1 h3
    have h5 : r * m = 1 := by rw [mul_comm]; exact h4.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with h | h <;> rw [h] <;> norm_num
  refine ⟨V, (r' * r * φ g) • ρ,
    W2 ∩ j ⁻¹' (V.1 ∩ W1 ∩ Subtype.val ⁻¹' (T1.1 ∩ T2.1)),
    hW2.inter (((V.2.inter hW1).inter
      ((T1.2.inter T2.2).preimage continuous_subtype_val)).preimage hj),
    ⟨hz2, ⟨hzV, hx1⟩, hxT1, hxT2⟩, fun z hz => ?_⟩
  have hzV' : j z.val ∈ V := hz.2.1.1
  refine ⟨hzV', ?_⟩
  obtain ⟨h1, e1'⟩ := e1 ⟨j z.val, hzV'⟩ hz.2.1.2
  obtain ⟨h2, e2'⟩ := e2 z hz.1
  have hT1 : (j z.val).val ∈ T1 := hz.2.2.1
  have hT2 : (j z.val).val ∈ T2 := hz.2.2.2
  have hbz : HA.openGerm (N.regOrient I).openModule V1 _ h1 b =
      r • HA.openGerm (N.regOrient I).openModule T _ (i1' hT1) τ := by
    have h := congrArg (HA.openGerm (N.regOrient I).openModule T1 (j z.val).val hT1) eb
    rw [HA.openGerm_res, HA.openGerm_res, map_zsmul] at h
    exact h
  have hcz : HA.openGerm (N.regOrient I).openModule V2 _ h2 c =
      r' • HA.openGerm (N.regOrient I).openModule T _ (i1' hT1) τ := by
    have h := congrArg (HA.openGerm (N.regOrient I).openModule T2 (j z.val).val hT2) ec
    rw [HA.openGerm_res, HA.openGerm_res, map_zsmul] at h
    exact h
  have hw : w z = (r' * r) •
      N.normalIso I s (j z.val) (TensorProduct.tmul ℤ (germρ ⟨j z.val, hzV'⟩) g) := by
    have h3 : N.normalIso I s (j z.val) (TensorProduct.tmul ℤ (germρ ⟨j z.val, hzV'⟩) g) =
        r • HA.openGerm (N.regOrient I).openModule T _ (i1' hT1) τ := e1'.trans hbz
    rw [h3, zsmul_zsmul', mul_assoc, hr1, mul_one]
    exact e2'.trans hcz
  have hl : lineEval φ (TensorProduct.tmul ℤ (germρ ⟨j z.val, hzV'⟩) g) =
      φ g • germρ ⟨j z.val, hzV'⟩ := by
    exact (lineEval_tmul φ _ g).trans (int_smul_eq_zsmul _ _ _)
  show lineEval φ ((N.normalIso I s (j z.val)).symm (w z)) = _
  rw [hw, map_zsmul (N.normalIso I s (j z.val)).symm, LinearEquiv.symm_apply_apply, map_zsmul,
    hl, zsmul_zsmul', map_zsmul]

end Normal

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

end
