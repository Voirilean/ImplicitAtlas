import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.Basic

/-!
# The orientation system of a disjoint union (Pardon, arXiv:1309.2370v6, Lemma 5.2.3)

`o_{X ⊔ Y} = i_{X*} o_X ⊕ i_{Y*} o_Y`: the sections over an open `U` are the pairs of sections
over the two preimages of `U`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.VA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## A generator of the germs gives a local trivialisation -/

section Frame

variable {X : Type} [TopologicalSpace X]

theorem rankOne_of_frame (F : HA.OpenModule R X) (V : Opens X) (σ : F.obj V)
    (h : ∀ (y : X) (hy : y ∈ V),
      Function.Bijective (fun r : R => r • HA.openGerm F V y hy σ)) :
    Nonempty ((HA.restrictOpen F V).diagram ≅
      (HA.constantOpen (X := V) (ModuleCat.of R R)).diagram) := by
  let σW : ∀ W : Opens V, F.obj (DR.DualSheaf.img V W) := fun W =>
    F.res V (DR.DualSheaf.img V W) (DR.DualSheaf.img_le V W) σ
  have hres : ∀ (W W' : Opens V) (i : W' ≤ W),
      (HA.rawInverseOpen (HA.openInclusion V) F).res W W' i
          (DR.DualSheaf.kappa V F W (σW W)) = DR.DualSheaf.kappa V F W' (σW W') := by
    intro W W' i
    rw [DR.DualSheaf.kappa_res]
    refine congrArg _ ?_
    exact ConcreteCategory.congr_hom (F.res_comp V _ _ (DR.DualSheaf.img_le V W)
      (DR.DualSheaf.img_mono V i)) σ
  let φ : (HA.constantPresheaf (X := V) (ModuleCat.of R R)).Hom
      (HA.rawInverseOpen (HA.openInclusion V) F) :=
    { app := fun W => ModuleCat.ofHom
        ((LinearMap.id (R := R) (M := R)).smulRight (DR.DualSheaf.kappa V F W.unop (σW W.unop)))
      naturality := fun W W' i => by
        refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
        change (r : R) • DR.DualSheaf.kappa V F W'.unop (σW W'.unop) =
          (HA.rawInverseOpen (HA.openInclusion V) F).res W.unop W'.unop (leOfHom i.unop)
            ((r : R) • DR.DualSheaf.kappa V F W.unop (σW W.unop))
        exact ((congrArg (fun z => (r : R) • z) (hres W.unop W'.unop (leOfHom i.unop))).symm).trans
          (map_smul ((HA.rawInverseOpen (HA.openInclusion V) F).res W.unop W'.unop
            (leOfHom i.unop)).hom r _).symm }
  have hgerm : ∀ (W : Opens V) (y : V) (hy : y ∈ W),
      HA.openGerm F (DR.DualSheaf.img V W) y.1 ⟨y, hy, rfl⟩ (σW W) =
        HA.openGerm F V y.1 y.2 σ := fun W y hy =>
    HA.openGerm_res F (DR.DualSheaf.img_le V W) y.1 ⟨y, hy, rfl⟩ σ
  have hinj : ∀ y : V, Function.Injective (HA.aroundStalkMap φ {y}) := by
    intro y
    refine (injective_iff_map_eq_zero (HA.aroundStalkMap φ {y}).hom).2 fun x hx => ?_
    obtain ⟨W, r, rfl⟩ :=
      XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ x
    have hyW : y ∈ W.1 := W.2 rfl
    have h1 : HA.openGerm (HA.rawInverseOpen (HA.openInclusion V) F) W.1 y hyW
        ((r : R) • DR.DualSheaf.kappa V F W.1 (σW W.1)) = 0 :=
      (ConcreteCategory.congr_hom (HA.aroundStalkMap_ι φ {y} (op W)) r).symm.trans hx
    obtain ⟨W', hyW', hW', hz⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := HA.rawInverseOpen (HA.openInclusion V) F)
        W.1 y hyW _).1 h1
    have hz' : DR.DualSheaf.kappa V F W' ((r : R) • σW W') = 0 := by
      refine (map_smul (DR.DualSheaf.kappa V F W').hom (r : R) (σW W')).trans ?_
      exact ((congrArg (fun z => (r : R) • z) (hres W.1 W' hW')).symm.trans
        (map_smul ((HA.rawInverseOpen (HA.openInclusion V) F).res W.1 W' hW').hom (r : R)
          _).symm).trans hz
    have h2 : (r : R) • σW W' = 0 :=
      (injective_iff_map_eq_zero (DR.DualSheaf.kappa V F W').hom).1
        (DR.DualSheaf.kappa_bijective V F W').1 _ hz'
    have h3 : (r : R) • HA.openGerm F V y.1 y.2 σ = 0 := by
      rw [← hgerm W' y hyW']
      refine (map_smul (HA.openGerm F (DR.DualSheaf.img V W') y.1 ⟨y, hyW', rfl⟩).hom
        (r : R) (σW W')).symm.trans ?_
      rw [h2, map_zero]
    have h4 : (r : R) = 0 := (h y.1 y.2).1 (by simpa using h3)
    have h5 : r = 0 := h4
    rw [h5]
    exact map_zero (colimit.ι (HA.openAroundDiagram
      (HA.constantPresheaf (X := V) (ModuleCat.of R R)) {y}) (op W)).hom
  have hsurj : ∀ (W : Opens V) (a : (HA.rawInverseOpen (HA.openInclusion V) F).obj W) (y : V),
      y ∈ W → ∃ (W' : Opens V) (_ : y ∈ W') (hW : W' ≤ W)
        (b : (HA.constantPresheaf (X := V) (ModuleCat.of R R)).obj W'),
        (HA.rawInverseOpen (HA.openInclusion V) F).res W W' hW a = φ.app (op W') b := by
    intro W a y hy
    obtain ⟨a', ha'⟩ := (DR.DualSheaf.kappa_bijective V F W).2 a
    have hyi : y.1 ∈ DR.DualSheaf.img V W := ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := (h y.1 y.2).2 (HA.openGerm F (DR.DualSheaf.img V W) y.1 hyi a')
    have h1 : HA.openGerm F (DR.DualSheaf.img V W) y.1 hyi a' =
        HA.openGerm F (DR.DualSheaf.img V W) y.1 hyi (r • σW W) := by
      rw [← hr]
      refine (congrArg (fun z => r • z) (hgerm W y hy).symm).trans ?_
      exact (map_smul (HA.openGerm F (DR.DualSheaf.img V W) y.1 hyi).hom r (σW W)).symm
    obtain ⟨N, hyN, i₁, i₂, e⟩ :=
      Strata.germ_eq_local F a' (r • σW W) y.1 hyi hyi h1
    let W' : Opens V := Opens.comap (HA.openInclusion V) N ⊓ W
    have hW' : W' ≤ W := inf_le_right
    have hN : DR.DualSheaf.img V W' ≤ N := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    refine ⟨W', ⟨hyN, hy⟩, hW', r, ?_⟩
    rw [← ha', DR.DualSheaf.kappa_res]
    change DR.DualSheaf.kappa V F W' (F.res (DR.DualSheaf.img V W) (DR.DualSheaf.img V W')
        (DR.DualSheaf.img_mono V hW') a') = (r : R) • DR.DualSheaf.kappa V F W' (σW W')
    refine (congrArg (DR.DualSheaf.kappa V F W') ?_).trans
      (map_smul (DR.DualSheaf.kappa V F W').hom r (σW W'))
    have c1 := ConcreteCategory.congr_hom
      (F.res_comp (DR.DualSheaf.img V W) N (DR.DualSheaf.img V W') i₁ hN) a'
    have c2 := ConcreteCategory.congr_hom
      (F.res_comp (DR.DualSheaf.img V W) N (DR.DualSheaf.img V W') i₁ hN) (r • σW W)
    have c3 : F.res (DR.DualSheaf.img V W) (DR.DualSheaf.img V W')
        (DR.DualSheaf.img_mono V hW') (r • σW W) = r • σW W' := by
      refine (map_smul (F.res _ _ (DR.DualSheaf.img_mono V hW')).hom r (σW W)).trans ?_
      refine congrArg (fun z => r • z) ?_
      exact ConcreteCategory.congr_hom (F.res_comp V _ _ (DR.DualSheaf.img_le V W)
        (DR.DualSheaf.img_mono V hW')) σ
    exact c1.symm.trans ((congrArg (F.res N _ hN) e).trans (c2.trans c3))
  have hiso : ∀ W : (Opens V)ᵒᵖ, IsIso ((HA.sheafifyOpenMap φ).app W) := by
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    exact XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.bijective_germSectionsMap φ hinj
      hsurj W.unop
  have : IsIso (HA.sheafifyOpenMap φ) := NatIso.isIso_of_isIso_app _
  exact ⟨(asIso (HA.sheafifyOpenMap φ)).symm⟩

end Frame

/-! ## The product system -/

section Prod

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def inl : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩

def inr : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩

def pre {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z)) (U : Opens Z) :
    Opens X :=
  ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩

theorem pre_mono {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z))
    {U V : Opens Z} (h : V ≤ U) : pre f V ≤ pre f U :=
  fun _ hx => h hx

def prodModule (F : HA.OpenModule R X) (G : HA.OpenModule R Y) : HA.OpenModule R (X ⊕ Y) where
  obj U := ModuleCat.of R (F.obj (pre inl U) × G.obj (pre inr U))
  res U V h := ModuleCat.ofHom (LinearMap.prodMap (F.res _ _ (pre_mono inl h)).hom
    (G.res _ _ (pre_mono inr h)).hom)
  res_id U := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact Prod.ext (ConcreteCategory.congr_hom (F.res_id _) a.1)
      (ConcreteCategory.congr_hom (G.res_id _) a.2)
  res_comp U V W h k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact Prod.ext (ConcreteCategory.congr_hom (F.res_comp _ _ _ (pre_mono inl h)
        (pre_mono inl k)) a.1)
      (ConcreteCategory.congr_hom (G.res_comp _ _ _ (pre_mono inr h) (pre_mono inr k)) a.2)

theorem prodModule_sheaf (F : HA.OpenModule R X) (G : HA.OpenModule R Y)
    (hF : HA.OpenSheafCondition F) (hG : HA.OpenSheafCondition G) :
    HA.OpenSheafCondition (prodModule F G) := by
  intro A U s hs
  have coverl : pre inl (⨆ a, U a) ≤ ⨆ a, pre (inl : C(X, X ⊕ Y)) (U a) := by
    intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (show (inl x : X ⊕ Y) ∈ ⨆ a, U a from hx)
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  have coverr : pre inr (⨆ a, U a) ≤ ⨆ a, pre (inr : C(Y, X ⊕ Y)) (U a) := by
    intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (show (inr x : X ⊕ Y) ∈ ⨆ a, U a from hx)
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  obtain ⟨t1, h1⟩ := DR.DualSheaf.sheaf_glue hF (fun a => pre inl (U a))
    (fun a => pre_mono inl (le_iSup U a)) coverl (fun a => (s a).1)
    (fun a b => congrArg Prod.fst (hs a b))
  obtain ⟨t2, h2⟩ := DR.DualSheaf.sheaf_glue hG (fun a => pre inr (U a))
    (fun a => pre_mono inr (le_iSup U a)) coverr (fun a => (s a).2)
    (fun a b => congrArg Prod.snd (hs a b))
  refine ⟨(t1, t2), fun a => Prod.ext (h1 a) (h2 a), fun t' ht' => ?_⟩
  refine Prod.ext ?_ ?_
  · exact DR.DualSheaf.sheaf_sep hF (fun a => pre inl (U a))
      (fun a => pre_mono inl (le_iSup U a)) coverl _ _
      (fun a => (congrArg Prod.fst (ht' a)).trans (h1 a).symm)
  · exact DR.DualSheaf.sheaf_sep hG (fun a => pre inr (U a))
      (fun a => pre_mono inr (le_iSup U a)) coverr _ _
      (fun a => (congrArg Prod.snd (ht' a)).trans (h2 a).symm)

/-- Sections of a sheaf over an open without points are all equal. -/
theorem eq_of_empty {Z : Type} [TopologicalSpace Z] {E : HA.OpenModule R Z}
    (hE : HA.OpenSheafCondition E) (U : Opens Z) (hU : ∀ x, x ∉ U) (a b : E.obj U) : a = b :=
  DR.DualSheaf.sheaf_sep hE (I := Empty) (fun e => e.elim) (fun e => e.elim)
    (fun x hx => absurd hx (hU x)) a b (fun e => e.elim)

def inlImg (N : Opens X) : Opens (X ⊕ Y) := ⟨Sum.inl '' N.1, isOpenMap_inl _ N.2⟩

def inrImg (N : Opens Y) : Opens (X ⊕ Y) := ⟨Sum.inr '' N.1, isOpenMap_inr _ N.2⟩

theorem pre_inl_inlImg (N : Opens X) : pre inl (inlImg (Y := Y) N) ≤ N := by
  rintro x ⟨x', hx', e⟩
  exact Sum.inl_injective e ▸ hx'

theorem pre_inr_inrImg (N : Opens Y) : pre inr (inrImg (X := X) N) ≤ N := by
  rintro x ⟨x', hx', e⟩
  exact Sum.inr_injective e ▸ hx'

theorem not_mem_pre_inr_inlImg (N : Opens X) (y : Y) : y ∉ pre inr (inlImg (Y := Y) N) := by
  rintro ⟨x', _, e⟩
  exact Sum.inl_ne_inr e

theorem not_mem_pre_inl_inrImg (N : Opens Y) (x : X) : x ∉ pre inl (inrImg (X := X) N) := by
  rintro ⟨x', _, e⟩
  exact Sum.inr_ne_inl e

theorem inlImg_le {N : Opens X} {U : Opens (X ⊕ Y)} (h : N ≤ pre inl U) : inlImg N ≤ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

theorem inrImg_le {N : Opens Y} {U : Opens (X ⊕ Y)} (h : N ≤ pre inr U) : inrImg N ≤ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

variable (F : HA.OpenModule R X) (G : HA.OpenModule R Y)

/-- The germ of the first component. -/
def stalkFst (y : X) : HA.openStalk (prodModule F G) (Sum.inl y) ⟶ HA.openStalk F y :=
  colimit.desc (HA.openAroundDiagram (prodModule F G) {Sum.inl y})
    { pt := HA.openStalk F y
      ι :=
        { app := fun W => ModuleCat.ofHom
            (X := F.obj (pre inl W.unop.1) × G.obj (pre inr W.unop.1)) (Y := F.obj (pre inl W.unop.1))
            (LinearMap.fst R _ _) ≫ HA.openGerm F (pre inl W.unop.1) y (W.unop.2 rfl)
          naturality := fun W W' i => by
            refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
            exact HA.openGerm_res F (pre_mono inl (leOfHom i.unop)) y (W'.unop.2 rfl) _ } }

def stalkSnd (y : Y) : HA.openStalk (prodModule F G) (Sum.inr y) ⟶ HA.openStalk G y :=
  colimit.desc (HA.openAroundDiagram (prodModule F G) {Sum.inr y})
    { pt := HA.openStalk G y
      ι :=
        { app := fun W => ModuleCat.ofHom
            (X := F.obj (pre inl W.unop.1) × G.obj (pre inr W.unop.1)) (Y := G.obj (pre inr W.unop.1))
            (LinearMap.snd R _ _) ≫ HA.openGerm G (pre inr W.unop.1) y (W.unop.2 rfl)
          naturality := fun W W' i => by
            refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
            exact HA.openGerm_res G (pre_mono inr (leOfHom i.unop)) y (W'.unop.2 rfl) _ } }

theorem stalkFst_openGerm (y : X) (U : Opens (X ⊕ Y)) (h : Sum.inl y ∈ U)
    (p : (prodModule F G).obj U) :
    stalkFst F G y (HA.openGerm (prodModule F G) U (Sum.inl y) h p) =
      HA.openGerm F (pre inl U) y h p.1 := by
  show (colimit.ι (HA.openAroundDiagram (prodModule F G) {Sum.inl y})
      (op ⟨U, Set.singleton_subset_iff.mpr h⟩) ≫ stalkFst F G y).hom p = _
  unfold stalkFst
  rw [colimit.ι_desc]
  rfl

theorem stalkSnd_openGerm (y : Y) (U : Opens (X ⊕ Y)) (h : Sum.inr y ∈ U)
    (p : (prodModule F G).obj U) :
    stalkSnd F G y (HA.openGerm (prodModule F G) U (Sum.inr y) h p) =
      HA.openGerm G (pre inr U) y h p.2 := by
  show (colimit.ι (HA.openAroundDiagram (prodModule F G) {Sum.inr y})
      (op ⟨U, Set.singleton_subset_iff.mpr h⟩) ≫ stalkSnd F G y).hom p = _
  unfold stalkSnd
  rw [colimit.ι_desc]
  rfl

theorem stalkFst_bijective (hG : HA.OpenSheafCondition G) (y : X) :
    Function.Bijective (stalkFst F G y) := by
  constructor
  · refine (injective_iff_map_eq_zero (stalkFst F G y).hom).2 fun x hx => ?_
    obtain ⟨W, p, rfl⟩ :=
      XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ x
    have hyW : Sum.inl y ∈ W.1 := W.2 rfl
    have h1 : HA.openGerm F (pre inl W.1) y hyW p.1 = 0 :=
      (stalkFst_openGerm F G y W.1 hyW p).symm.trans hx
    obtain ⟨N, hyN, hN, hz⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := F) _ y hyW _).1 h1
    have hU : inlImg (Y := Y) N ≤ W.1 := inlImg_le hN
    have hp : (prodModule F G).res W.1 (inlImg N) hU p = 0 := by
      refine Prod.ext ?_ (eq_of_empty hG _ (not_mem_pre_inr_inlImg N) _ _)
      have c := ConcreteCategory.congr_hom
        (F.res_comp (pre inl W.1) N (pre inl (inlImg (Y := Y) N)) hN (pre_inl_inlImg N)) p.1
      exact c.symm.trans ((congrArg (F.res N _ (pre_inl_inlImg N)) hz).trans (map_zero _))
    have hmem : Sum.inl y ∈ inlImg (Y := Y) N := ⟨y, hyN, rfl⟩
    change HA.openGerm (prodModule F G) W.1 (Sum.inl y) hyW p = 0
    rw [← HA.openGerm_res (prodModule F G) hU (Sum.inl y) hmem p, hp, map_zero]
  · intro z
    obtain ⟨W, a, rfl⟩ :=
      XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ z
    have hyW : y ∈ W.1 := W.2 rfl
    have hmem : Sum.inl y ∈ inlImg (Y := Y) W.1 := ⟨y, hyW, rfl⟩
    refine ⟨HA.openGerm (prodModule F G) (inlImg W.1) (Sum.inl y) hmem
      ((F.res W.1 _ (pre_inl_inlImg W.1) a, 0) :
        F.obj (pre inl (inlImg W.1)) × G.obj (pre inr (inlImg W.1))), ?_⟩
    refine (stalkFst_openGerm F G y _ hmem _).trans ?_
    exact HA.openGerm_res F (pre_inl_inlImg W.1) y hmem a

theorem stalkSnd_bijective (hF : HA.OpenSheafCondition F) (y : Y) :
    Function.Bijective (stalkSnd F G y) := by
  constructor
  · refine (injective_iff_map_eq_zero (stalkSnd F G y).hom).2 fun x hx => ?_
    obtain ⟨W, p, rfl⟩ :=
      XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ x
    have hyW : Sum.inr y ∈ W.1 := W.2 rfl
    have h1 : HA.openGerm G (pre inr W.1) y hyW p.2 = 0 :=
      (stalkSnd_openGerm F G y W.1 hyW p).symm.trans hx
    obtain ⟨N, hyN, hN, hz⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := G) _ y hyW _).1 h1
    have hU : inrImg (X := X) N ≤ W.1 := inrImg_le hN
    have hp : (prodModule F G).res W.1 (inrImg N) hU p = 0 := by
      refine Prod.ext (eq_of_empty hF _ (not_mem_pre_inl_inrImg N) _ _) ?_
      have c := ConcreteCategory.congr_hom
        (G.res_comp (pre inr W.1) N (pre inr (inrImg (X := X) N)) hN (pre_inr_inrImg N)) p.2
      exact c.symm.trans ((congrArg (G.res N _ (pre_inr_inrImg N)) hz).trans (map_zero _))
    have hmem : Sum.inr y ∈ inrImg (X := X) N := ⟨y, hyN, rfl⟩
    change HA.openGerm (prodModule F G) W.1 (Sum.inr y) hyW p = 0
    rw [← HA.openGerm_res (prodModule F G) hU (Sum.inr y) hmem p, hp, map_zero]
  · intro z
    obtain ⟨W, a, rfl⟩ :=
      XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ z
    have hyW : y ∈ W.1 := W.2 rfl
    have hmem : Sum.inr y ∈ inrImg (X := X) W.1 := ⟨y, hyW, rfl⟩
    refine ⟨HA.openGerm (prodModule F G) (inrImg W.1) (Sum.inr y) hmem
      ((0, G.res W.1 _ (pre_inr_inrImg W.1) a) :
        F.obj (pre inl (inrImg W.1)) × G.obj (pre inr (inrImg W.1))), ?_⟩
    refine (stalkSnd_openGerm F G y _ hmem _).trans ?_
    exact HA.openGerm_res G (pre_inr_inrImg W.1) y hmem a

end Prod

/-! ## The orientation system of the union -/

section System

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem Y R)

def unionSystem : GA.OrientationSystem (X ⊕ Y) R where
  openModule := prodModule O.openModule O'.openModule
  sheaf := prodModule_sheaf _ _ O.sheaf O'.sheaf
  rankOne := by
    rintro (x | x)
    · obtain ⟨V0, hx, σ, hσ⟩ := Strata.exists_frame O x
      refine ⟨inlImg V0, ⟨x, hx, rfl⟩, rankOne_of_frame _ (inlImg V0)
        ((O.openModule.res V0 _ (pre_inl_inlImg V0) σ, 0) :
          O.openModule.obj (pre inl (inlImg V0)) ×
            O'.openModule.obj (pre inr (inlImg V0))) ?_⟩
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hmem : Sum.inl y ∈ inlImg (Y := Y) V0 := ⟨y, hy, rfl⟩
      let Φ := LinearEquiv.ofBijective (stalkFst O.openModule O'.openModule y).hom
        (stalkFst_bijective _ _ O'.sheaf y)
      have e : (fun r : R => Φ (r • HA.openGerm (prodModule O.openModule O'.openModule)
          (inlImg V0) (Sum.inl y) hmem (O.openModule.res V0 _ (pre_inl_inlImg V0) σ, 0))) =
          fun r : R => r • HA.openGerm O.openModule V0 y hy σ := by
        funext r
        refine (map_smul Φ r _).trans (congrArg (fun w => r • w) ?_)
        refine (stalkFst_openGerm _ _ y _ hmem _).trans ?_
        exact HA.openGerm_res O.openModule (pre_inl_inlImg V0) y hmem σ
      have := hσ y hy
      rw [← e] at this
      exact (Function.Bijective.of_comp_iff' Φ.bijective _).1 this
    · obtain ⟨V0, hx, σ, hσ⟩ := Strata.exists_frame O' x
      refine ⟨inrImg V0, ⟨x, hx, rfl⟩, rankOne_of_frame _ (inrImg V0)
        ((0, O'.openModule.res V0 _ (pre_inr_inrImg V0) σ) :
          O.openModule.obj (pre inl (inrImg V0)) ×
            O'.openModule.obj (pre inr (inrImg V0))) ?_⟩
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hmem : Sum.inr y ∈ inrImg (X := X) V0 := ⟨y, hy, rfl⟩
      let Φ := LinearEquiv.ofBijective (stalkSnd O.openModule O'.openModule y).hom
        (stalkSnd_bijective _ _ O.sheaf y)
      have e : (fun r : R => Φ (r • HA.openGerm (prodModule O.openModule O'.openModule)
          (inrImg V0) (Sum.inr y) hmem (0, O'.openModule.res V0 _ (pre_inr_inrImg V0) σ))) =
          fun r : R => r • HA.openGerm O'.openModule V0 y hy σ := by
        funext r
        refine (map_smul Φ r _).trans (congrArg (fun w => r • w) ?_)
        refine (stalkSnd_openGerm _ _ y _ hmem _).trans ?_
        exact HA.openGerm_res O'.openModule (pre_inr_inrImg V0) y hmem σ
      have := hσ y hy
      rw [← e] at this
      exact (Function.Bijective.of_comp_iff' Φ.bijective _).1 this

/-- The frames of the stalks of the union system at the two parts. -/
def fiberFst (y : X) : (unionSystem O O').fiber (Sum.inl y) ≃ₗ[R] O.fiber y :=
  LinearEquiv.ofBijective (stalkFst O.openModule O'.openModule y).hom
    (stalkFst_bijective _ _ O'.sheaf y)

def fiberSnd (y : Y) : (unionSystem O O').fiber (Sum.inr y) ≃ₗ[R] O'.fiber y :=
  LinearEquiv.ofBijective (stalkSnd O.openModule O'.openModule y).hom
    (stalkSnd_bijective _ _ O.sheaf y)

theorem fiberFst_openGerm (y : X) (U : Opens (X ⊕ Y)) (h : Sum.inl y ∈ U)
    (p : (unionSystem O O').openModule.obj U) :
    fiberFst O O' y (HA.openGerm (unionSystem O O').openModule U (Sum.inl y) h p) =
      HA.openGerm O.openModule (pre inl U) y h
        (p : O.openModule.obj (pre inl U) × O'.openModule.obj (pre inr U)).1 :=
  stalkFst_openGerm _ _ y U h p

theorem fiberSnd_openGerm (y : Y) (U : Opens (X ⊕ Y)) (h : Sum.inr y ∈ U)
    (p : (unionSystem O O').openModule.obj U) :
    fiberSnd O O' y (HA.openGerm (unionSystem O O').openModule U (Sum.inr y) h p) =
      HA.openGerm O'.openModule (pre inr U) y h
        (p : O.openModule.obj (pre inl U) × O'.openModule.obj (pre inr U)).2 :=
  stalkSnd_openGerm _ _ y U h p

/-- The restrictions of sections to the two parts. -/
def thetaFst : (unionSystem O O').openModule.Hom (HA.directOpen inl O.openModule) where
  app U := ModuleCat.ofHom
    (X := O.openModule.obj (pre inl U.unop) × O'.openModule.obj (pre inr U.unop))
    (Y := O.openModule.obj (pre inl U.unop)) (LinearMap.fst R _ _)
  naturality _ _ _ := rfl

def thetaSnd : (unionSystem O O').openModule.Hom (HA.directOpen inr O'.openModule) where
  app U := ModuleCat.ofHom
    (X := O.openModule.obj (pre inl U.unop) × O'.openModule.obj (pre inr U.unop))
    (Y := O'.openModule.obj (pre inr U.unop)) (LinearMap.snd R _ _)
  naturality _ _ _ := rfl

/-! ## The sheaves of sections vanishing on the boundary -/

variable (B : Set (X ⊕ Y)) (B1 : Set X) (B2 : Set Y)

theorem mem_vanishing_union (h1 : ∀ x, Sum.inl x ∈ B ↔ x ∈ B1)
    (h2 : ∀ y, Sum.inr y ∈ B ↔ y ∈ B2) (U : Opens (X ⊕ Y))
    (p : (unionSystem O O').openModule.obj U) :
    p ∈ VA.vanishingSubmodule (unionSystem O O') B U ↔
      (p : O.openModule.obj (pre inl U) × O'.openModule.obj (pre inr U)).1 ∈
          VA.vanishingSubmodule O B1 (pre inl U) ∧
        (p : O.openModule.obj (pre inl U) × O'.openModule.obj (pre inr U)).2 ∈
          VA.vanishingSubmodule O' B2 (pre inr U) := by
  constructor
  · intro hp
    constructor
    · intro x hx hB
      have := hp (Sum.inl x) hx ((h1 x).2 hB)
      rw [← fiberFst_openGerm O O' x U hx p, this, map_zero]
    · intro x hx hB
      have := hp (Sum.inr x) hx ((h2 x).2 hB)
      rw [← fiberSnd_openGerm O O' x U hx p, this, map_zero]
  · rintro ⟨hp1, hp2⟩ (x | x) hx hB
    · apply (fiberFst O O' x).injective
      rw [map_zero, fiberFst_openGerm]
      exact hp1 x hx ((h1 x).1 hB)
    · apply (fiberSnd O O' x).injective
      rw [map_zero, fiberSnd_openGerm]
      exact hp2 x hx ((h2 x).1 hB)

def thetaRelFst (h1 : ∀ x, Sum.inl x ∈ B ↔ x ∈ B1) (h2 : ∀ y, Sum.inr y ∈ B ↔ y ∈ B2) :
    (VA.vanishingOpen (unionSystem O O') B).Hom
      (HA.directOpen inl (VA.vanishingOpen O B1)) where
  app U := ModuleCat.ofHom
    (X := VA.vanishingSubmodule (unionSystem O O') B U.unop)
    (Y := VA.vanishingSubmodule O B1 (pre inl U.unop))
    { toFun := fun a => ⟨_, ((mem_vanishing_union O O' B B1 B2 h1 h2 U.unop a.1).1 a.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

def thetaRelSnd (h1 : ∀ x, Sum.inl x ∈ B ↔ x ∈ B1) (h2 : ∀ y, Sum.inr y ∈ B ↔ y ∈ B2) :
    (VA.vanishingOpen (unionSystem O O') B).Hom
      (HA.directOpen inr (VA.vanishingOpen O' B2)) where
  app U := ModuleCat.ofHom
    (X := VA.vanishingSubmodule (unionSystem O O') B U.unop)
    (Y := VA.vanishingSubmodule O' B2 (pre inr U.unop))
    { toFun := fun a => ⟨_, ((mem_vanishing_union O O' B B1 B2 h1 h2 U.unop a.1).1 a.2).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

end System

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

end
