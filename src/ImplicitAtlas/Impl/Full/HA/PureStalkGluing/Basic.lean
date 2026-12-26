import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Sheaf

/-! Gluing stalkwise isomorphisms `H⁰F({x}) ≅ G_x` of a pure `K`-complex into an isomorphism
of `H⁰F` with the compactly indexed sections of an open sheaf `G` (Pardon A.1.8, A.6.5). -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.XP.SheafImages

namespace ImplicitAtlas.Impl.Full.HA.PureStalkGluing

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- The point `y`, as a compact set. -/
abbrev pt (y : X) : KSet X := ⟨{y}, isCompact_singleton⟩

/-- Sections of an open sheaf are determined by their germs. -/
theorem eq_of_germs (G : OpenModule R X) (hG : OpenSheafCondition G) (U : Opens X)
    (a b : G.obj U) (h : ∀ (y : X) (hy : y ∈ U),
      (openGerm G U y hy).hom a = (openGerm G U y hy).hom b) : a = b := by
  have nbhd : ∀ y : U, ∃ (N : Opens X) (i : N ≤ U), y.1 ∈ N ∧ (G.res U N i).hom (a - b) = 0 := by
    intro y
    have h0 : (aroundι G U (pt y.1) (Set.singleton_subset_iff.2 y.2)).hom (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 (h y.1 y.2)
    obtain ⟨N, hN, i, hi⟩ := germ_eq_zero G (pt y.1) U _ (a - b) h0
    exact ⟨N, i, hN rfl, hi⟩
  choose N i hyN hN using nbhd
  exact sub_eq_zero.1 (sheaf_zero G hG (fun y : U => N y) U i
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN _⟩) (a - b) hN)

/-- An element of a compact sheaf whose values at all points vanish is zero. -/
theorem eq_zero_of_points [T2Space X] [LocallyCompactSpace X] (H : CompactModule R X)
    (hH : CompactSheafCondition H) (K : KSet X) (x : H.obj K)
    (h : ∀ (y : X) (hy : y ∈ K.1),
      (H.res K (pt y) (Set.singleton_subset_iff.2 hy)).hom x = 0) : x = 0 := by
  haveI := hH.2.2 K
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((alphaCounit H).app (op K))).2 x
  obtain ⟨W, hW, t, ht⟩ := germ_rep (alphaToOpen H) K z
  have hx : (insideπ H W K hW).hom t = x := by
    rw [← hz, ← ht]
    exact (congrArg (fun f => f.hom t) (aroundι_alphaCounit H W K hW)).symm
  have nbhd : ∀ y : K.1, ∃ (N : Opens X) (i : N ≤ W), y.1 ∈ N ∧
      ((alphaToOpen H).res W N i).hom t = 0 := by
    intro y
    have hyW : ({y.1} : Set X) ⊆ W.1 := Set.singleton_subset_iff.2 (hW y.2)
    haveI := hH.2.2 (pt y.1)
    have h0 : (aroundι (alphaToOpen H) W (pt y.1) hyW).hom t = 0 := by
      apply (ConcreteCategory.bijective_of_isIso ((alphaCounit H).app (op (pt y.1)))).1
      refine Eq.trans ?_ (map_zero ((alphaCounit H).app (op (pt y.1))).hom).symm
      have e := congrArg (fun f => f.hom t) (aroundι_alphaCounit H W (pt y.1) hyW)
      refine e.trans ?_
      have e2 := inside_proj_res H W K (pt y.1) hW (Set.singleton_subset_iff.2 y.2) t
      refine e2.symm.trans ?_
      rw [hx]
      exact h y.1 y.2
    obtain ⟨N, hN, i, hi⟩ := germ_eq_zero (alphaToOpen H) (pt y.1) W hyW t h0
    exact ⟨N, i, hN rfl, hi⟩
  choose N i hyN hN using nbhd
  have hMW : (⨆ y : K.1, N y) ≤ W := iSup_le i
  have ht0 : ((alphaToOpen H).res W (⨆ y : K.1, N y) hMW).hom t = 0 := by
    refine sheaf_zero _ (open_of_compact_sheaf H hH.1 hH.2.1) (fun y : K.1 => N y) _
      (fun y => le_iSup N y) le_rfl _ (fun y => ?_)
    rw [diagram_res_res]
    exact hN y
  have hKM : K.1 ⊆ (⨆ y : K.1, N y).1 := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN _⟩
  rw [← hx, ← inside_res_apply H hMW K hKM t]
  change (insideπ H _ K hKM).hom (((alphaToOpen H).res W (⨆ y : K.1, N y) hMW).hom t) = 0
  rw [ht0, map_zero]

section Glue

variable [T2Space X] [CompactSpace X] (F : KComplex R X) (G : OpenModule R X)
  (hG : OpenSheafCondition G)
  (θ : ∀ x : X, (F.obj (pt x)).homology 0 ≃ₗ[R] openStalk G x)
  (hθ : ∀ (K : KSet X) (s : (F.obj K).homology 0) (x0 : X), x0 ∈ K.1 →
    ∃ (V : Opens X) (_ : x0 ∈ V) (a : G.obj V), ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
      θ y ((resH F 0 K (pt y) (Set.singleton_subset_iff.2 hyK)).hom s) =
        (openGerm G V y hy).hom a)

include hG hθ in
theorem exists_section (U : Opens X) (s : insideSections (homologyModuleK F 0) U) :
    ∃ g : G.obj U, ∀ (y : X) (hy : y ∈ U), (openGerm G U y hy).hom g =
      θ y ((insideπ (homologyModuleK F 0) U (pt y) (Set.singleton_subset_iff.2 hy)).hom s) := by
  have loc : ∀ x : U, ∃ (W : Opens X) (i : W ≤ U), x.1 ∈ W ∧ ∃ g : G.obj W,
      ∀ (y : X) (hy : y ∈ W), (openGerm G W y hy).hom g =
        θ y ((insideπ (homologyModuleK F 0) U (pt y)
          (Set.singleton_subset_iff.2 (i hy))).hom s) := by
    intro x
    obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_between (isCompact_singleton (x := x.1)) U.2
      (Set.singleton_subset_iff.2 x.2)
    let L' : KSet X := ⟨L, hL⟩
    obtain ⟨V, hxV, a, ha⟩ := hθ L' ((insideπ (homologyModuleK F 0) U L' hLU).hom s) x.1
      (interior_subset (hxL rfl))
    let N : Opens X := ⟨interior L, isOpen_interior⟩
    have hWU : V ⊓ N ≤ U := fun y hy => hLU (interior_subset hy.2)
    refine ⟨V ⊓ N, hWU, ⟨hxV, hxL rfl⟩, (G.res V (V ⊓ N) inf_le_left).hom a, fun y hy => ?_⟩
    have hyL : y ∈ L'.1 := interior_subset hy.2
    refine (openGerm_res G inf_le_left y hy a).trans ?_
    refine (ha y hyL hy.1).symm.trans (congrArg (θ y) ?_)
    exact inside_proj_res (homologyModuleK F 0) U L' (pt y) hLU
      (Set.singleton_subset_iff.2 hyL) s
  choose W hWU hxW g hg using loc
  have cover : (⨆ x, W x) = U :=
    le_antisymm (iSup_le hWU) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩)
  obtain ⟨t, ht⟩ := sheaf_glue G hG W U cover hWU g (fun a b => by
    refine eq_of_germs G hG _ _ _ (fun y hy => ?_)
    refine (openGerm_res G inf_le_left y hy (g a)).trans ?_
    refine Eq.trans ?_ (openGerm_res G inf_le_right y hy (g b)).symm
    exact (hg a y hy.1).trans (hg b y hy.2).symm)
  refine ⟨t, fun y hy => ?_⟩
  have e := openGerm_res G (hWU ⟨y, hy⟩) y (hxW ⟨y, hy⟩) t
  refine e.symm.trans ?_
  have h2 : (G.res U (W ⟨y, hy⟩) (hWU ⟨y, hy⟩)) t = g ⟨y, hy⟩ := ht ⟨y, hy⟩
  rw [h2]
  exact hg ⟨y, hy⟩ y (hxW ⟨y, hy⟩)

/-- The section of `G` with the prescribed germs. -/
def sectionOf (U : Opens X) (s : insideSections (homologyModuleK F 0) U) : G.obj U :=
  Classical.choose (exists_section F G hG θ hθ U s)

theorem sectionOf_germ (U : Opens X) (s : insideSections (homologyModuleK F 0) U) (y : X)
    (hy : y ∈ U) : (openGerm G U y hy).hom (sectionOf F G hG θ hθ U s) =
      θ y ((insideπ (homologyModuleK F 0) U (pt y) (Set.singleton_subset_iff.2 hy)).hom s) :=
  Classical.choose_spec (exists_section F G hG θ hθ U s) y hy

def phi (U : Opens X) : insideSections (homologyModuleK F 0) U →ₗ[R] G.obj U where
  toFun := sectionOf F G hG θ hθ U
  map_add' a b := eq_of_germs G hG U _ _ fun y hy => by
    rw [map_add, sectionOf_germ, sectionOf_germ, sectionOf_germ, map_add, map_add]
  map_smul' r a := eq_of_germs G hG U _ _ fun y hy => by
    rw [RingHom.id_apply, map_smul, sectionOf_germ, sectionOf_germ, map_smul, map_smul]

theorem phi_germ (U : Opens X) (s : insideSections (homologyModuleK F 0) U) (y : X)
    (hy : y ∈ U) : (openGerm G U y hy).hom (phi F G hG θ hθ U s) =
      θ y ((insideπ (homologyModuleK F 0) U (pt y) (Set.singleton_subset_iff.2 hy)).hom s) :=
  sectionOf_germ F G hG θ hθ U s y hy

theorem phi_res {U V : Opens X} (h : V ≤ U) (s : insideSections (homologyModuleK F 0) U) :
    phi F G hG θ hθ V ((insideRes (homologyModuleK F 0) h).hom s) =
      (G.res U V h).hom (phi F G hG θ hθ U s) := by
  refine eq_of_germs G hG V _ _ fun y hy => ?_
  refine (phi_germ F G hG θ hθ V _ y hy).trans ?_
  refine Eq.trans ?_ (openGerm_res G h y hy _).symm
  refine Eq.trans ?_ (phi_germ F G hG θ hθ U s y (h hy)).symm
  exact congrArg (θ y) (inside_res_apply (homologyModuleK F 0) h (pt y)
    (Set.singleton_subset_iff.2 hy) s)

variable (hH : CompactSheafCondition (homologyModuleK F 0))

include hH in
theorem phi_injective (U : Opens X) : Function.Injective (phi F G hG θ hθ U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hpt : ∀ (y : X) (hy : y ∈ U),
      (insideπ (homologyModuleK F 0) U (pt y) (Set.singleton_subset_iff.2 hy)).hom s = 0 := by
    intro y hy
    apply (θ y).injective
    rw [map_zero, ← phi_germ F G hG θ hθ U s y hy, hs, map_zero]
  refine inside_elem_ext (homologyModuleK F 0) U s 0 (fun K hK => ?_)
  rw [map_zero]
  refine eq_zero_of_points (homologyModuleK F 0) hH K _ (fun y hy => ?_)
  refine (inside_proj_res (homologyModuleK F 0) U K (pt y) hK
    (Set.singleton_subset_iff.2 hy) s).trans ?_
  exact hpt y (hK hy)

include hH in
theorem phi_surjective (U : Opens X) : Function.Surjective (phi F G hG θ hθ U) := by
  intro g
  have loc : ∀ y : U, ∃ (W : Opens X) (i : W ≤ U), y.1 ∈ W ∧
      ∃ s : insideSections (homologyModuleK F 0) W,
        phi F G hG θ hθ W s = (G.res U W i).hom g := by
    intro y
    haveI := hH.2.2 (pt y.1)
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      ((alphaCounit (homologyModuleK F 0)).app (op (pt y.1)))).2
        ((θ y.1).symm ((openGerm G U y.1 y.2).hom g))
    obtain ⟨N, hN, τ, hτ⟩ := germ_rep (alphaToOpen (homologyModuleK F 0)) (pt y.1) z
    have hyN : y.1 ∈ N := hN rfl
    have hval : (insideπ (homologyModuleK F 0) N (pt y.1) hN).hom τ =
        (θ y.1).symm ((openGerm G U y.1 y.2).hom g) := by
      rw [← hz, ← hτ]
      exact (congrArg (fun f => f.hom τ)
        (aroundι_alphaCounit (homologyModuleK F 0) N (pt y.1) hN)).symm
    have hgerm : (openGerm G N y.1 hyN).hom (phi F G hG θ hθ N τ) =
        (openGerm G U y.1 y.2).hom g := by
      refine (phi_germ F G hG θ hθ N τ y.1 hyN).trans ?_
      refine (congrArg (θ y.1) hval).trans ?_
      exact LinearEquiv.apply_symm_apply _ _
    have hyM : y.1 ∈ N ⊓ U := ⟨hyN, y.2⟩
    have h0 : (aroundι G (N ⊓ U) (pt y.1) (Set.singleton_subset_iff.2 hyM)).hom
        ((G.res N (N ⊓ U) inf_le_left).hom (phi F G hG θ hθ N τ) -
          (G.res U (N ⊓ U) inf_le_right).hom g) = 0 := by
      rw [map_sub]
      refine sub_eq_zero.2 ?_
      exact ((openGerm_res G inf_le_left y.1 hyM _).trans hgerm).trans
        (openGerm_res G inf_le_right y.1 hyM g).symm
    obtain ⟨W, hW, i, hi⟩ := germ_eq_zero G (pt y.1) (N ⊓ U) _ _ h0
    refine ⟨W, i.trans inf_le_right, hW rfl,
      (insideRes (homologyModuleK F 0) (i.trans inf_le_left)).hom τ, ?_⟩
    rw [phi_res]
    rw [map_sub, diagram_res_res, diagram_res_res, sub_eq_zero] at hi
    exact hi
  choose W hWU hyW s hs using loc
  have cover : (⨆ y, W y) = U :=
    le_antisymm (iSup_le hWU) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyW _⟩)
  obtain ⟨t, ht⟩ := sheaf_glue (alphaToOpen (homologyModuleK F 0))
    (open_of_compact_sheaf _ hH.1 hH.2.1) W U cover hWU s (fun a b => by
    apply phi_injective F G hG θ hθ hH
    change phi F G hG θ hθ _ ((insideRes (homologyModuleK F 0) inf_le_left).hom (s a)) =
      phi F G hG θ hθ _ ((insideRes (homologyModuleK F 0) inf_le_right).hom (s b))
    rw [phi_res, phi_res, hs a, hs b, diagram_res_res, diagram_res_res])
  refine ⟨t, eq_of_germs G hG U _ _ fun y hy => ?_⟩
  have h1 : (G.res U (W ⟨y, hy⟩) (hWU ⟨y, hy⟩)).hom (phi F G hG θ hθ U t) =
      (G.res U (W ⟨y, hy⟩) (hWU ⟨y, hy⟩)).hom g := by
    rw [← phi_res]
    have h2 : (insideRes (homologyModuleK F 0) (hWU ⟨y, hy⟩)).hom t = s ⟨y, hy⟩ := ht ⟨y, hy⟩
    rw [h2]
    exact hs ⟨y, hy⟩
  have e1 := openGerm_res G (hWU ⟨y, hy⟩) y (hyW ⟨y, hy⟩) (phi F G hG θ hθ U t)
  have e2 := openGerm_res G (hWU ⟨y, hy⟩) y (hyW ⟨y, hy⟩) g
  exact e1.symm.trans ((congrArg (openGerm G (W ⟨y, hy⟩) y (hyW ⟨y, hy⟩)) h1).trans e2)

end Glue

theorem proved :
    ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.KComplex R X) (G : ImplicitAtlas.Full.HA.OpenModule R X),
      ImplicitAtlas.Full.HA.pureK F → ImplicitAtlas.Full.HA.OpenSheafCondition G →
      ∀ θ : ∀ x : X, (F.obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          ImplicitAtlas.Full.HA.openStalk G x,
      (∀ (K : ImplicitAtlas.KSet X) (s : (F.obj K).homology 0) (x0 : X), x0 ∈ K.1 →
        ∃ (V : TopologicalSpace.Opens X) (_ : x0 ∈ V) (a : G.obj V),
          ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
            θ y ((ImplicitAtlas.Full.HA.resH F 0 K ⟨{y}, isCompact_singleton⟩
                (Set.singleton_subset_iff.2 hyK)).hom s) =
              (ImplicitAtlas.Full.HA.openGerm G V y hy).hom a) →
      ∃ j : ImplicitAtlas.Full.HA.KArrow (ImplicitAtlas.Full.HA.degreeZero F)
          (ImplicitAtlas.Full.HA.CompactCech.moduleKComplex (ImplicitAtlas.Full.HA.alphaToCompact G)),
        ImplicitAtlas.Full.VA.ZerothIso j ∧
        (∀ (K : ImplicitAtlas.KSet X) (s : (F.obj K).homology 0) (x : X) (hx : x ∈ K.1),
          (show ImplicitAtlas.Full.HA.openStalk G x from
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom ((ImplicitAtlas.Full.VA.zerothMap j K).hom s)) =
            θ x ((ImplicitAtlas.Full.HA.resH F 0 K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom s)) ∧
        (∀ (K : ImplicitAtlas.KSet X) (a b : (ImplicitAtlas.Full.HA.alphaToCompact G).obj K),
          (∀ (x : X) (hx : x ∈ K.1),
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom a =
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom b) → a = b) := by
  intro R X _ _ _ _ F G hF hG θ hθ
  have hH : CompactSheafCondition (homologyModuleK F 0) :=
    ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB.compactSheaf_H0 R F hF
  haveI : ∀ Z, IsIso ((alphaCounit (homologyModuleK F 0)).app Z) := fun Z => hH.2.2 Z.unop
  haveI : IsIso (alphaCounit (homologyModuleK F 0)) := NatIso.isIso_of_isIso_app _
  let φ : (alphaToOpen (homologyModuleK F 0)).diagram ⟶ G.diagram :=
    { app := fun U => ModuleCat.ofHom (phi F G hG θ hθ U.unop)
      naturality := fun U V i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact phi_res F G hG θ hθ (leOfHom i.unop) s }
  haveI : ∀ Z, IsIso (φ.app Z) := fun Z =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨phi_injective F G hG θ hθ hH Z.unop, phi_surjective F G hG θ hθ hH Z.unop⟩
  haveI : IsIso φ := NatIso.isIso_of_isIso_app φ
  haveI : IsIso (alphaToCompactMap φ) :=
    ⟨alphaToCompactMap (inv φ),
      by rw [← alphaToCompactMap_comp, IsIso.hom_inv_id, alphaToCompactMap_id],
      by rw [← alphaToCompactMap_comp, IsIso.inv_hom_id, alphaToCompactMap_id]⟩
  let v : (homologyModuleK F 0).diagram ⟶ (alphaToCompact G).diagram :=
    inv (alphaCounit (homologyModuleK F 0)) ≫ alphaToCompactMap φ
  haveI : IsIso v := inferInstanceAs (IsIso (_ ≫ _))
  let j : KArrow (degreeZero F) (CompactCech.moduleKComplex (alphaToCompact G)) :=
    { app := fun K => (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (v.app (op K))
      naturality := fun K L h => by
        have n := v.naturality (homOfLE (show L ≤ K from h)).op
        change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
              ((homologyModuleK F 0).diagram.map (homOfLE (show L ≤ K from h)).op) ≫
            (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (v.app (op L)) =
          (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (v.app (op K)) ≫
            (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
              ((alphaToCompact G).diagram.map (homOfLE (show L ≤ K from h)).op)
        rw [← Functor.map_comp, ← Functor.map_comp, n] }
  have hz : ∀ K : KSet X, VA.zerothMap j K = v.app (op K) := by
    intro K
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (v.app (op K))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom = _
    rw [HomologicalComplex.single_map_f_self]
    simp
  refine ⟨j, fun K => ?_, fun K s x hx => ?_, fun K a b h => ?_⟩
  · rw [hz]
    exact ConcreteCategory.bijective_of_isIso (v.app (op K))
  · rw [hz]
    haveI := hH.2.2 K
    let z := ((inv (alphaCounit (homologyModuleK F 0))).app (op K)).hom s
    have hcz : ((alphaCounit (homologyModuleK F 0)).app (op K)).hom z = s := by
      have e := congrArg (fun f => (f.app (op K)).hom s)
        (IsIso.inv_hom_id (alphaCounit (homologyModuleK F 0)))
      exact e
    obtain ⟨W, hW, t, ht⟩ := germ_rep (alphaToOpen (homologyModuleK F 0)) K z
    have hs : (insideπ (homologyModuleK F 0) W K hW).hom t = s := by
      rw [← hcz, ← ht]
      exact (congrArg (fun f => f.hom t)
        (aroundι_alphaCounit (homologyModuleK F 0) W K hW)).symm
    have hv : (v.app (op K)).hom s =
        (aroundι G W K hW).hom (phi F G hG θ hθ W t) := by
      change (aroundStalkMap φ K.1).hom z = _
      rw [← ht]
      exact congrArg (fun f => f.hom t) (aroundStalkMap_ι φ K.1 (op ⟨W, hW⟩))
    have hxW : x ∈ W := hW hx
    change ((alphaToCompact G).res K (pt x) (Set.singleton_subset_iff.2 hx)).hom
      ((v.app (op K)).hom s) = _
    refine (congrArg ((alphaToCompact G).res K (pt x) (Set.singleton_subset_iff.2 hx)).hom
      hv).trans ?_
    refine (germ_compact_res G W K (pt x) hW (Set.singleton_subset_iff.2 hx) _).trans ?_
    refine (phi_germ F G hG θ hθ W t x hxW).trans (congrArg (θ x) ?_)
    refine (inside_proj_res (homologyModuleK F 0) W K (pt x) hW
      (Set.singleton_subset_iff.2 hx) t).symm.trans ?_
    rw [hs]
    rfl
  · obtain ⟨U, hU, g, rfl⟩ := germ_rep G K a
    obtain ⟨U', hU', g', rfl⟩ := germ_rep G K b
    have hKW : K.1 ⊆ (U ⊓ U').1 := fun y hy => ⟨hU hy, hU' hy⟩
    have nbhd : ∀ y : K.1, ∃ (N : Opens X) (i : N ≤ U ⊓ U'), y.1 ∈ N ∧
        (G.res (U ⊓ U') N i).hom ((G.res U (U ⊓ U') inf_le_left).hom g -
          (G.res U' (U ⊓ U') inf_le_right).hom g') = 0 := by
      intro y
      have hyW : y.1 ∈ U ⊓ U' := hKW y.2
      have e := h y.1 y.2
      have e1 := germ_compact_res G U K (pt y.1) hU (Set.singleton_subset_iff.2 y.2) g
      have e2 := germ_compact_res G U' K (pt y.1) hU' (Set.singleton_subset_iff.2 y.2) g'
      have e3 := (e1.symm.trans e).trans e2
      have h0 : (aroundι G (U ⊓ U') (pt y.1) (Set.singleton_subset_iff.2 hyW)).hom
          ((G.res U (U ⊓ U') inf_le_left).hom g -
            (G.res U' (U ⊓ U') inf_le_right).hom g') = 0 := by
        rw [map_sub]
        refine sub_eq_zero.2 ?_
        exact ((openGerm_res G inf_le_left y.1 hyW g).trans e3).trans
          (openGerm_res G inf_le_right y.1 hyW g').symm
      obtain ⟨N, hN, i, hi⟩ := germ_eq_zero G (pt y.1) (U ⊓ U') _ _ h0
      exact ⟨N, i, hN rfl, hi⟩
    choose N i hyN hN using nbhd
    have hMW : (⨆ y : K.1, N y) ≤ U ⊓ U' := iSup_le i
    have h0 : (G.res (U ⊓ U') (⨆ y : K.1, N y) hMW).hom
        ((G.res U (U ⊓ U') inf_le_left).hom g -
          (G.res U' (U ⊓ U') inf_le_right).hom g') = 0 := by
      refine sheaf_zero G hG (fun y : K.1 => N y) _ (fun y => le_iSup N y) le_rfl _ (fun y => ?_)
      rw [diagram_res_res]
      exact hN y
    have hKM : K.1 ⊆ (⨆ y : K.1, N y).1 := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyN _⟩
    rw [map_sub, diagram_res_res, diagram_res_res, sub_eq_zero] at h0
    have k1 := germ_res G U (⨆ y : K.1, N y) (hMW.trans inf_le_left) K hKM g
    have k2 := germ_res G U' (⨆ y : K.1, N y) (hMW.trans inf_le_right) K hKM g'
    exact k1.symm.trans ((congrArg (aroundι G (⨆ y : K.1, N y) K hKM).hom h0).trans k2)

end ImplicitAtlas.Impl.Full.HA.PureStalkGluing
