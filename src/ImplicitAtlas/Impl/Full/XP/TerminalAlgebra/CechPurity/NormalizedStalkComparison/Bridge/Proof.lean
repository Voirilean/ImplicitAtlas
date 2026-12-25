import ImplicitAtlas.Specs.Full.HA.SheafComparison
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main
import ImplicitAtlas.Impl.Full.HA.HomotopyDescent.Basic

/-!
# Pardon A.1.4 / A.2.5: the bridge between (ShK3) and compact continuity

For a commutative ring `R`, a compact Hausdorff space `X` and a presheaf of modules `G`
on the compact subsets of `X`, the componentwise condition (ShK3) of Pardon A.1.4
(`shKThree G := ∀ K, IsIso (alphaCounitAt G K)`) is equivalent to the compact-continuity
condition (hShK3) of Pardon A.2.5 for the complex `moduleKComplex G` concentrated in degree
zero (`compactContinuity (moduleKComplex G)`).

In degree zero the cohomology of `moduleKComplex G` on a compactum is `G` itself, and the
colimit of compatible families of sections near `K` is compared with `G(K)`.  Local
compactness of `X` is derived from compactness and Hausdorffness so that compact
neighbourhoods inside open sets can be chosen.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP

namespace CechNormBridge

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-! ## Compact Hausdorff spaces are locally compact -/

theorem exists_open_closure_subset [T2Space X] [CompactSpace X]
    {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ V := by
  haveI : NormalSpace X := inferInstance
  obtain ⟨u, v, hu, hv, hxu, hVsub, hdisj⟩ :=
    NormalSpace.normal {x} Vᶜ isClosed_singleton hV.isClosed_compl (by simpa using hx)
  refine ⟨u, hu, by simpa using hxu, ?_⟩
  have hu_sub : u ⊆ vᶜ := by
    intro y hy
    exact fun hyv => Set.disjoint_left.mp hdisj hy hyv
  refine (closure_minimal hu_sub hv.isClosed_compl).trans ?_
  intro y hy
  by_contra h
  exact hy (hVsub h)

theorem locallyCompactSpace_of_compact_t2 (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : LocallyCompactSpace X :=
  { local_compact_nhds := by
      intro x n hn
      obtain ⟨V, hVn, hV, hxV⟩ := mem_nhds_iff.mp hn
      obtain ⟨W, hW, hxW, hWV⟩ := exists_open_closure_subset hV hxV
      exact ⟨closure W, mem_nhds_iff.mpr ⟨W, subset_closure, hW, hxW⟩, hWV.trans hVn,
        isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)⟩ }

/-! ## Degree-zero cohomology of the complex concentrated in degree zero -/

section DegreeZero

/-- The cochain complex concentrated in degree zero. -/
abbrev singleZero (A : ModuleCat.{0} R) : CochainComplex (ModuleCat.{0} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A

theorem singleZero_d (A : ModuleCat.{0} R) (i j : ℤ) : (singleZero A).d i j = 0 :=
  HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) (j := (0 : ℤ)) A i j

/-- The homology of a complex concentrated in degree zero vanishes in nonzero degrees. -/
theorem subsingleton_homology_of_ne_zero (A : ModuleCat.{0} R) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((singleZero A).homology i) := by
  have hX : ∀ z : (singleZero A).X i, z = 0 := fun z =>
    congrArg (fun f : (singleZero A).X i ⟶ (singleZero A).X i => f.hom z)
      ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i hi).eq_of_src (𝟙 _) 0)
  have hZ : ∀ z : (singleZero A).cycles i, z = 0 := by
    intro z
    have hinj : Function.Injective ((singleZero A).iCycles i).hom :=
      (ModuleCat.mono_iff_injective ((singleZero A).iCycles i)).mp inferInstance
    apply hinj
    have h1 : ((singleZero A).iCycles i).hom z = 0 := hX _
    have h2 : ((singleZero A).iCycles i).hom 0 = 0 := map_zero _
    rw [h1, h2]
  constructor
  intro a b
  obtain ⟨xa, hxa⟩ :=
    (ModuleCat.epi_iff_surjective ((singleZero A).homologyπ i)).mp inferInstance a
  obtain ⟨xb, hxb⟩ :=
    (ModuleCat.epi_iff_surjective ((singleZero A).homologyπ i)).mp inferInstance b
  rw [← hxa, ← hxb, hZ xa, hZ xb, map_zero]

/-- `H⁰` of the complex concentrated in degree zero is the module itself. -/
def singleZeroH0 (A : ModuleCat.{0} R) : (singleZero A).homology 0 ≅ A :=
  (HomologicalComplex.isoHomologyπ (singleZero A) (-1) 0
      ((ComplexShape.up ℤ).prev_eq' (by norm_num : (-1 : ℤ) + 1 = 0))
      (singleZero_d A (-1) 0)).symm ≪≫
    HomologicalComplex.iCyclesIso (singleZero A) 0 1
      ((ComplexShape.up ℤ).next_eq' (by norm_num : (0 : ℤ) + 1 = 1))
      (singleZero_d A 0 1) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A

theorem singleZero_homologyπ_comp_h0 (A : ModuleCat.{0} R) :
    (singleZero A).homologyπ 0 ≫ (singleZeroH0 A).hom =
      (singleZero A).iCycles 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom := by
  simp [singleZeroH0, Iso.trans_hom, HomologicalComplex.isoHomologyπ,
    HomologicalComplex.iCyclesIso]

/-- `H⁰` of the degree-zero complex is natural. -/
theorem singleZeroH0_natural {A B : ModuleCat.{0} R} (φ : A ⟶ B) :
    HomologicalComplex.homologyMap
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ) 0 ≫ (singleZeroH0 B).hom =
      (singleZeroH0 A).hom ≫ φ := by
  set Fφ := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ with hFφ
  have hmap : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ φ =
      Fφ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom := by
    have h := HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) (j := (0 : ℤ))
      (V := ModuleCat.{0} R) φ
    have h' : Fφ.f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ φ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := h
    rw [h']
    simp
  refine (cancel_epi ((singleZero A).homologyπ 0)).mp ?_
  calc (singleZero A).homologyπ 0 ≫
        (HomologicalComplex.homologyMap Fφ 0 ≫ (singleZeroH0 B).hom)
      = ((singleZero A).homologyπ 0 ≫ HomologicalComplex.homologyMap Fφ 0) ≫
          (singleZeroH0 B).hom := (Category.assoc _ _ _).symm
    _ = (HomologicalComplex.cyclesMap Fφ 0 ≫ (singleZero B).homologyπ 0) ≫
          (singleZeroH0 B).hom := by rw [HomologicalComplex.homologyπ_naturality]
    _ = HomologicalComplex.cyclesMap Fφ 0 ≫
          ((singleZero B).homologyπ 0 ≫ (singleZeroH0 B).hom) := Category.assoc _ _ _
    _ = HomologicalComplex.cyclesMap Fφ 0 ≫
          ((singleZero B).iCycles 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom) := by
          rw [singleZero_homologyπ_comp_h0 B]
    _ = (HomologicalComplex.cyclesMap Fφ 0 ≫ (singleZero B).iCycles 0) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom :=
          (Category.assoc _ _ _).symm
    _ = ((singleZero A).iCycles 0 ≫ Fφ.f 0) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom := by
          rw [HomologicalComplex.cyclesMap_i]
    _ = (singleZero A).iCycles 0 ≫
          (Fφ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom) :=
          Category.assoc _ _ _
    _ = (singleZero A).iCycles 0 ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ φ) := by
          rw [hmap]
    _ = ((singleZero A).iCycles 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom) ≫ φ :=
          (Category.assoc _ _ _).symm
    _ = ((singleZero A).homologyπ 0 ≫ (singleZeroH0 A).hom) ≫ φ := by
          rw [singleZero_homologyπ_comp_h0 A]
    _ = (singleZero A).homologyπ 0 ≫ ((singleZeroH0 A).hom ≫ φ) :=
          Category.assoc _ _ _

end DegreeZero

/-! ## The bridge -/

section Bridge

variable [CompactSpace X] [T2Space X]

/-- The degree-zero identification `H⁰((moduleKComplex G)(K)) ≅ G(K)`. -/
abbrev modH0 (G : CompactModule R X) (K : KSet X) :
    ((CompactCech.moduleKComplex G).obj K).homology 0 ≅ G.obj K :=
  singleZeroH0 (G.obj K)

theorem modH0_natural (G : CompactModule R X) (K L : KSet X) (h : L.1 ⊆ K.1) :
    resH (CompactCech.moduleKComplex G) 0 K L h ≫ (modH0 G L).hom =
      (modH0 G K).hom ≫ G.res K L h :=
  singleZeroH0_natural (G.res K L h)

/-- The cone over the compact subsets of `U` induced by a section over a compact `L ⊇ U`. -/
def insideCone (G : CompactModule R X) (U : Opens X) (L : KSet X) (hLU : U.1 ⊆ L.1) :
    Cone (compactInsideDiagram G U) where
  pt := G.obj L
  π :=
    { app := fun K' =>
        G.res L K'.unop.1 (show K'.unop.1.1 ⊆ L.1 from fun x hx => hLU (K'.unop.2 hx))
      naturality := by
        intro K' K'' i
        exact (Category.id_comp _).trans
          (G.res_comp L K'.unop.1 K''.unop.1 _ (leOfHom i.unop)).symm }

/-- The linear map `G(L) ⟶ insideSections G U` induced by `G.res` when `U ⊆ L`. -/
def insideOfAbove (G : CompactModule R X) (U : Opens X) (L : KSet X) (hLU : U.1 ⊆ L.1) :
    G.obj L ⟶ insideSections G U :=
  limit.lift _ (insideCone G U L hLU)

theorem insideOfAbove_π (G : CompactModule R X) (U : Opens X) (L : KSet X)
    (hLU : U.1 ⊆ L.1) (K' : KSet X) (hK' : K'.1 ⊆ U.1) :
    insideOfAbove G U L hLU ≫ insideπ G U K' hK' =
      G.res L K' (fun x hx => hLU (hK' hx)) :=
  limit.lift_π (insideCone G U L hLU) (op ⟨K', hK'⟩)

/-- An element of `insideSections G U` vanishing at all compact subsets of `U` is zero. -/
theorem inside_eq_zero_of_π (G : CompactModule R X) (U : Opens X) (x : insideSections G U)
    (hx : ∀ (K' : KSet X) (hK' : K'.1 ⊆ U.1), insideπ G U K' hK' x = 0) : x = 0 := by
  let f : ModuleCat.of R R ⟶ insideSections G U :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(insideSections G U) x)
  have hfr : ∀ r : R, f.hom r = r • x := by
    intro r
    change (LinearMap.toSpanSingleton R ↥(insideSections G U) x) r = r • x
    simp
  have hf : f = 0 := by
    apply limit.hom_ext
    intro j
    rw [zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (limit.π (compactInsideDiagram G U) j).hom (f.hom r) = 0
    rw [hfr r]
    change insideπ G U j.unop.1 j.unop.2 (r • x) = 0
    rw [map_smul, hx j.unop.1 j.unop.2, smul_zero]
  have h1 : f.hom (1 : R) = (0 : ModuleCat.of R R ⟶ insideSections G U).hom (1 : R) :=
    congrArg (fun g : ModuleCat.of R R ⟶ insideSections G U => g.hom (1 : R)) hf
  rw [hfr 1, one_smul] at h1
  have h3 : (0 : ModuleCat.of R R ⟶ insideSections G U).hom (1 : R) = 0 := by simp
  rw [h3] at h1
  exact h1

/-- Degree-zero class comparison for `moduleKComplex G`, expressed directly in terms of `G`. -/
theorem classComparison_zero_iff (G : CompactModule R X) (K : KSet X) :
    classComparison (CompactCech.moduleKComplex G) K {L | K.1 ⊆ interior L.1} 0 ↔
      (∀ a : G.obj K, ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
          (b : G.obj L), G.res L K h b = a) ∧
      (∀ (L : KSet X), K.1 ⊆ interior L.1 → ∀ (h : K.1 ⊆ L.1) (b : G.obj L),
        G.res L K h b = 0 →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1), G.res L M g b = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨L, hL, hKL, bH, hbH⟩ := h.1 ((modH0 G K).inv a)
      refine ⟨L, hL, hKL, (modH0 G L).hom bH, ?_⟩
      have hn := congrArg (fun f => f bH) (modH0_natural G L K hKL)
      simp only [ModuleCat.comp_apply] at hn
      rw [← hn, hbH]
      exact (modH0 G K).inv_hom_id_apply a
    · intro L hL hKL b hb
      let bH : ((CompactCech.moduleKComplex G).obj L).homology 0 := (modH0 G L).inv b
      have hbHval : (modH0 G L).hom bH = b := (modH0 G L).inv_hom_id_apply b
      have hbH : resH (CompactCech.moduleKComplex G) 0 L K hKL bH = 0 := by
        have hn := congrArg (fun f => f bH) (modH0_natural G L K hKL)
        simp only [ModuleCat.comp_apply] at hn
        rw [hbHval, hb] at hn
        have h2 := congrArg (modH0 G K).inv hn
        simpa using h2
      obtain ⟨M, hM, g, hMg⟩ := h.2 L hL hKL bH hbH
      refine ⟨M, hM, g, ?_⟩
      have hn := congrArg (fun f => f bH) (modH0_natural G L M g)
      simp only [ModuleCat.comp_apply] at hn
      rw [hbHval, hMg] at hn
      simp only [map_zero] at hn
      exact hn.symm
  · rintro ⟨hsurj, hker⟩
    constructor
    · intro a
      obtain ⟨L, hL, hKL, b, hb⟩ := hsurj ((modH0 G K).hom a)
      refine ⟨L, hL, hKL, (modH0 G L).inv b, ?_⟩
      have hinv : (modH0 G L).hom ((modH0 G L).inv b) = b :=
        (modH0 G L).inv_hom_id_apply b
      have hn := congrArg (fun f => f ((modH0 G L).inv b)) (modH0_natural G L K hKL)
      simp only [ModuleCat.comp_apply] at hn
      rw [hinv, hb] at hn
      have h2 := congrArg (modH0 G K).inv hn
      simpa using h2
    · intro L hL hKL bH hbH
      have hb : G.res L K hKL ((modH0 G L).hom bH) = 0 := by
        have hn := congrArg (fun f => f bH) (modH0_natural G L K hKL)
        simp only [ModuleCat.comp_apply] at hn
        rw [← hn, hbH, map_zero]
      obtain ⟨M, hM, g, hMg⟩ := hker L hL hKL ((modH0 G L).hom bH) hb
      refine ⟨M, hM, g, ?_⟩
      have hn := congrArg (fun f => f bH) (modH0_natural G L M g)
      simp only [ModuleCat.comp_apply] at hn
      rw [hMg] at hn
      have h2 := congrArg (modH0 G M).inv hn
      simpa using h2

/-- (ShK3) implies the two degree-zero compact-continuity conditions for `G`. -/
theorem zero_conditions_of_shKThree (G : CompactModule R X) (h : shKThree G) (K : KSet X) :
    (∀ a : G.obj K, ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
        (b : G.obj L), G.res L K h b = a) ∧
      (∀ (L : KSet X), K.1 ⊆ interior L.1 → ∀ (h : K.1 ⊆ L.1) (b : G.obj L),
        G.res L K h b = 0 →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1), G.res L M g b = 0) := by
  haveI : LocallyCompactSpace X := locallyCompactSpace_of_compact_t2 X
  constructor
  · intro a
    haveI hiso : IsIso (alphaCounitAt G K) := h K
    obtain ⟨t, ht⟩ :=
      (ModuleCat.epi_iff_surjective (alphaCounitAt G K)).mp inferInstance a
    obtain ⟨V, hKV, s, hs⟩ :=
      ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep (alphaToOpen G) K.1 t
    have hs' : aroundι (alphaToOpen G) V K hKV s = t := by
      simpa only [aroundι] using hs
    obtain ⟨L0, hL0c, hKL0, hL0V⟩ := exists_compact_between K.2 V.2 hKV
    let L : KSet X := ⟨L0, hL0c⟩
    have hKL : K.1 ⊆ L.1 := fun x hx => interior_subset (hKL0 hx)
    refine ⟨L, hKL0, hKL, insideπ G V L hL0V s, ?_⟩
    have hα : insideπ G V K hKV s = a := by
      have h1 : alphaCounitAt G K (aroundι (alphaToOpen G) V K hKV s) = a := by
        rw [hs']
        exact ht
      have h2 := congrArg (fun f : (alphaToOpen G).obj V ⟶ G.obj K => f s)
        (aroundι_alphaCounitAt G V K hKV)
      simp only [ModuleCat.comp_apply] at h2
      exact h2.symm.trans h1
    have hres : G.res L K hKL (insideπ G V L hL0V s) = insideπ G V K hKV s := by
      have h3 := congrArg (fun f : insideSections G V ⟶ G.obj K => f s)
        (insideπ_res G V L K hL0V hKL)
      simp only [ModuleCat.comp_apply] at h3
      exact h3
    rw [hres, hα]
  · intro L hL hKL b hb
    haveI hiso : IsIso (alphaCounitAt G K) := h K
    let U : Opens X := ⟨interior L.1, isOpen_interior⟩
    have hKU : K.1 ⊆ U.1 := hL
    have hUL : U.1 ⊆ L.1 := interior_subset
    let s : insideSections G U := insideOfAbove G U L hUL b
    have hα : alphaCounitAt G K (aroundι (alphaToOpen G) U K hKU s) = 0 := by
      have h1 : alphaCounitAt G K (aroundι (alphaToOpen G) U K hKU s) =
          insideπ G U K hKU s := by
        rw [← ModuleCat.comp_apply, aroundι_alphaCounitAt]
        rfl
      have h2 : insideπ G U K hKU s = G.res L K hKL b := by
        have h3 := congrArg (fun f : G.obj L ⟶ G.obj K => f b)
          (insideOfAbove_π G U L hUL K hKU)
        simp only [ModuleCat.comp_apply] at h3
        exact h3
      rw [h1, h2, hb]
    have ht0 : (colimit.ι (openAroundDiagram (alphaToOpen G) K.1) (op ⟨U, hKU⟩)) s = 0 := by
      have hinj : Function.Injective (alphaCounitAt G K).hom :=
        (ModuleCat.mono_iff_injective (alphaCounitAt G K)).mp inferInstance
      have h := hinj (a₁ := aroundι (alphaToOpen G) U K hKU s) (a₂ := 0)
        (by rw [hα, map_zero])
      exact h
    obtain ⟨W, hKW, hWU, hWzero⟩ :=
      (ImplicitAtlas.Full.HA.Impl.AroundKernel.around_eq_zero_iff
        (alphaToOpen G) K.1 U hKU s).mp ht0
    have hWzero' : insideRes G hWU s = 0 := hWzero
    obtain ⟨M0, hM0c, hKM0, hM0W⟩ := exists_compact_between K.2 W.2 hKW
    let M : KSet X := ⟨M0, hM0c⟩
    have hMU : M.1 ⊆ U.1 := fun x hx => hWU (hM0W hx)
    have h7 : insideπ G U M hMU s = G.res L M (hMU.trans hUL) b := by
      have h3 := congrArg (fun f : G.obj L ⟶ G.obj M => f b)
        (insideOfAbove_π G U L hUL M hMU)
      simp only [ModuleCat.comp_apply] at h3
      exact h3
    have h3 : insideπ G U M hMU s = 0 := by
      have h4 : insideπ G W M hM0W (insideRes G hWU s) = 0 := by
        rw [hWzero']
        exact map_zero _
      have h5 := congrArg (fun f : insideSections G U ⟶ G.obj M => f s)
        (insideRes_π G hWU M hM0W)
      simp only [ModuleCat.comp_apply] at h5
      rw [← h5]
      exact h4
    refine ⟨M, hKM0, ⟨fun x hx => interior_subset (hWU (hM0W hx)), ?_⟩⟩
    rw [← h7, h3]

/-- Compact continuity of `moduleKComplex G` implies (ShK3). -/
theorem shKThree_of_compactContinuity (G : CompactModule R X)
    (hc : compactContinuity (CompactCech.moduleKComplex G)) : shKThree G := by
  haveI : LocallyCompactSpace X := locallyCompactSpace_of_compact_t2 X
  intro K
  change IsIso (alphaCounitAt G K)
  refine (ConcreteCategory.isIso_iff_bijective (alphaCounitAt G K)).mpr ⟨?_, ?_⟩
  · have hker : ∀ t : aroundSections (alphaToOpen G) K.1,
        alphaCounitAt G K t = 0 → t = 0 := by
      intro t ht
      obtain ⟨V, hKV, s, hs⟩ :=
        ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep (alphaToOpen G) K.1 t
      have hs' : aroundι (alphaToOpen G) V K hKV s = t := by
        simpa only [aroundι] using hs
      have hα : insideπ G V K hKV s = 0 := by
        have h1 := congrArg (fun f : (alphaToOpen G).obj V ⟶ G.obj K => f s)
          (aroundι_alphaCounitAt G V K hKV)
        simp only [ModuleCat.comp_apply] at h1
        have h2 : alphaCounitAt G K (aroundι (alphaToOpen G) V K hKV s) = 0 := by
          rw [hs']
          exact ht
        exact h1.symm.trans h2
      obtain ⟨L0, hL0c, hKL0, hL0V⟩ := exists_compact_between K.2 V.2 hKV
      let L : KSet X := ⟨L0, hL0c⟩
      have hKL : K.1 ⊆ L.1 := fun x hx => interior_subset (hKL0 hx)
      let sL : G.obj L := insideπ G V L hL0V s
      have hsL : G.res L K hKL sL = 0 := by
        have h1 := congrArg (fun f : insideSections G V ⟶ G.obj K => f s)
          (insideπ_res G V L K hL0V hKL)
        simp only [ModuleCat.comp_apply] at h1
        rw [h1]
        exact hα
      have hcc := (classComparison_zero_iff G K).mp (hc K 0)
      obtain ⟨M, hKM, g, hMg⟩ := hcc.2 L hKL0 hKL sL hsL
      let W : Opens X := ⟨interior M.1, isOpen_interior⟩
      have hKW : K.1 ⊆ W.1 := hKM
      have hWV : W.1 ⊆ V.1 := fun x hx => hL0V (g (interior_subset hx))
      have hres_zero : insideRes G hWV s = 0 := by
        apply inside_eq_zero_of_π G W (insideRes G hWV s)
        intro K' hK'W
        have hK'M : K'.1 ⊆ M.1 := fun x hx => interior_subset (hK'W hx)
        have hK'L : K'.1 ⊆ L.1 := fun x hx => g (hK'M hx)
        have h1 : G.res L K' hK'L sL = 0 := by
          have h2 := congrArg (fun f : G.obj L ⟶ G.obj K' => f sL)
            (G.res_comp L M K' g hK'M)
          simp only [ModuleCat.comp_apply] at h2
          rw [hMg, map_zero] at h2
          exact h2.symm
        have h2 := congrArg (fun f : insideSections G V ⟶ G.obj K' => f s)
          (insideπ_res G V L K' hL0V hK'L)
        simp only [ModuleCat.comp_apply] at h2
        have h4 := congrArg (fun f : insideSections G V ⟶ G.obj K' => f s)
          (insideRes_π G hWV K' hK'W)
        simp only [ModuleCat.comp_apply] at h4
        rw [h4, ← h2]
        exact h1
      have hzero : aroundι (alphaToOpen G) V K hKV s = 0 := by
        have h2 := res_aroundι (alphaToOpen G) V W hWV K hKW
        have h3 := congrArg
          (fun f : insideSections G V ⟶ aroundSections (alphaToOpen G) K.1 => f s) h2
        simp only [ModuleCat.comp_apply] at h3
        change aroundι (alphaToOpen G) W K hKW (insideRes G hWV s) =
          aroundι (alphaToOpen G) V K (hKW.trans hWV) s at h3
        rw [hres_zero, map_zero] at h3
        exact h3.symm
      rw [← hs']
      exact hzero
    intro t₁ t₂ h12
    have h12' : (alphaCounitAt G K).hom t₁ = (alphaCounitAt G K).hom t₂ := h12
    have h : t₁ - t₂ = 0 := hker (t₁ - t₂) (by
      have hsub : (alphaCounitAt G K).hom (t₁ - t₂) =
          (alphaCounitAt G K).hom t₁ - (alphaCounitAt G K).hom t₂ := map_sub _ _ _
      rw [hsub, h12', sub_self])
    exact sub_eq_zero.mp h
  · intro a
    have hcc := (classComparison_zero_iff G K).mp (hc K 0)
    obtain ⟨L, hL, hKL, b, hb⟩ := hcc.1 a
    let U : Opens X := ⟨interior L.1, isOpen_interior⟩
    have hUL : U.1 ⊆ L.1 := interior_subset
    let s : insideSections G U := insideOfAbove G U L hUL b
    refine ⟨aroundι (alphaToOpen G) U K hL s, ?_⟩
    change alphaCounitAt G K (aroundι (alphaToOpen G) U K hL s) = a
    have h1 : alphaCounitAt G K (aroundι (alphaToOpen G) U K hL s) = insideπ G U K hL s := by
      rw [← ModuleCat.comp_apply, aroundι_alphaCounitAt]
      rfl
    have h2 : insideπ G U K hL s = G.res L K hKL b := by
      have h3 := congrArg (fun f : G.obj L ⟶ G.obj K => f b) (insideOfAbove_π G U L hUL K hL)
      simp only [ModuleCat.comp_apply] at h3
      exact h3
    rw [h1, h2, hb]

end Bridge

end CechNormBridge

/-- Pardon A.1.4 (ShK3) ↔ A.2.5 (hShK3) for the complex concentrated in degree zero. -/
theorem cech_norm_bridge (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (G : CompactModule R X) :
    shKThree G ↔ compactContinuity (CompactCech.moduleKComplex G) := by
  constructor
  · intro h K i
    by_cases hi : i = 0
    · subst hi
      exact (CechNormBridge.classComparison_zero_iff G K).mpr
        (CechNormBridge.zero_conditions_of_shKThree G h K)
    · constructor
      · intro a
        have hsub : Subsingleton
            (((CompactCech.moduleKComplex G).obj K).homology i) :=
          CechNormBridge.subsingleton_homology_of_ne_zero (G.obj K) hi
        refine ⟨⟨Set.univ, isCompact_univ⟩, by simp, Set.subset_univ _, 0, ?_⟩
        rw [map_zero]
        exact (Subsingleton.elim a 0).symm
      · intro L hL hKL b hb
        haveI : LocallyCompactSpace X := CechNormBridge.locallyCompactSpace_of_compact_t2 X
        obtain ⟨M0, hM0c, hKM0, hM0L⟩ := exists_compact_between K.2 isOpen_interior hL
        let M : KSet X := ⟨M0, hM0c⟩
        refine ⟨M, hKM0, ⟨fun x hx => interior_subset (hM0L hx), ?_⟩⟩
        have hsub : Subsingleton
            (((CompactCech.moduleKComplex G).obj M).homology i) :=
          CechNormBridge.subsingleton_homology_of_ne_zero (G.obj M) hi
        exact Subsingleton.elim _ _
  · intro h
    exact CechNormBridge.shKThree_of_compactContinuity G h

end ImplicitAtlas.Full.XP
