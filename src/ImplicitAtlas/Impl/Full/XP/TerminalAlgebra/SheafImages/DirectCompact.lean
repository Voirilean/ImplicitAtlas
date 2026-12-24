import ImplicitAtlas.Specs.Full.HA.SheafOperations
import ImplicitAtlas.Impl.Full.HA.SheafOperations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods

/-!
# Pardon A.3.3–4 · Proper direct images of compact sheaves

For `f : X → Y` with compact inverse images of compact sets (arXiv:1309.2370v6, Lemmas A.3.3 and
A.3.4):

* `proper_sheaf_comparison` : the comparison `alphaToCompact (f_* F) ⟶ f_* (alphaToCompact F)`
  is an isomorphism, because inverse images of neighbourhoods of `K` are cofinal among
  neighbourhoods of `f ⁻¹' K` (Lemma A.3.2).
* `direct_compact_sections` : each of the three compact sheaf conditions passes to `f_* G`.
* `direct_hom_compact` : each of the three homotopy K-sheaf conditions passes to `f_* G`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Lemma A.3.4: germs along the inverse image of a compact set -/

section Germ

variable (f : C(X, Y)) (F : OpenModule R X) (K : KSet Y)

/-- Restrict to the inverse image of a neighbourhood `V` of `K` and take the germ on `Y`. -/
def directGermVia (U : Opens X) (V : Opens Y) (hV : K.1 ⊆ V.1) (hVU : Opens.comap f V ≤ U) :
    F.obj U ⟶ aroundSections (directOpen f F) K.1 :=
  F.res U (Opens.comap f V) hVU ≫ aroundι (directOpen f F) V K hV

theorem directGermVia_shrink (U : Opens X) (V W : Opens Y) (hV : K.1 ⊆ V.1)
    (hVU : Opens.comap f V ≤ U) (hWV : W ≤ V) (hW : K.1 ⊆ W.1) :
    directGermVia f F K U V hV hVU =
      directGermVia f F K U W hW (le_trans (OrderHomClass.mono (Opens.comap f) hWV) hVU) := by
  have h : F.res (Opens.comap f V) (Opens.comap f W) (OrderHomClass.mono (Opens.comap f) hWV) ≫
      aroundι (directOpen f F) W K hW = aroundι (directOpen f F) V K hV :=
    res_aroundι (directOpen f F) V W hWV K hW
  unfold directGermVia
  rw [← h, ← Category.assoc, F.res_comp]

theorem directGermVia_eq (U : Opens X) (V W : Opens Y) (hV : K.1 ⊆ V.1)
    (hVU : Opens.comap f V ≤ U) (hW : K.1 ⊆ W.1) (hWU : Opens.comap f W ≤ U) :
    directGermVia f F K U V hV hVU = directGermVia f F K U W hW hWU := by
  have hVW : K.1 ⊆ (V ⊓ W).1 := Set.subset_inter hV hW
  rw [directGermVia_shrink f F K U V (V ⊓ W) hV hVU inf_le_left hVW,
    directGermVia_shrink f F K U W (V ⊓ W) hW hWU inf_le_right hVW]

theorem res_directGermVia (U U' : Opens X) (i : U' ≤ U) (V : Opens Y) (hV : K.1 ⊆ V.1)
    (hVU : Opens.comap f V ≤ U') :
    F.res U U' i ≫ directGermVia f F K U' V hV hVU =
      directGermVia f F K U V hV (le_trans hVU i) := by
  unfold directGermVia
  rw [← Category.assoc, F.res_comp]

variable [T2Space Y] [LocallyCompactSpace Y] (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))

/-- A neighbourhood of `K` chosen by A.3.2 for a neighbourhood `U` of `f ⁻¹' K`. -/
def directGermNbhd (U : OpenAround (preK f hf K).1) : Opens Y :=
  (proper_neighborhoods f hf K U.1 U.2).choose

theorem directGermNbhd_mem (U : OpenAround (preK f hf K).1) :
    K.1 ⊆ (directGermNbhd f K hf U).1 :=
  (proper_neighborhoods f hf K U.1 U.2).choose_spec.1

theorem directGermNbhd_le (U : OpenAround (preK f hf K).1) :
    Opens.comap f (directGermNbhd f K hf U) ≤ U.1 :=
  (proper_neighborhoods f hf K U.1 U.2).choose_spec.2

/-- The inverse of the germ comparison. -/
def directGermInv :
    aroundSections F (preK f hf K).1 ⟶ aroundSections (directOpen f F) K.1 :=
  colimit.desc (openAroundDiagram F (preK f hf K).1)
    { pt := aroundSections (directOpen f F) K.1
      ι :=
        { app := fun U => directGermVia f F K U.unop.1 (directGermNbhd f K hf U.unop)
            (directGermNbhd_mem f K hf U.unop) (directGermNbhd_le f K hf U.unop)
          naturality := by
            intro U U' i
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact (res_directGermVia f F K U.unop.1 U'.unop.1 (leOfHom i.unop) _
              (directGermNbhd_mem f K hf U'.unop) (directGermNbhd_le f K hf U'.unop)).trans
              (directGermVia_eq f F K _ _ _ _ _ _ _) } }

theorem aroundι_directGermInv (U : Opens X) (h : (preK f hf K).1 ⊆ U.1) (V : Opens Y)
    (hV : K.1 ⊆ V.1) (hVU : Opens.comap f V ≤ U) :
    aroundι F U (preK f hf K) h ≫ directGermInv f F K hf = directGermVia f F K U V hV hVU :=
  (colimit.ι_desc _ _).trans (directGermVia_eq f F K _ _ _ _ _ _ _)

theorem isIso_properGermAt : IsIso (properGermAt f hf F K) := by
  refine ⟨directGermInv f F K hf, ?_, ?_⟩
  · apply around_ext (F := directOpen f F) (K := K)
    intro V h
    rw [← Category.assoc, aroundι_properGermAt, Category.comp_id]
    refine (aroundι_directGermInv f F K hf (Opens.comap f V) _ V h le_rfl).trans ?_
    unfold directGermVia
    rw [F.res_id]
    exact Category.id_comp _
  · apply around_ext (F := F) (K := preK f hf K)
    intro U h
    have hV := directGermNbhd_mem f K hf ⟨U, h⟩
    have hVU := directGermNbhd_le f K hf ⟨U, h⟩
    rw [← Category.assoc, aroundι_directGermInv f F K hf U h _ hV hVU, Category.comp_id]
    unfold directGermVia
    rw [Category.assoc]
    refine (congrArg (fun z => F.res U _ hVU ≫ z)
      (aroundι_properGermAt f hf F _ K hV)).trans ?_
    exact res_aroundι F U _ hVU (preK f hf K) _

end Germ

theorem proper_sheaf_comparison {R X Y : Type} [CommRing R] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X) :
    ProperSheafComparisonStatement (f := f) (hf := hf) (F := F) := by
  intro _
  have : ∀ K, IsIso ((properGermComparison f hf F).app K) := fun K =>
    isIso_properGermAt f F K.unop hf
  exact NatIso.isIso_of_isIso_app _

/-! ### Lemma A.3.3: compact sheaves -/

section Compact

variable (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : CompactModule R X)

/-- Keep, from a compatible family over the compact subsets of `f ⁻¹' V`, the coordinates at
inverse images of compact subsets of `V`. -/
def directInsideAt (V : Opens Y) :
    insideSections G (Opens.comap f V) ⟶ insideSections (directCompact f hf G) V :=
  limit.lift (compactInsideDiagram (directCompact f hf G) V)
    { pt := insideSections G (Opens.comap f V)
      π :=
        { app := fun L => insideπ G (Opens.comap f V) (preK f hf L.unop.1)
            (Set.preimage_mono L.unop.2)
          naturality := by
            intro L L' i
            refine (Category.id_comp _).trans ?_
            exact (insideπ_res G (Opens.comap f V) (preK f hf L.unop.1) (preK f hf L'.unop.1)
              (Set.preimage_mono L.unop.2)
              (Set.preimage_mono (show L'.unop.1.1 ⊆ L.unop.1.1 from leOfHom i.unop))).symm } }

theorem directInsideAt_π (V : Opens Y) (L : KSet Y) (h : L.1 ⊆ V.1) :
    directInsideAt f hf G V ≫ insideπ (directCompact f hf G) V L h =
      insideπ G (Opens.comap f V) (preK f hf L) (Set.preimage_mono h) :=
  limit.lift_π _ (op (⟨L, h⟩ : CompactInside V))

/-- The image of a compact set. -/
def directImageK (M : KSet X) : KSet Y := ⟨f '' M.1, M.2.image f.continuous⟩

/-- A coordinate may be computed through any larger compact subset of `V`. -/
theorem directInside_choice (V : Opens Y) (L L' : KSet Y) (hL : L.1 ⊆ V.1) (hL' : L'.1 ⊆ V.1)
    (i : L'.1 ⊆ L.1) (M : KSet X) (hM : M.1 ⊆ (preK f hf L').1) :
    insideπ (directCompact f hf G) V L' hL' ≫ G.res (preK f hf L') M hM =
      insideπ (directCompact f hf G) V L hL ≫
        G.res (preK f hf L) M (Set.Subset.trans hM (Set.preimage_mono i)) := by
  have h : insideπ (directCompact f hf G) V L hL ≫
      G.res (preK f hf L) (preK f hf L') (Set.preimage_mono i) =
        insideπ (directCompact f hf G) V L' hL' :=
    insideπ_res (directCompact f hf G) V L L' hL i
  rw [← h, Category.assoc, G.res_comp]

/-- The inverse of `directInsideAt`: inverse images of compact sets are cofinal. -/
def directInsideInv (V : Opens Y) :
    insideSections (directCompact f hf G) V ⟶ insideSections G (Opens.comap f V) :=
  limit.lift (compactInsideDiagram G (Opens.comap f V))
    { pt := insideSections (directCompact f hf G) V
      π :=
        { app := fun M => insideπ (directCompact f hf G) V (directImageK f M.unop.1)
              (Set.image_subset_iff.2 M.unop.2) ≫
            G.res (preK f hf (directImageK f M.unop.1)) M.unop.1
              (Set.subset_preimage_image f _)
          naturality := by
            intro M M' i
            have k : M'.unop.1.1 ⊆ M.unop.1.1 := leOfHom i.unop
            refine (Category.id_comp _).trans ?_
            refine (directInside_choice f hf G V (directImageK f M.unop.1)
              (directImageK f M'.unop.1) (Set.image_subset_iff.2 M.unop.2)
              (Set.image_subset_iff.2 M'.unop.2) (Set.image_subset f k) M'.unop.1
              (Set.subset_preimage_image f _)).trans ?_
            refine Eq.trans ?_ (Category.assoc _ _ _).symm
            exact congrArg (fun z => insideπ (directCompact f hf G) V
              (directImageK f M.unop.1) (Set.image_subset_iff.2 M.unop.2) ≫ z)
              (G.res_comp (preK f hf (directImageK f M.unop.1)) M.unop.1 M'.unop.1
                (Set.subset_preimage_image f _) k).symm } }

theorem directInsideInv_π (V : Opens Y) (M : KSet X) (h : M.1 ⊆ (Opens.comap f V).1) :
    directInsideInv f hf G V ≫ insideπ G (Opens.comap f V) M h =
      insideπ (directCompact f hf G) V (directImageK f M) (Set.image_subset_iff.2 h) ≫
        G.res (preK f hf (directImageK f M)) M (Set.subset_preimage_image f _) :=
  limit.lift_π _ (op (⟨M, h⟩ : CompactInside (Opens.comap f V)))

theorem isIso_directInsideAt (V : Opens Y) : IsIso (directInsideAt f hf G V) := by
  refine ⟨directInsideInv f hf G V, ?_, ?_⟩
  · apply inside_ext
    intro M h
    rw [Category.assoc, directInsideInv_π, ← Category.assoc, directInsideAt_π, Category.id_comp]
    exact insideπ_res G _ _ _ _ _
  · apply inside_ext
    intro L h
    rw [Category.assoc, directInsideAt_π, directInsideInv_π, Category.id_comp]
    refine (directInside_choice f hf G V L (directImageK f (preK f hf L)) h
      (Set.image_subset_iff.2 (Set.preimage_mono h)) (Set.image_preimage_subset f L.1)
      (preK f hf L) (Set.subset_preimage_image f _)).trans ?_
    exact (congrArg (fun z => insideπ (directCompact f hf G) V L h ≫ z)
      (G.res_id (preK f hf L))).trans (Category.comp_id _)

/-- The comparison `f_* (alphaToOpen G) ⟶ alphaToOpen (f_* G)`. -/
def directInside :
    (directOpen f (alphaToOpen G)).Hom (alphaToOpen (directCompact f hf G)) where
  app V := directInsideAt f hf G V.unop
  naturality := by
    intro V W i
    change insideRes G (OrderHomClass.mono (Opens.comap f) (leOfHom i.unop)) ≫
        directInsideAt f hf G W.unop =
      directInsideAt f hf G V.unop ≫ insideRes (directCompact f hf G) (leOfHom i.unop)
    apply inside_ext
    intro L h
    rw [Category.assoc, directInsideAt_π, insideRes_π, Category.assoc, insideRes_π,
      directInsideAt_π]

theorem isIso_directInside : IsIso (directInside f hf G) := by
  have : ∀ V, IsIso ((directInside f hf G).app V) := fun V => isIso_directInsideAt f hf G V.unop
  exact NatIso.isIso_of_isIso_app _

theorem isIso_aroundStalkMap {F F' : OpenModule R Y} (u : F.Hom F') [IsIso u] (S : Set Y) :
    IsIso (aroundStalkMap u S) := by
  refine ⟨aroundStalkMap (F := F') (G := F) (inv u) S, ?_, ?_⟩
  · rw [← aroundStalkMap_comp, IsIso.hom_inv_id]
    exact aroundStalkMap_id F S
  · rw [← aroundStalkMap_comp, IsIso.inv_hom_id]
    exact aroundStalkMap_id F' S

theorem directInside_square (K : KSet Y) :
    aroundStalkMap (directInside f hf G) K.1 ≫ alphaCounitAt (directCompact f hf G) K =
      properGermAt f hf (alphaToOpen G) K ≫ alphaCounitAt G (preK f hf K) := by
  apply around_ext (F := directOpen f (alphaToOpen G)) (K := K)
  intro V h
  have e1 : aroundι (directOpen f (alphaToOpen G)) V K h ≫
      aroundStalkMap (directInside f hf G) K.1 ≫ alphaCounitAt (directCompact f hf G) K =
        insideπ G (Opens.comap f V) (preK f hf K) (Set.preimage_mono h) := by
    rw [← Category.assoc, aroundι_map, Category.assoc, aroundι_alphaCounitAt]
    exact directInsideAt_π f hf G V K h
  have e2 : aroundι (directOpen f (alphaToOpen G)) V K h ≫
      properGermAt f hf (alphaToOpen G) K ≫ alphaCounitAt G (preK f hf K) =
        insideπ G (Opens.comap f V) (preK f hf K) (Set.preimage_mono h) := by
    rw [← Category.assoc, aroundι_properGermAt, aroundι_alphaCounitAt]
  exact e1.trans e2.symm

variable [T2Space Y] [LocallyCompactSpace Y]

/-- (ShK3) passes to proper direct images. -/
theorem shKThree_directCompact (h : shKThree G) : shKThree (directCompact f hf G) := by
  intro K
  change IsIso (alphaCounitAt (directCompact f hf G) K)
  have h1 : IsIso (alphaCounitAt G (preK f hf K)) := h (preK f hf K)
  have h2 : IsIso (properGermAt f hf (alphaToOpen G) K) :=
    isIso_properGermAt f (alphaToOpen G) K hf
  have h0 : IsIso (directInside f hf G) := isIso_directInside f hf G
  have h3 : IsIso (aroundStalkMap (directInside f hf G) K.1) :=
    isIso_aroundStalkMap (directInside f hf G) K.1
  have h4 : IsIso (aroundStalkMap (directInside f hf G) K.1 ≫
      alphaCounitAt (directCompact f hf G) K) := by
    rw [directInside_square]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (aroundStalkMap (directInside f hf G) K.1) _

end Compact

theorem direct_compact_sections {R X Y : Type} [CommRing R] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : CompactModule R X) :
    DirectCompactStatement (f := f) (hf := hf) (G := G) :=
  ⟨fun h => shKOne_directCompact f hf h, fun h => shKTwo_directCompact f hf h,
    fun h => shKThree_directCompact f hf G h⟩

/-! ### Lemma A.3.3: homotopy K-sheaves -/

section Homotopy

variable (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : KComplex R X)

theorem directResH_resH (i : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1)
    (a : (G.obj K).homology i) :
    resH G i L M g (resH G i K L h a) = resH G i K M (g.trans h) a := by
  have e : resH G i K L h ≫ resH G i L M g = resH G i K M (g.trans h) := by
    unfold resH
    rw [← HomologicalComplex.homologyMap_comp, G.res_comp]
  exact congrArg (fun φ : (G.obj K).homology i ⟶ (G.obj M).homology i => φ a) e

variable [T2Space Y] [LocallyCompactSpace Y]

/-- A.3.2 with a compact neighbourhood: inside a given neighbourhood `W` of `K` there is a compact
neighbourhood whose inverse image lies in a given neighbourhood `U` of `f ⁻¹' K`. -/
theorem directCompactNbhd (K : KSet Y) (W : Opens Y) (hW : K.1 ⊆ W.1) (U : Opens X)
    (hU : (preK f hf K).1 ⊆ U.1) :
    ∃ L : KSet Y, K.1 ⊆ interior L.1 ∧ L.1 ⊆ W.1 ∧ (preK f hf L).1 ⊆ U.1 := by
  obtain ⟨V, hKV, hVU⟩ := proper_neighborhoods f hf K U hU
  obtain ⟨L, hL, hKL, hLV⟩ :=
    exists_compact_between K.2 (V.2.inter W.2) (Set.subset_inter hKV hW)
  exact ⟨⟨L, hL⟩, hKL, hLV.trans Set.inter_subset_right,
    (Set.preimage_mono (hLV.trans Set.inter_subset_left)).trans hVU⟩

/-- (hShK3) passes to proper direct images. -/
theorem compactContinuity_directK (h : compactContinuity G) :
    compactContinuity (directK f hf G) := by
  intro K i
  constructor
  · intro a
    obtain ⟨M, hM, hKM, b, hb⟩ := (h (preK f hf K) i).1 a
    obtain ⟨L, hKL, -, hLM⟩ := directCompactNbhd f hf K ⊤ (Set.subset_univ _)
      ⟨interior M.1, isOpen_interior⟩ hM
    have hLM' : (preK f hf L).1 ⊆ M.1 := hLM.trans interior_subset
    refine ⟨L, hKL, hKL.trans interior_subset, resH G i M (preK f hf L) hLM' b, ?_⟩
    change resH G i (preK f hf L) (preK f hf K) (Set.preimage_mono (hKL.trans interior_subset))
      (resH G i M (preK f hf L) hLM' b) = a
    rw [directResH_resH]
    exact hb
  · intro L hL hKL b hb
    have hL' : (preK f hf K).1 ⊆ interior (preK f hf L).1 :=
      (Set.preimage_mono hL).trans (preimage_interior_subset_interior_preimage f.continuous)
    obtain ⟨M, hM, hML, hzero⟩ :=
      (h (preK f hf K) i).2 (preK f hf L) hL' (Set.preimage_mono hKL) b hb
    obtain ⟨N, hKN, hNL, hNM⟩ := directCompactNbhd f hf K ⟨interior L.1, isOpen_interior⟩ hL
      ⟨interior M.1, isOpen_interior⟩ hM
    have hNL' : N.1 ⊆ L.1 := hNL.trans interior_subset
    have hNM' : (preK f hf N).1 ⊆ M.1 := hNM.trans interior_subset
    refine ⟨N, hKN, hNL', ?_⟩
    change resH G i (preK f hf L) (preK f hf N) (Set.preimage_mono hNL') b = 0
    rw [← directResH_resH G i (preK f hf L) M (preK f hf N) hML hNM', hzero]
    exact map_zero _

end Homotopy

theorem direct_hom_compact {R X Y : Type} [CommRing R] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : KComplex R X) :
    DirectKStatement (f := f) (hf := hf) (G := G) :=
  ⟨fun h => emptyDescent_directK f hf h, fun h => mvDescent_directK f hf h,
    fun h => compactContinuity_directK f hf G h⟩

end ImplicitAtlas.Full.XP.SheafImages
