import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.SheafComparison

/-!
Pardon, Lemma A.4.16: a `K`-presheaf of modules with `(ShK1)`, `(ShK3)` and vanishing stalks has
vanishing Čech cohomology.  Every section over a compact set vanishes on the compact subsets of a
small open neighbourhood of each point, so a fine enough finite compact cover kills every cochain.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

noncomputable section

namespace ImplicitAtlas.Full.XP

namespace CechNormVanish

variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem openAround_nonempty (S : Set X) : Nonempty (OpenAround S) :=
  ⟨⟨⊤, Set.subset_univ _⟩⟩

private theorem openAround_directed (S : Set X) : IsDirected (OpenAround S) (· ≥ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊓ b.1, Set.subset_inter a.2 b.2⟩,
    show a.1 ⊓ b.1 ≤ a.1 from inf_le_left, show a.1 ⊓ b.1 ≤ b.1 from inf_le_right⟩⟩

variable [CompactSpace X] [T2Space X]

/-- A section over a compact set vanishes near every point. -/
theorem local_vanishing (F : CompactModule R X) (h1 : shKOne F) (h3 : shKThree F)
    (h0 : vanishingStalks F) (K : KSet X) (s : F.obj K) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ (L : KSet X) (h : L ≤ K), L.1 ⊆ V → F.res K L h s = 0 := by
  by_cases hx : x ∈ K.1
  swap
  · refine ⟨K.1ᶜ, K.2.isClosed.isOpen_compl, hx, fun L h hL => ?_⟩
    have hLe : L = ⟨∅, isCompact_empty⟩ := by
      apply Subtype.ext
      exact Set.eq_empty_iff_forall_not_mem.mpr fun y hy => hL hy (h hy)
    subst hLe
    exact @Subsingleton.elim _ h1 _ _
  haveI := openAround_nonempty (X := X) K.1
  haveI := openAround_directed (X := X) K.1
  haveI : IsIso (alphaCounitAt F K) := h3 K
  set a := inv (alphaCounitAt F K) s with ha
  have has : alphaCounitAt F K a = s := by
    rw [ha, ← ModuleCat.comp_apply, IsIso.inv_hom_id]
    rfl
  obtain ⟨j, t, ht⟩ := Concrete.colimit_exists_rep (openAroundDiagram (alphaToOpen F) K.1) a
  have hjK : K.1 ⊆ j.unop.1.1 := j.unop.2
  have hs : s = insideπ F j.unop.1 K hjK t := by
    rw [← has, ← ht, ← aroundι_alphaCounitAt F j.unop.1 K hjK, ModuleCat.comp_apply]
    rfl
  let Px : KSet X := ⟨{x}, isCompact_singleton⟩
  have hPK : Px ≤ K := show ({x} : Set X) ⊆ K.1 from Set.singleton_subset_iff.mpr hx
  have hPU : Px.1 ⊆ j.unop.1.1 := Set.Subset.trans hPK hjK
  haveI := openAround_nonempty (X := X) Px.1
  haveI := openAround_directed (X := X) Px.1
  haveI : IsIso (alphaCounitAt F Px) := h3 Px
  have hb : colimit.ι (openAroundDiagram (alphaToOpen F) Px.1) (op ⟨j.unop.1, hPU⟩) t = 0 := by
    apply (ModuleCat.mono_iff_injective (alphaCounitAt F Px)).mp inferInstance
    rw [map_zero]
    have h2 : alphaCounitAt F Px
        (colimit.ι (openAroundDiagram (alphaToOpen F) Px.1) (op ⟨j.unop.1, hPU⟩) t) =
        insideπ F j.unop.1 Px hPU t := by
      rw [← aroundι_alphaCounitAt F j.unop.1 Px hPU, ModuleCat.comp_apply]
      rfl
    rw [h2]
    have : Subsingleton (F.obj Px) := h0 x
    exact Subsingleton.elim _ _
  have hb' : colimit.ι (openAroundDiagram (alphaToOpen F) Px.1) (op ⟨j.unop.1, hPU⟩) t =
      colimit.ι (openAroundDiagram (alphaToOpen F) Px.1) (op ⟨j.unop.1, hPU⟩) 0 := by
    rw [hb, map_zero]
  obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq
    (openAroundDiagram (alphaToOpen F) Px.1) _ _ hb'
  have hV : k.unop.1 ≤ j.unop.1 := leOfHom f.unop
  have hres : insideRes F hV t = 0 := by
    have h2 : ((openAroundDiagram (alphaToOpen F) Px.1).map g).hom 0 = 0 := map_zero _
    exact hfg.trans h2
  refine ⟨k.unop.1.1, k.unop.1.2, k.unop.2 (Set.mem_singleton x), fun L h hL => ?_⟩
  have e1 : F.res K L h s = insideπ F j.unop.1 L (Set.Subset.trans h hjK) t := by
    rw [hs, ← insideπ_res F j.unop.1 K L hjK h, ModuleCat.comp_apply]
  have e2 : insideπ F j.unop.1 L (Set.Subset.trans h hjK) t =
      insideπ F k.unop.1 L hL (insideRes F hV t) := by
    rw [← ModuleCat.comp_apply, insideRes_π]
  rw [e1, e2, hres, map_zero]

/-- The same for the degree components of the complex concentrated in degree zero. -/
theorem local_vanishing_degree (F : CompactModule R X) (h1 : shKOne F) (h3 : shKThree F)
    (h0 : vanishingStalks F) (K : KSet X) (i : ℤ) (z : ((moduleKComplex F).obj K).X i) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ (L : KSet X) (h : L.1 ⊆ K.1), L.1 ⊆ V → ((moduleKComplex F).res K L h).f i z = 0 := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨V, hV, hxV, hv⟩ := local_vanishing F h1 h3 h0 K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj K)).hom z) x
    refine ⟨V, hV, hxV, fun L h hL => ?_⟩
    have e : ((moduleKComplex F).res K L h).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj K)).hom ≫
          F.res K L h ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj L)).inv :=
      HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 _
    rw [e, ModuleCat.comp_apply, ModuleCat.comp_apply]
    exact (congrArg _ (hv L h hL)).trans (map_zero _)
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun L h _ => ?_⟩
    have hz : IsZero (((moduleKComplex F).obj K).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (F.obj K) i hi
    have : z = 0 := by
      have e : (𝟙 (((moduleKComplex F).obj K).X i)) = 0 := hz.eq_of_src _ _
      have := congrArg (fun φ => φ z) e
      simpa using this
    rw [this, map_zero]

/-- On every finite compact cover, every cochain is killed by a suitable refinement. -/
theorem exists_refinement (F : CompactModule R X) (h1 : shKOne F) (h3 : shKThree F)
    (h0 : vanishingStalks F) {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (w : HA.CompactCech.CechGraded C (moduleKComplex F) q) :
    ∃ (m : ℕ) (D : CompactCover X m) (f : Fin m → Fin n) (h : C.Refines D f),
      (HA.CompactCech.cechRefine C D f h (moduleKComplex F)).f q w = 0 := by
  classical
  have hloc : ∀ (x : X) (p : Fin n) (S : {S : Finset (Fin n) // S.card = (p : ℕ) + 1}),
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ (L : KSet X) (h : L.1 ⊆ (C.overlap S.val).1),
        L.1 ⊆ V → ((moduleKComplex F).res (C.overlap S.val) L h).f (q - ((p : ℕ) : ℤ))
          (w p S) = 0 :=
    fun x p S => local_vanishing_degree F h1 h3 h0 _ _ _ x
  choose V hVo hxV hV using hloc
  let W : X → Set X := fun x => ⋂ p : Fin n,
    ⋂ S : {S : Finset (Fin n) // S.card = (p : ℕ) + 1}, V x p S
  have hWo : ∀ x, IsOpen (W x) := fun x =>
    isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun S => hVo x p S
  have hxW : ∀ x, x ∈ W x := fun x =>
    Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun S => hxV x p S
  have hN : ∀ x : X, ∃ N : Set X, IsCompact N ∧ x ∈ interior N ∧ N ⊆ W x :=
    fun x => exists_compact_subset (hWo x) (hxW x)
  choose N hNc hxN hNW using hN
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => interior (N x))
    (fun x => isOpen_interior.mem_nhds (hxN x))
  let e : Fin (Fintype.card (t × Fin n)) ≃ t × Fin n := (Fintype.equivFin (t × Fin n)).symm
  let D : CompactCover X (Fintype.card (t × Fin n)) :=
    { piece := fun k => ⟨N (e k).1.1 ∩ (C.piece (e k).2).1,
        (hNc _).inter_right (C.piece (e k).2).2.isClosed⟩
      cover := fun y => by
        have hy : y ∈ ⋃ x ∈ t, interior (N x) := by
          rw [ht]
          trivial
        obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨i, hi⟩ := C.cover y
        refine ⟨e.symm (⟨x, hxt⟩, i), ?_⟩
        show y ∈ N (e (e.symm (⟨x, hxt⟩, i))).1.1 ∩ (C.piece (e (e.symm (⟨x, hxt⟩, i))).2).1
        rw [e.apply_symm_apply]
        exact ⟨interior_subset hyx, hi⟩ }
  have hR : C.Refines D (fun k => (e k).2) := fun k => Set.inter_subset_right
  refine ⟨_, D, _, hR, ?_⟩
  funext p T
  rw [HA.CompactCech.cechRefine_apply]
  by_cases hc : (T.val.image fun k => (e k).2).card = p + 1
  swap
  · rw [dif_neg hc]
    rfl
  rw [dif_pos hc]
  have hp : p < n := by
    have := Finset.card_le_univ (T.val.image fun k => (e k).2)
    rw [Fintype.card_fin, hc] at this
    omega
  obtain ⟨k, hk⟩ : T.val.Nonempty := Finset.card_pos.mp (by rw [T.property]; omega)
  have hsub : (D.overlap T.val).1 ⊆ V (e k).1.1 ⟨p, hp⟩ ⟨_, hc⟩ := fun y hy => by
    have hyW : y ∈ W (e k).1.1 := hNW _ (hy k hk).1
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hyW ⟨p, hp⟩) ⟨_, hc⟩
  have hz := hV (e k).1.1 ⟨p, hp⟩ ⟨_, hc⟩ (D.overlap T.val)
    (C.refinement_subset D _ hR T.val) hsub
  refine (congrArg (fun z => HA.CompactCech.refineSign R (fun k => (e k).2) T.val • z) hz).trans ?_
  exact smul_zero _

end CechNormVanish

open CechNormVanish

theorem cech_norm_vanish : ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X], HA.CompactCech.StalksVanishStatement R X := by
  classical
  intro R _ X _ _ _ F h1 h3 h0 q
  have key : ∀ v : HA.CompactCech.sumCovers (moduleKComplex F) q,
      (HA.CompactCech.refinementRelations (moduleKComplex F) q).mkQ v = 0 := by
    intro v
    induction v using DirectSum.induction_on with
    | H_zero => exact map_zero _
    | H_plus a b ha hb => rw [map_add, ha, hb, add_zero]
    | H_basic U y =>
      obtain ⟨n, C⟩ := U
      change (HA.CompactCech.refinementRelations (moduleKComplex F) q).mkQ
        (HA.CompactCech.coverIn (moduleKComplex F) q C y) = 0
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((HA.CompactCech.compactTotal C (moduleKComplex F)).homologyπ q)).mp inferInstance y
      obtain ⟨m, D, f, h, hz⟩ := exists_refinement F h1 h3 h0 C q
        ((HA.CompactCech.compactTotal C (moduleKComplex F)).iCycles q z)
      rw [HA.CompactCech.coverIn_refine C D f h (moduleKComplex F) q]
      have hc : HomologicalComplex.cyclesMap (HA.CompactCech.cechRefine C D f h (moduleKComplex F)) q z = 0 := by
        apply (ModuleCat.mono_iff_injective
          ((HA.CompactCech.compactTotal D (moduleKComplex F)).iCycles q)).mp inferInstance
        rw [map_zero, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
          ModuleCat.comp_apply]
        exact hz
      have hH : HomologicalComplex.homologyMap (HA.CompactCech.cechRefine C D f h (moduleKComplex F)) q
          ((HA.CompactCech.compactTotal C (moduleKComplex F)).homologyπ q z) = 0 := by
        rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
          ModuleCat.comp_apply, hc, map_zero]
      rw [hH, map_zero, map_zero]
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [key a, key b]

end ImplicitAtlas.Full.XP
