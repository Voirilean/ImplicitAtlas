import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Lemma A.6.3(iii): relative chains along a filtered family of closed sets

The comparison `colim_L C•(X, X ∖ L) → C•(X, X ∖ ⋂ L)` is an isomorphism of chain complexes: a
singular simplex has compact image, so it misses `⋂ L` only if it misses some member.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ImplicitAtlas.Full.HA

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

theorem elem_of_isZero {M : ModuleCat.{0} R} (h : IsZero M) (x : M) : x = 0 := by
  have h1 : 𝟙 M = 0 := h.eq_of_src _ _
  have h2 := congrArg (fun f => f.hom x) h1
  simpa using h2

theorem iso_inv_hom_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (x : M) : e.inv (e.hom x) = x := by
  have h := congrArg (fun f => f.hom x) e.hom_inv_id
  simpa using h

theorem iso_hom_inv_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (x : N) : e.hom (e.inv x) = x := by
  have h := congrArg (fun f => f.hom x) e.inv_hom_id
  simpa using h

theorem compactSpace_simplex (k : ℕ) :
    CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk k) : Type) := by
  change CompactSpace {f : Fin (k + 1) → NNReal | ∑ i, f i = 1}
  refine isCompact_iff_compactSpace.mp ?_
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (k + 1) => isCompact_Icc (a := (0 : NNReal)) (b := 1))
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
    fun f hf i _ => ⟨zero_le _, ?_⟩
  exact (Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)).trans_eq hf

theorem pairProj_surjective (A : Set X) (k : ℕ) :
    Function.Surjective ((singularPairProj R A).f k) := by
  haveI : Epi (singularPairProj R A) := singularPairProj_epi R A
  haveI : Epi ((singularPairProj R A).f k) := by
    change Epi ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).map
      (singularPairProj R A))
    infer_instance
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem pairProj_exact (A : Set X) (k : ℕ)
    (c : ((singularFunctor R).obj (TopCat.of X)).X k)
    (hc : (singularPairProj R A).f k c = 0) :
    ∃ c', (subspaceChain R A).f k c' = c := by
  have h : (ShortComplex.mk (subspaceChain R A) (cokernel.π (subspaceChain R A))
      (cokernel.condition _)).Exact := ShortComplex.exact_cokernel _
  have hk := h.map (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k)
  exact (ShortComplex.moduleCat_exact_iff _).1 hk c hc

theorem pairProj_subspace (A : Set X) (k : ℕ)
    (c' : ((singularFunctor R).obj (TopCat.of ↥A)).X k) :
    (singularPairProj R A).f k ((subspaceChain R A).f k c') = 0 := by
  have h : subspaceChain R A ≫ singularPairProj R A = 0 := cokernel.condition _
  have h2 := congrArg (fun φ => (φ.f k).hom c') h
  simpa using h2

/-- Singular simplices of `X` in degree `k`. -/
abbrev Simp (k : ℕ) : Type := SimplexCategory.toTop.obj (SimplexCategory.mk k) ⟶ TopCat.of X

/-- A singular chain as a finitely supported function on singular simplices. -/
def coeffs (k : ℕ) (c : ((singularFunctor R).obj (TopCat.of X)).X k) : Simp X k →₀ R := c

theorem support_of_mem_range (A : Set X) (k : ℕ)
    (c' : ((singularFunctor R).obj (TopCat.of ↥A)).X k) (σ : Simp X k)
    (hσ : σ ∈ (coeffs R X k ((subspaceChain R A).f k c')).support) :
    Set.range ((σ : C(_, X)) : _ → X) ⊆ A := by
  classical
  have h : coeffs R X k ((subspaceChain R A).f k c') =
      Finsupp.mapDomain (fun τ : Simp (↥A) k => τ ≫
        (show TopCat.of ↥A ⟶ TopCat.of X from
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))) c' := rfl
  rw [h] at hσ
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  rintro _ ⟨t, rfl⟩
  exact ((τ : C(_, ↥A)) t).2

theorem mem_range_of_support (A : Set X) (k : ℕ)
    (c : ((singularFunctor R).obj (TopCat.of X)).X k)
    (hc : ∀ σ ∈ (coeffs R X k c).support, Set.range ((σ : C(_, X)) : _ → X) ⊆ A) :
    ∃ c', (subspaceChain R A).f k c' = c := by
  classical
  let incl : TopCat.of ↥A ⟶ TopCat.of X :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))
  let lift : (σ : {σ // σ ∈ (coeffs R X k c).support}) → Simp (↥A) k := fun σ =>
    (⟨fun t => ⟨(σ.1 : C(_, X)) t, hc σ.1 σ.2 ⟨t, rfl⟩⟩,
      (σ.1 : C(_, X)).continuous.subtype_mk _⟩ : C(_, ↥A))
  let c'' : Simp (↥A) k →₀ R :=
    ∑ σ ∈ (coeffs R X k c).support.attach, Finsupp.single (lift σ) (coeffs R X k c σ.1)
  refine ⟨c'', ?_⟩
  have h : ∀ d : Simp (↥A) k →₀ R, coeffs R X k ((subspaceChain R A).f k d) =
      Finsupp.lmapDomain R R (fun τ : Simp (↥A) k => τ ≫ incl) d := fun _ => rfl
  change coeffs R X k ((subspaceChain R A).f k c'') = coeffs R X k c
  rw [h c'']
  simp only [c'', map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hl : ∀ σ : {σ // σ ∈ (coeffs R X k c).support}, lift σ ≫ incl = σ.1 := fun σ => rfl
  simp only [hl]
  rw [Finset.sum_attach _ (fun σ => Finsupp.single σ (coeffs R X k c σ))]
  exact Finsupp.sum_single _

theorem proj_pairMap_id (A B : Set X) (hf : Set.MapsTo (ContinuousMap.id X) A B) (k : ℕ)
    (c : ((singularFunctor R).obj (TopCat.of X)).X k) :
    (pairMap R A B (ContinuousMap.id X) hf).f k ((singularPairProj R A).f k c) =
      (singularPairProj R B).f k c := by
  have h : singularPairProj R A ≫ pairMap R A B (ContinuousMap.id X) hf =
      singularPairProj R B := by
    rw [pairMap_proj]
    have h1 : (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X) (ContinuousMap.id X) =
        𝟙 _ := (singularFunctor R).map_id (TopCat.of X)
    rw [h1, Category.id_comp]
  have h2 := congrArg (fun φ => (φ.f k).hom c) h
  simpa using h2

/-- A finite set of simplices avoiding the intersection avoids one member below `L`. -/
theorem exists_member {S : Set (Set X)} (hS : FilteredClosedFamily S) {L : Set X} (hL : L ∈ S)
    (k : ℕ) (T : Finset (Simp X k))
    (hT : ∀ σ ∈ T, Set.range ((σ : C(_, X)) : _ → X) ⊆ (⋂₀ S)ᶜ) :
    ∃ M ∈ S, M ⊆ L ∧ ∀ σ ∈ T, Set.range ((σ : C(_, X)) : _ → X) ⊆ Mᶜ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, hL, subset_rfl, by simp⟩
  | insert hσ ih =>
    rename_i σ T
    obtain ⟨M, hM, hML, hMT⟩ := ih fun τ hτ => hT τ (Finset.mem_insert_of_mem hτ)
    haveI := compactSpace_simplex k
    haveI : Nonempty ↥S := hS.1.to_subtype
    have hcomp : IsCompact (Set.range ((σ : C(_, X)) : _ → X)) :=
      isCompact_range (σ : C(_, X)).continuous
    obtain ⟨N, hN⟩ := hcomp.elim_directed_cover (fun N : ↥S => (N.1)ᶜ)
      (fun N => (hS.2.1 N.1 N.2).isOpen_compl)
      (by
        intro x hx
        have h1 := hT σ (Finset.mem_insert_self _ _) hx
        rw [Set.mem_compl_iff, Set.mem_sInter] at h1
        push_neg at h1
        obtain ⟨N, hN, hxN⟩ := h1
        exact Set.mem_iUnion.2 ⟨⟨N, hN⟩, hxN⟩)
      (fun a b => by
        obtain ⟨c, hc, h1, h2⟩ := hS.2.2 a.1 a.2 b.1 b.2
        exact ⟨⟨c, hc⟩, Set.compl_subset_compl.2 h1, Set.compl_subset_compl.2 h2⟩)
    obtain ⟨P, hP, hPM, hPN⟩ := hS.2.2 M hM N.1 N.2
    refine ⟨P, hP, hPM.trans hML, fun τ hτ => ?_⟩
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    · exact hN.trans (Set.compl_subset_compl.2 hPN)
    · exact (hMT τ hτ).trans (Set.compl_subset_compl.2 hPM)

theorem support_chainComparison (m : ℤ) (S : Set (Set X)) (K : Set X) (h : K = ⋂₀ S)
    (hS : FilteredClosedFamily S) (n : ℤ) : (supportSet R m X).chainComparison K S n := by
  classical
  have hK := subset_of_eq_sInter h
  by_cases hn : ∃ k : ℕ, (ImplicitAtlas.chainIndex m).f k = n
  swap
  · have hz : ∀ A : Set X, IsZero (((supportSet R m X).obj A).X n) := fun A =>
      HomologicalComplex.isZero_extend_X (singularPair R Aᶜ) (ImplicitAtlas.chainIndex m) n
        fun k hk => hn ⟨k, hk⟩
    refine ⟨fun a => ?_, fun L hL _ b _ => ⟨L, hL, subset_rfl, elem_of_isZero R (hz L) _⟩⟩
    obtain ⟨L, hL⟩ := hS.1
    exact ⟨L, hL, hK L hL, 0, by rw [map_zero]; exact (elem_of_isZero R (hz K) a).symm⟩
  obtain ⟨k, rfl⟩ := hn
  let ι : ∀ A : Set X, ((supportSet R m X).obj A).X ((ImplicitAtlas.chainIndex m).f k) ≅
      (singularPair R Aᶜ).X k := fun A =>
    (singularPair R Aᶜ).extendXIso (ImplicitAtlas.chainIndex m) rfl
  have hres : ∀ (A B : Set X) (g : B ⊆ A)
      (y : ((supportSet R m X).obj A).X ((ImplicitAtlas.chainIndex m).f k)),
      ((supportSet R m X).res A B g).f ((ImplicitAtlas.chainIndex m).f k) y =
        (ι B).inv ((pairMap R Aᶜ Bᶜ (ContinuousMap.id X) (fun x hx hxB => hx (g hxB))).f k
          ((ι A).hom y)) := by
    intro A B g y
    have e := HomologicalComplex.extendMap_f
      (pairMap R Aᶜ Bᶜ (ContinuousMap.id X) (fun x hx hxB => hx (g hxB)))
      (ImplicitAtlas.chainIndex m) (i := k) (i' := (ImplicitAtlas.chainIndex m).f k) rfl
    have e2 := congrArg (fun φ => φ.hom y) e
    simpa [supportSet, regradeFunctor, ComplexShape.Embedding.extendFunctor, ι] using e2
  refine ⟨fun a => ?_, fun L hL hKL b hb => ?_⟩
  · obtain ⟨L, hL⟩ := hS.1
    obtain ⟨c, hc⟩ := pairProj_surjective R X Kᶜ k ((ι K).hom a)
    refine ⟨L, hL, hK L hL, (ι L).inv ((singularPairProj R Lᶜ).f k c), ?_⟩
    rw [hres, iso_hom_inv_apply, proj_pairMap_id, hc, iso_inv_hom_apply]
  · obtain ⟨c, hc⟩ := pairProj_surjective R X Lᶜ k ((ι L).hom b)
    rw [hres, ← hc, proj_pairMap_id] at hb
    have hzero : (singularPairProj R Kᶜ).f k c = 0 := by
      have h1 := congrArg (ι K).hom hb
      rwa [iso_hom_inv_apply, map_zero] at h1
    obtain ⟨c', hc'⟩ := pairProj_exact R X Kᶜ k c hzero
    have hsupp : ∀ σ ∈ (coeffs R X k c).support,
        Set.range ((σ : C(_, X)) : _ → X) ⊆ (⋂₀ S)ᶜ := by
      intro σ hσ
      rw [← hc'] at hσ
      rw [← h]
      exact support_of_mem_range R X Kᶜ k c' σ hσ
    obtain ⟨M, hM, hML, hMT⟩ := exists_member X hS hL k _ hsupp
    obtain ⟨d, hd⟩ := mem_range_of_support R X Mᶜ k c hMT
    refine ⟨M, hM, hML, ?_⟩
    rw [hres, ← hc, proj_pairMap_id, ← hd, pairProj_subspace, map_zero]

theorem isIso_familyComparison_of_chain (F : SetComplex R X) (S : Set (Set X)) (K : Set X)
    (hK : ∀ L ∈ S, K ⊆ L) (hS : FilteredClosedFamily S)
    (hc : ∀ n, F.chainComparison K S n) : IsIso (F.familyComparison S K hK) := by
  haveI : Nonempty ↥S := hS.1.to_subtype
  haveI : IsDirected (↥S) (· ≥ ·) := ⟨fun a b => by
    obtain ⟨c, hcS, h1, h2⟩ := hS.2.2 a.1 a.2 b.1 b.2
    exact ⟨⟨c, hcS⟩, h1, h2⟩⟩
  have key : ∀ n, IsIso ((F.familyComparison S K hK).f n) := by
    intro n
    have hcol := isColimitOfPreserves
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
      (colimit.isColimit (F.familyDiagram S))
    have hι : ∀ (j : (↥S)ᵒᵖ) (b : (F.obj j.unop.1).X n),
        (F.familyComparison S K hK).f n ((colimit.ι (F.familyDiagram S) j).f n b) =
          (F.res j.unop.1 K (hK _ j.unop.2)).f n b := by
      intro j b
      have h1 : colimit.ι (F.familyDiagram S) j ≫ F.familyComparison S K hK =
          F.res j.unop.1 K (hK _ j.unop.2) := colimit.ι_desc _ _
      have h2 := congrArg (fun φ => (φ.f n).hom b) h1
      simpa using h2
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(injective_iff_map_eq_zero ((F.familyComparison S K hK).f n).hom).2 fun x hx => ?_,
      fun a => ?_⟩
    · obtain ⟨j, b, hb⟩ := Concrete.isColimit_exists_rep _ hcol x
      have hb' : (colimit.ι (F.familyDiagram S) j).f n b = x := hb
      rw [← hb']
      have hz : (F.res j.unop.1 K (hK _ j.unop.2)).f n b = 0 := by
        rw [← hι j b, hb']
        exact hx
      obtain ⟨M, hM, g, hg⟩ := (hc n).2 j.unop.1 j.unop.2 (hK _ j.unop.2) b hz
      have w : F.res j.unop.1 M g ≫ colimit.ι (F.familyDiagram S) (op ⟨M, hM⟩) =
          colimit.ι (F.familyDiagram S) j :=
        colimit.w (F.familyDiagram S) (show j ⟶ op ⟨M, hM⟩ from (homOfLE (show
          (⟨M, hM⟩ : ↥S) ≤ j.unop from g)).op)
      have w2 := congrArg (fun φ => (φ.f n).hom b) w
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at w2
      have hg' : ((F.res j.unop.1 M g).f n).hom b = 0 := hg
      refine w2.symm.trans ?_
      rw [hg', map_zero]
    · obtain ⟨L, hL, hKL, b, hb⟩ := (hc n).1 a
      exact ⟨(colimit.ι (F.familyDiagram S) (op ⟨L, hL⟩)).f n b, (hι (op ⟨L, hL⟩) b).trans hb⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Lemma A.6.3(iii).** -/
theorem chain_filtered_qiso (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    SupportFilteredQuasiIso R m X := by
  intro S K h hS i
  haveI := isIso_familyComparison_of_chain R X (supportSet R m X) S K (subset_of_eq_sInter h) hS
    (support_chainComparison R X m S K h hS)
  change IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) i).map
    ((supportSet R m X).familyComparison S K (subset_of_eq_sInter h)))
  infer_instance

end ImplicitAtlas.Full.HA
