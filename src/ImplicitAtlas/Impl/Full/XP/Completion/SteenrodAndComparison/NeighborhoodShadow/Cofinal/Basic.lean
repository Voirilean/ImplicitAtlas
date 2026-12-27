import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Basic

open CategoryTheory TopologicalSpace Opposite Finset
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal

/-- An empty topological space is a finite polyhedron (`m = 0`, `F = ∅`). -/
private lemma finitePolyhedron_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    FinitePolyhedron X := by
  refine ⟨0, ∅, fun _ h => False.elim h, ⟨?_⟩⟩
  haveI : IsEmpty {w : Fin 0 → ℝ //
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ (∅ : Set (Set (Fin 0)))} :=
    ⟨fun w => w.2.2.2⟩
  exact
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := fun x => isEmptyElim x
      right_inv := fun y => isEmptyElim y
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- A downward-closed subcomplex of a triangulation `T` gives a finite polyhedron. -/
private lemma finitePolyhedron_of_subcomplex {X : Type} [TopologicalSpace X] (T : Tri X)
    (G : Finset (Finset T.V)) (hGsub : G ⊆ T.F)
    (hGdown : ∀ A ∈ G, ∀ D ⊆ A, D ∈ G) :
    FinitePolyhedron ↥({x : X | supp (lam T x) ∈ G}) := by
  classical
  let K : Set X := {x : X | supp (lam T x) ∈ G}
  let eV : T.V ≃ Fin (Fintype.card T.V) := Fintype.equivFin T.V
  let F : Set (Set (Fin (Fintype.card T.V))) :=
    {S | ∃ A ∈ G, (eV '' (A : Set T.V)) = S}
  have hFdown : ∀ S ∈ F, ∀ D ⊆ S, D ∈ F := by
    rintro S ⟨A, hA, rfl⟩ D hDS
    let B : Finset T.V := A.filter (fun v => eV v ∈ D)
    have hBA : B ⊆ A := filter_subset _ _
    refine ⟨B, hGdown A hA B hBA, ?_⟩
    ext j
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem_filter.1 hv).2
    · intro hj
      obtain ⟨v, hvA, rfl⟩ := hDS hj
      exact ⟨v, mem_filter.2 ⟨hvA, hj⟩, rfl⟩
  let R : Set (Fin (Fintype.card T.V) → ℝ) :=
    {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ F}
  have htoR : ∀ x : ↥K, (fun i => lam T x.1 (eV.symm i)) ∈ R := by
    intro x
    refine ⟨fun i => lam_nonneg T x.1 (eV.symm i), ?_, ?_⟩
    · rw [Equiv.sum_comp eV.symm (lam T x.1), lam_sum T x.1]
    · refine ⟨supp (lam T x.1), x.2, ?_⟩
      ext i
      simp only [Set.mem_image, Finset.mem_coe, mem_supp, Set.mem_setOf_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa using hv
      · intro hi
        exact ⟨eV.symm i, hi, eV.apply_symm_apply i⟩
  have htoK : ∀ w : ↥R, (fun v => w.1 (eV v)) ∈ realSet T.F := by
    intro w
    refine ⟨fun v => w.2.1 (eV v), ?_, ?_⟩
    · rw [Equiv.sum_comp eV w.1, w.2.2.1]
    · obtain ⟨A, hA, hAS⟩ := w.2.2.2
      have hsupp : supp (fun v => w.1 (eV v)) = A := by
        ext v
        rw [mem_supp]
        have : eV v ∈ {i | w.1 i ≠ 0} ↔ eV v ∈ eV '' (A : Set T.V) := by rw [hAS]
        simpa [eV.injective.mem_set_image] using this
      rw [hsupp]
      exact hGsub hA
  have hmemK : ∀ w : ↥R, T.e.symm ⟨fun v => w.1 (eV v), htoK w⟩ ∈ K := by
    intro w
    change supp (lam T (T.e.symm ⟨fun v => w.1 (eV v), htoK w⟩)) ∈ G
    have hlam : lam T (T.e.symm ⟨fun v => w.1 (eV v), htoK w⟩) = fun v => w.1 (eV v) := by
      simp [lam]
    rw [hlam]
    obtain ⟨A, hA, hAS⟩ := w.2.2.2
    have hsupp : supp (fun v => w.1 (eV v)) = A := by
      ext v
      rw [mem_supp]
      have : eV v ∈ {i | w.1 i ≠ 0} ↔ eV v ∈ eV '' (A : Set T.V) := by rw [hAS]
      simpa [eV.injective.mem_set_image] using this
    rwa [hsupp]
  refine ⟨Fintype.card T.V, F, hFdown, ⟨?_⟩⟩
  refine
    { toFun := fun x => ⟨fun i => lam T x.1 (eV.symm i), htoR x⟩
      invFun := fun w => ⟨T.e.symm ⟨fun v => w.1 (eV v), htoK w⟩, hmemK w⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h1 : (⟨fun v => lam T x.1 (eV.symm (eV v)), htoK ⟨_, htoR x⟩⟩ : realSet T.F) =
            T.e x.1 := by
          apply Subtype.ext
          funext v
          simp [lam]
        change T.e.symm _ = x.1
        rw [h1, T.e.symm_apply_apply]
      right_inv := fun w => by
        apply Subtype.ext
        funext i
        simp [lam]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact ((continuous_apply (eV.symm i)).comp (continuous_lam T)).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (T.e.symm.continuous.comp ?_) _
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact (continuous_apply (eV v)).comp continuous_subtype_val }

/-- Every finite polyhedron satisfies `PolyhedraCofinal`. -/
theorem polyhedraCofinal_of_finitePolyhedron {B : Type} [TopologicalSpace B]
    (h : FinitePolyhedron B) : PolyhedraCofinal B := by
  classical
  obtain ⟨T0⟩ := tri_of h
  haveI : CompactSpace B := T0.compactSpace
  haveI : T2Space B := T0.t2Space
  intro S hS W
  by_cases hSempty : S = ∅
  · subst hSempty
    haveI : IsEmpty ↥(∅ : Set B) := by simp
    exact ⟨∅, finitePolyhedron_of_isEmpty, isCompact_empty, by simp, Set.empty_subset _⟩
  by_cases hWuniv : W.valᶜ = ∅
  · have hW : W.val = Set.univ := Set.compl_empty_iff.1 hWuniv
    refine ⟨Set.univ, ?_, isCompact_univ, by simp, by simp [hW]⟩
    obtain ⟨m, F, hdown, ⟨e⟩⟩ := h
    exact ⟨m, F, hdown, ⟨(Homeomorph.Set.univ B).trans e⟩⟩
  have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.2 hSempty
  have hWcne : W.valᶜ.Nonempty := Set.nonempty_iff_ne_empty.2 hWuniv
  have hWcComp : IsCompact W.valᶜ := W.property.1.isClosed_compl.isCompact
  have hprodComp : IsCompact (S ×ˢ W.valᶜ) := hS.prod hWcComp
  have hprodNe : (S ×ˢ W.valᶜ).Nonempty := hSne.prod hWcne
  let fdist : B × B → ℝ := fun p => dist (lam T0 p.1) (lam T0 p.2)
  have hfcont : Continuous fdist :=
    ((continuous_lam T0).comp continuous_fst).dist ((continuous_lam T0).comp continuous_snd)
  obtain ⟨⟨s0, y0⟩, ⟨hs0, hy0⟩, hmin⟩ := hprodComp.exists_isMinOn hprodNe hfcont.continuousOn
  set δ : ℝ := dist (lam T0 s0) (lam T0 y0) with hδdef
  have hδpos : 0 < δ := by
    refine dist_pos.2 fun heq => ?_
    have hxy : s0 = y0 := T0.e.injective (Subtype.ext heq)
    exact hy0 (hxy ▸ W.property.2 hs0)
  obtain ⟨T, ε, N, hεle, hfine⟩ := exists_fine T0 (δ / 2) (half_pos hδpos)
  let G : Finset (Finset T.V) :=
    T.F.filter fun A => ∃ Bface ∈ T.F, A ⊆ Bface ∧ ∃ s ∈ S, ∀ v ∉ Bface, lam T s v = 0
  have hGsub : G ⊆ T.F := filter_subset _ _
  have hGdown : ∀ A ∈ G, ∀ D ⊆ A, D ∈ G := by
    intro A hA D hDA
    obtain ⟨hAF, Bface, hBF, hAB, s, hsS, hs0⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨T.down A hAF D hDA, Bface, hBF, hDA.trans hAB, s, hsS, hs0⟩
  let K : Set B := {x : B | supp (lam T x) ∈ G}
  have hKfp : FinitePolyhedron ↥K := finitePolyhedron_of_subcomplex T G hGsub hGdown
  have hKclosed : IsClosed K := by
    have hKeq : K = ⋃ A ∈ G, {x : B | ∀ v ∉ A, lam T x v = 0} := by
      ext x
      constructor
      · intro hx
        refine Set.mem_iUnion₂.2 ⟨supp (lam T x), hx, fun v hv => ?_⟩
        by_contra hne
        exact hv (mem_supp.2 hne)
      · intro hx
        obtain ⟨A, hAG, hx0⟩ := Set.mem_iUnion₂.1 hx
        refine hGdown A hAG (supp (lam T x)) fun v hv => ?_
        by_contra hvA
        exact (mem_supp.1 hv) (hx0 v hvA)
    rw [hKeq]
    refine isClosed_biUnion_finset fun A _ => ?_
    have hEq : {x : B | ∀ v ∉ A, lam T x v = 0} = ⋂ v ∈ Aᶜ, {x : B | lam T x v = 0} := by
      ext x; simp
    rw [hEq]
    exact isClosed_biInter fun v _ => isClosed_eq ((continuous_apply v).comp (continuous_lam T))
      continuous_const
  have hKcomp : IsCompact K := hKclosed.isCompact
  have hKW : K ⊆ W.val := by
    intro x hx
    obtain ⟨_, Bface, hBF, hsub, s, hsS, hs0⟩ := mem_filter.1 hx
    have hx0 : ∀ v ∉ Bface, lam T x v = 0 := fun v hv => by
      by_contra hne
      exact hv (hsub (mem_supp.2 hne))
    have hdist : dist (lam T0 x) (lam T0 s) ≤ ε := hfine.dist_le x s Bface hBF hx0 hs0
    by_contra hxW
    have hmem : (s, x) ∈ S ×ˢ W.valᶜ := ⟨hsS, hxW⟩
    have hle : δ ≤ dist (lam T0 s) (lam T0 x) := hmin hmem
    rw [dist_comm] at hdist
    linarith
  have hSintK : S ⊆ interior K := by
    let C : Set B := ⋃ A ∈ T.F.filter (fun A => A ∉ G), {x : B | ∀ v ∉ A, lam T x v = 0}
    have hCclosed : IsClosed C := by
      refine isClosed_biUnion_finset fun A _ => ?_
      have hEq : {x : B | ∀ v ∉ A, lam T x v = 0} = ⋂ v ∈ Aᶜ, {x : B | lam T x v = 0} := by
        ext x; simp
      rw [hEq]
      exact isClosed_biInter fun v _ => isClosed_eq ((continuous_apply v).comp (continuous_lam T))
        continuous_const
    have hSC : S ⊆ Cᶜ := by
      intro s hsS hsC
      obtain ⟨A, hA, hs0⟩ := Set.mem_iUnion₂.1 hsC
      obtain ⟨hAF, hAnG⟩ := mem_filter.1 hA
      exact hAnG (mem_filter.2 ⟨hAF, A, hAF, Subset.rfl, s, hsS, hs0⟩)
    have hCK : Cᶜ ⊆ K := by
      intro x hxC
      by_contra hxK
      apply hxC
      refine Set.mem_iUnion₂.2 ⟨supp (lam T x), mem_filter.2 ⟨lam_supp T x, hxK⟩, fun v hv => ?_⟩
      by_contra hne
      exact hv (mem_supp.2 hne)
    exact hSC.trans (interior_maximal hCK hCclosed.isOpen_compl)
  exact ⟨K, hKfp, hKcomp, hSintK, hKW⟩

/-- Every compact smooth manifold satisfies `PolyhedraCofinal`. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B], PolyhedraCofinal B := by
  intro B _ _ _ _ n _ _
  by_cases hB : Nonempty B
  · haveI : Nonempty B := hB
    obtain ⟨N, f, hf_sm, hf_inj, hf_imm⟩ := WhitneyEmbed.proved B n
    obtain ⟨ε, proj, hε, hret, hproj_sm, hproj_min, hproj_orth⟩ :=
      TubularProj.proved B n N f hf_sm hf_inj hf_imm
    exact polyhedraCofinal_of_finitePolyhedron
      (TriangFromTube.proved B n N f ε proj hf_sm hf_inj hf_imm hε hret hproj_sm hproj_min hproj_orth)
  · haveI : IsEmpty B := not_nonempty_iff.1 hB
    exact polyhedraCofinal_of_finitePolyhedron finitePolyhedron_of_isEmpty

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal
