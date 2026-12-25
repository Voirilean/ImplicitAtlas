import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.SurfaceTop.Basic

/-!
# The second homology of an open subset of a Riemann surface

Let `M` be a second countable Riemann surface with finitely many connected components and
`U ⊆ M` open.  Then `H₂(U;ℚ) → H₂(M;ℚ)` is injective, so `H₂(U;ℚ)` is finite dimensional
(Hatcher, *Algebraic Topology*, Theorem 3.26 and Proposition 3.29).

Let `W` be the union of the compact components of `M` contained in `U`.  It is clopen in `M`.
A cycle in `U \ W` meets finitely many components of `U \ W`, none of them compact, so it bounds.
Hence every class of `U` comes from `W`, and `W` includes into `M` as a clopen subset.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set VFC TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.H2Open

open ImplicitAtlas.Impl.Homology.MayerVietoris

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pushforward in homology preserves zero. -/
theorem push_zero (k : ℕ) (f : C(X, Y)) : VFC.push k f 0 = 0 :=
  map_zero ((rationalH k).map (X := TopCat.of X) (Y := TopCat.of Y) f).hom

/-- A map with a left inverse kills no class. -/
theorem eq_zero_of_push_leftInverse (k : ℕ) (f : C(X, Y)) (g : C(Y, X))
    (h : g.comp f = ContinuousMap.id X) {a : HQ k X} (ha : push k f a = 0) : a = 0 := by
  have := congrArg (push k g) ha
  rwa [← push_comp, h, push_id, push_zero] at this

/-- The inclusion of a clopen subset kills no class. -/
theorem eq_zero_of_push_incl_isClopen {W : Set X} (hW : IsClopen W) (k : ℕ) {a : HQ k W}
    (ha : push k (incl W) a = 0) : a = 0 := by
  let V : Fin 2 → Set X := ![W, Wᶜ]
  have hV : ∀ i, IsOpen (V i) := by
    intro i
    fin_cases i
    · exact hW.isOpen
    · exact hW.compl.isOpen
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  have hc : (⋃ i, V i) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    rw [mem_iUnion]
    by_cases h : x ∈ W
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hb := (disjoint_bijective V hV hd hc k).1
  let b : ∀ i, HQ k (V i) := Pi.single 0 (show HQ k (V 0) from a)
  have h0 : b = 0 := by
    apply hb
    change ∑ i, push k (incl (V i)) (b i) = ∑ i, push k (incl (V i)) 0
    have h1 : b 1 = 0 := Pi.single_eq_of_ne (by decide) _
    have h2 : b 0 = (show HQ k (V 0) from a) := Pi.single_eq_same _ _
    simp only [push_zero, Finset.sum_const_zero]
    rw [Fin.sum_univ_two, h1, push_zero, add_zero, h2]
    exact ha
  have h3 : b 0 = (show HQ k (V 0) from a) := Pi.single_eq_same _ _
  rw [h0] at h3
  exact h3.symm

/-- A 2-cycle of an open set all of whose components are non-compact bounds. -/
theorem h2_eq_zero_of_noncompact_components (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (N : Opens M)
    (hN : ∀ x ∈ (N : Set M), ¬ IsCompact (connectedComponentIn (N : Set M) x))
    (c : HQ 2 N) : c = 0 := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  obtain ⟨z, hz, rfl⟩ := cls_surj c
  obtain ⟨t0⟩ := (inferInstance : Nonempty (DeltaQ 2))
  let z' : C(DeltaQ 2, N) →₀ ℚ := z
  let F : Finset M := z'.support.image (fun σ => (σ t0 : M))
  have hFN : ∀ x ∈ F, x ∈ (N : Set M) := by
    intro x hx
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hx
    exact (σ t0).2
  let V : Set M := ⋃ x ∈ F, connectedComponentIn (N : Set M) x
  have hVN : V ⊆ (N : Set M) := iUnion₂_subset fun x _ => connectedComponentIn_subset _ _
  have hVo : IsOpen V := isOpen_biUnion fun x _ => N.2.connectedComponentIn
  let VO : Opens M := ⟨V, hVo⟩
  have hmem : ∀ x ∈ F, x ∈ V := fun x hx =>
    mem_biUnion hx (mem_connectedComponentIn (hFN x hx))
  -- the components of `V`
  have hpre : ∀ x : F, IsPreconnected
      ((Subtype.val : VO → M) ⁻¹' connectedComponentIn (N : Set M) x.1) := by
    intro x
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.1
    have hsub : connectedComponentIn (N : Set M) x.1 ⊆ range (Subtype.val : VO → M) := by
      intro y hy
      exact ⟨⟨y, mem_biUnion x.2 hy⟩, rfl⟩
    exact (image_preimage_eq_of_subset hsub).symm ▸ isPreconnected_connectedComponentIn
  let g : F → ConnectedComponents VO := fun x =>
    ConnectedComponents.mk (⟨x.1, hmem x.1 x.2⟩ : VO)
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, hx, hv⟩ := mem_iUnion₂.1 v.2
    refine ⟨⟨x, hx⟩, ?_⟩
    apply ConnectedComponents.coe_eq_coe'.2
    exact (hpre ⟨x, hx⟩).subset_connectedComponent (x := v) hv
      (show x ∈ connectedComponentIn (N : Set M) x from
        mem_connectedComponentIn (hFN x hx))
  have : Finite (ConnectedComponents VO) := Finite.of_surjective g hg
  have hnc : ∀ d : ConnectedComponents VO,
      ¬ IsCompact ((fun y : VO => (y : ConnectedComponents VO)) ⁻¹' {d}) := by
    intro d hd
    obtain ⟨x, rfl⟩ := hg d
    have e : (fun y : VO => (y : ConnectedComponents VO)) ⁻¹' {g x} =
        connectedComponent (⟨x.1, hmem x.1 x.2⟩ : VO) := connectedComponents_preimage_singleton
    rw [e] at hd
    have himg : (Subtype.val : VO → M) '' connectedComponent (⟨x.1, hmem x.1 x.2⟩ : VO) =
        connectedComponentIn (N : Set M) x.1 := by
      apply Subset.antisymm
      · refine (isPreconnected_connectedComponent.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨_, mem_connectedComponent, rfl⟩ ?_
        rintro _ ⟨y, -, rfl⟩
        exact hVN y.2
      · intro y hy
        refine ⟨⟨y, mem_biUnion x.2 hy⟩, ?_, rfl⟩
        exact (hpre x).subset_connectedComponent (x := ⟨x.1, hmem x.1 x.2⟩)
          (show (⟨x.1, hmem x.1 x.2⟩ : VO) ∈
              (Subtype.val : VO → M) ⁻¹' connectedComponentIn (N : Set M) x.1 from
            mem_connectedComponentIn (hFN _ x.2))
          (show (⟨y, mem_biUnion x.2 hy⟩ : VO) ∈
              (Subtype.val : VO → M) ⁻¹' connectedComponentIn (N : Set M) x.1 from hy)
    exact hN x.1 (hFN _ x.2) (himg ▸ hd.image continuous_subtype_val)
  have hsub : Subsingleton (HQ 2 VO) := by
    obtain ⟨hfd, hr⟩ := ImplicitAtlas.Impl.Homology.SurfaceTop.surface_H2 VO
    have : IsEmpty {d : ConnectedComponents VO //
        IsCompact ((fun y : VO => (y : ConnectedComponents VO)) ⁻¹' {d})} :=
      ⟨fun d => hnc d.1 d.2⟩
    rw [Nat.card_of_isEmpty] at hr
    exact Module.finrank_zero_iff.1 hr
  -- lift the cycle to `V`
  let j : C(VO, N) := ⟨Set.inclusion hVN, continuous_inclusion hVN⟩
  have hinj : Function.Injective (fun τ : C(DeltaQ 2, VO) => j.comp τ) := by
    intro a b hab
    ext t
    exact congrArg (fun f : C(DeltaQ 2, N) => (f t : M)) hab
  have hsupp : (z'.support : Set C(DeltaQ 2, N)) ⊆ range (fun τ : C(DeltaQ 2, VO) => j.comp τ) := by
    intro σ hσ
    have hx : (σ t0 : M) ∈ F := Finset.mem_image_of_mem _ hσ
    have hrange : IsPreconnected (range fun t => (σ t : M)) :=
      isPreconnected_range (continuous_subtype_val.comp σ.continuous)
    have hσV : ∀ t, (σ t : M) ∈ V := fun t =>
      mem_biUnion hx (hrange.subset_connectedComponentIn ⟨t0, rfl⟩
        (by rintro _ ⟨s, rfl⟩; exact (σ s).2) ⟨t, rfl⟩)
    exact ⟨⟨fun t => ⟨(σ t : M), hσV t⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩, by ext t; rfl⟩
  let u : C(DeltaQ 2, VO) →₀ ℚ := Finsupp.comapDomain (fun τ => j.comp τ) z' hinj.injOn
  have e : onChains 2 j u = z := by
    rw [onChains_eq]
    exact Finsupp.mapDomain_comapDomain _ hinj z' hsupp
  have hu : IsCyc 2 (X := VO) u := by
    have hinj1 : Function.Injective (fun τ : C(DeltaQ 1, VO) => j.comp τ) := by
      intro a b hab
      ext t
      exact congrArg (fun f : C(DeltaQ 1, N) => (f t : M)) hab
    have h1 : onChains 1 j ((CQ VO).d 2 1 u) = 0 := by
      rw [← d_onChains, e]
      exact hz
    rw [onChains_eq] at h1
    exact Finsupp.mapDomain_injective hinj1 (h1.trans Finsupp.mapDomain_zero.symm)
  have hcls : cls z hz = push 2 j (cls u hu) := by
    rw [push_cls]
    exact cls_congr e.symm _ _
  rw [hcls, Subsingleton.elim (cls u hu) 0, push_zero]

/-- `H₂(U;ℚ) → H₂(M;ℚ)` is injective for open `U`, and `H₂(U;ℚ)` is finite dimensional. -/
theorem h2_open_injective :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [Finite (ConnectedComponents M)] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (U : Set M),
      IsOpen U →
      Function.Injective (VFC.push 2
          (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥U M)) ∧
        FiniteDimensional ℚ (VFC.HQ 2 ↥U) := by
  intro M _ _ _ _ _ _ U hU
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let W : Set M := {x | connectedComponent x ⊆ U ∧ IsCompact (connectedComponent x)}
  have key : ∀ x y : M, y ∈ connectedComponent x → (x ∈ W ↔ y ∈ W) := by
    intro x y h
    simp only [W, mem_setOf_eq, connectedComponent_eq h]
  have hW : IsClopen W := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      exact ⟨connectedComponent x, fun y hy h => hx ((key x y hy).2 h),
        isOpen_connectedComponent, mem_connectedComponent⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      exact ⟨connectedComponent x, fun y hy => (key x y hy).1 hx,
        isOpen_connectedComponent, mem_connectedComponent⟩
  have hWU : W ⊆ U := fun x hx => hx.1 mem_connectedComponent
  let N : Opens M := ⟨U ∩ Wᶜ, hU.inter hW.compl.isOpen⟩
  have hN : ∀ x ∈ (N : Set M), ¬ IsCompact (connectedComponentIn (N : Set M) x) := by
    intro x hx hc
    have hK : IsClopen (connectedComponentIn (N : Set M) x) :=
      ⟨hc.isClosed, N.2.connectedComponentIn⟩
    have e : connectedComponent x = connectedComponentIn (N : Set M) x :=
      Subset.antisymm (hK.connectedComponent_subset (mem_connectedComponentIn hx))
        (isPreconnected_connectedComponentIn.subset_connectedComponent
          (mem_connectedComponentIn hx))
    refine hx.2 ⟨?_, ?_⟩
    · rw [e]
      exact (connectedComponentIn_subset _ _).trans inter_subset_left
    · rw [e]
      exact hc
  -- split `U` into its part in `W` and the rest
  let A : Set U := Subtype.val ⁻¹' W
  have hA : IsClopen A := hW.preimage continuous_subtype_val
  let V : Fin 2 → Set U := ![A, Aᶜ]
  have hV : ∀ i, IsOpen (V i) := by
    intro i
    fin_cases i
    · exact hA.isOpen
    · exact hA.compl.isOpen
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  have hcov : (⋃ i, V i) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    rw [mem_iUnion]
    by_cases h : x ∈ A
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  let L : HQ 2 U →ₗ[ℚ] HQ 2 M :=
    ((rationalH 2).map (X := TopCat.of U) (Y := TopCat.of M) (incl U)).hom
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨a, rfl⟩ := (disjoint_bijective V hV hd hcov 2).2 c
    have h1 : a 1 = 0 := by
      let e : C(↥(Aᶜ), N) := ⟨fun s => ⟨s.1.1, s.1.2, s.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      let e' : C(N, ↥(Aᶜ)) := ⟨fun n => ⟨⟨n.1, n.2.1⟩, n.2.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      have hb : push 2 e (show HQ 2 ↥(Aᶜ) from a 1) = 0 :=
        h2_eq_zero_of_noncompact_components M N hN _
      exact eq_zero_of_push_leftInverse 2 e e' (by ext x; rfl) hb
    have hsum : (∑ i, push 2 (incl (V i)) (a i)) = push 2 (incl A) (show HQ 2 A from a 0) := by
      rw [Fin.sum_univ_two, h1, push_zero, add_zero]
      rfl
    have h0 : a 0 = 0 := by
      let f : C(A, W) := ⟨fun s => ⟨s.1.1, s.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      let g : C(W, A) := ⟨fun w => ⟨⟨w.1, hWU w.2⟩, w.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      have hW0 : push 2 (incl W) (push 2 f (show HQ 2 A from a 0)) = 0 := by
        rw [← push_comp, show (incl W).comp f = (incl U).comp (incl A) by ext x; rfl,
          push_comp, ← hsum]
        exact hc
      exact eq_zero_of_push_leftInverse 2 f g (by ext x; rfl)
        (eq_zero_of_push_incl_isClopen hW 2 hW0)
    change (∑ i, push 2 (incl (V i)) (a i)) = 0
    rw [hsum, h0]
    exact push_zero _ _
  obtain ⟨hfd, -⟩ := ImplicitAtlas.Impl.Homology.SurfaceTop.surface_H2 M
  exact ⟨hinj, FiniteDimensional.of_injective L hinj⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.H2Open
