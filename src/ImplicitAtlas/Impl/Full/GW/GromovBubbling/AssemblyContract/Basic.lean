import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Homology
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Stability

/-!
# Gromov compactness assembly: contracting constant unstable branches to a stable map

Given a rigid marked limit curve `S` and a limit map `T : Bubbling.LimitMap S` whose pushforward
fundamental class equals `β`, we contract all constant unstable rational components of
`restrictMarks S.C.val (Fin.castAddEmb S.ℓ)` to obtain a stable map `b : StableMap J β g n`
together with a contraction `p : S.C.val.curve.C → b.domain.curve.C` satisfying
`∀ z, T.u z = b.u (p z)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract

private theorem isClopen_comp' {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (K : ConnectedComponents N) :
    IsClopen {x : N | ConnectedComponents.mk x = K} := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have hEq : {y : N | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y; exact ConnectedComponents.coe_eq_coe'
  rw [hEq]
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let he := chartAt ℂ y
  have hy_src : y ∈ he.source := mem_chart_source ℂ y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 he.open_target (he y) (he.map_source hy_src)
  have hpre_open : IsOpen (he.source ∩ he ⁻¹' Metric.ball (he y) r) :=
    he.continuousOn_toFun.isOpen_inter_preimage he.open_source Metric.isOpen_ball
  have hpre_mem : y ∈ he.source ∩ he ⁻¹' Metric.ball (he y) r :=
    ⟨hy_src, Metric.mem_ball_self hr⟩
  have hpre_eq : he.symm '' Metric.ball (he y) r = he.source ∩ he ⁻¹' Metric.ball (he y) r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨he.map_target (hball hw),
        show he (he.symm w) ∈ Metric.ball (he y) r by rwa [he.right_inv (hball hw)]⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨he z, hzb, he.left_inv hz⟩
  have hconn : IsPreconnected (he.source ∩ he ⁻¹' Metric.ball (he y) r) := by
    rw [← hpre_eq]
    exact (convex_ball (he y) r).isPreconnected.image _ (he.continuousOn_symm.mono hball)
  refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
  exact (hconn.subset_connectedComponent hpre_mem).trans (connectedComponent_eq hy).symm.le

private def fintypeConnectedComponents (N : Type) [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace ℂ N] : Fintype (ConnectedComponents N) := by
  classical
  have hcov : (Set.univ : Set N) ⊆
      ⋃ K : ConnectedComponents N, {x : N | ConnectedComponents.mk x = K} :=
    fun x _ => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
  have ht_ex := isCompact_univ.elim_finite_subcover
    (fun K : ConnectedComponents N => {x : N | ConnectedComponents.mk x = K})
    (fun K => (isClopen_comp' K).isOpen) hcov
  refine ⟨ht_ex.choose, fun K => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.1 (ht_ex.choose_spec (Set.mem_univ x))
  exact hxL ▸ hL

private theorem preimage_mark_finite {g n : ℕ} (A : MarkedCurve g n) :
    (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
  have hsub : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin n, A.curve.ν ⁻¹' {A.mark i} := by
    ext x; simp [eq_comm]
  rw [hsub]
  refine Set.finite_iUnion fun i => Set.Subsingleton.finite fun x hx y hy => ?_
  by_contra hne
  exact A.legal.2 i ⟨x, y, hne, hx, hy⟩

private theorem specialOn_finite {g n : ℕ} (A : MarkedCurve g n)
    (K : ConnectedComponents A.curve.N) : (specialOn A K).Finite := by
  have hsub : specialOn A K ⊆ A.curve.branchPoints ∪ A.curve.ν ⁻¹' Set.range A.mark := by
    rintro x ⟨_, hbr | ⟨i, hi⟩⟩
    · exact Or.inl hbr
    · exact Or.inr ⟨i, hi⟩
  exact (A.curve.branchPoints_finite.union (preimage_mark_finite A)).subset hsub

/-- If a component `K` of a marked curve `B` has no special points, then `K` is the unique
component of `B.curve.N`, `B` has no nodes and `n = 0`, and `g = B.curve.componentGenus K`. -/
private theorem unique_component_of_specialOn_empty {g n : ℕ} (B : MarkedCurve g n)
    (K : ConnectedComponents B.curve.N) (hK : specialOn B K = ∅) :
    (∀ L : ConnectedComponents B.curve.N, L = K) ∧ n = 0 ∧ g = B.curve.componentGenus K := by
  have hno_br : ∀ x : B.curve.N, ConnectedComponents.mk x = K → x ∉ B.curve.branchPoints := by
    intro x hx hbr
    have : x ∈ specialOn B K := ⟨hx, Or.inl hbr⟩
    rw [hK] at this; exact this
  have hno_mk : ∀ (x : B.curve.N) (i : Fin n), ConnectedComponents.mk x = K →
      B.curve.ν x ≠ B.mark i := by
    intro x i hx hi
    have : x ∈ specialOn B K := ⟨hx, Or.inr ⟨i, hi.symm⟩⟩
    rw [hK] at this; exact this
  set E : Set B.curve.N := {x | ConnectedComponents.mk x = K}
  set U : Set B.curve.C := B.curve.ν '' E
  have hpre : B.curve.ν ⁻¹' U = E := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · exfalso
        exact hno_br x hx ⟨y, Ne.symm hyx, hxy⟩
    · intro hy; exact ⟨y, hy, rfl⟩
  have hU_clopen : IsClopen U := by
    refine ⟨?_, ?_⟩
    · rw [← B.curve.isQuotientMap.isClosed_preimage, hpre]
      exact (isClopen_comp' K).isClosed
    · rw [← B.curve.isQuotientMap.isOpen_preimage, hpre]
      exact (isClopen_comp' K).isOpen
  have hU_ne : U.Nonempty := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    exact ⟨B.curve.ν x, x, rfl, rfl⟩
  haveI : ConnectedSpace B.curve.C := B.curve.connected
  have hU_univ : U = Set.univ := hU_clopen.eq_univ hU_ne
  have hE_univ : E = Set.univ := by rw [← hpre, hU_univ, Set.preimage_univ]
  have hall : ∀ L : ConnectedComponents B.curve.N, L = K := by
    intro L
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have hy : y ∈ E := hE_univ ▸ Set.mem_univ y
    exact hy
  have hn0 : n = 0 := by
    by_contra hn
    have hi : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨x, hx⟩ := B.curve.ν_surjective (B.mark ⟨0, hi⟩)
    exact hno_mk x ⟨0, hi⟩ (hall (ConnectedComponents.mk x)) hx
  have hnodes_empty : B.curve.nodes = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, y, hne, hxz, hyz⟩
    exact hno_br x (hall (ConnectedComponents.mk x)) ⟨y, hne, hxz.trans hyz.symm⟩
  have hnumNodes : B.curve.numNodes = 0 := by
    unfold NodalCurve.numNodes
    rw [hnodes_empty, Set.ncard_empty]
  haveI : Unique (ConnectedComponents B.curve.N) := ⟨⟨K⟩, hall⟩
  have hnumComp : B.curve.numComponents = 1 := by
    unfold NodalCurve.numComponents
    exact Nat.card_unique
  have hsum : (∑ᶠ L : ConnectedComponents B.curve.N, (B.curve.componentGenus L : ℤ)) =
      (B.curve.componentGenus K : ℤ) := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
    exact congrArg (fun L => (B.curve.componentGenus L : ℤ)) (hall default)
  have hgenus : (B.curve.arithmeticGenus : ℤ) = (B.curve.componentGenus K : ℤ) := by
    unfold NodalCurve.arithmeticGenus
    rw [hsum, hnumNodes, hnumComp]
    omega
  have hg : g = B.curve.componentGenus K := by
    have h1 := B.genus_eq
    rw [hgenus] at h1
    exact Int.ofNat.inj h1.symm
  exact ⟨hall, hn0, hg⟩

/-- Helper: under `ContractsOne A B p` with section `f` and embedding `j`, `f` preserves
connected components on `Eᶜ`. -/
private theorem contractsOne_f_mapsTo_component {g n : ℕ} {A B : MarkedCurve g n}
    {K : ConnectedComponents A.curve.N}
    {f : A.curve.N → B.curve.N}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f {x | ConnectedComponents.mk x = K}ᶜ)
    {x₁ x₂ : A.curve.N} (hK : ConnectedComponents.mk x₁ ≠ K)
    (heq : ConnectedComponents.mk x₁ = ConnectedComponents.mk x₂) :
    ConnectedComponents.mk (f x₁) = ConnectedComponents.mk (f x₂) := by
  have hsub : connectedComponent x₁ ⊆ {x : A.curve.N | ConnectedComponents.mk x = K}ᶜ := by
    intro z hz
    show ConnectedComponents.mk z ≠ K
    rw [ConnectedComponents.coe_eq_coe'.2 hz]
    exact hK
  have hcont : ContinuousOn f (connectedComponent x₁) :=
    hf.continuousOn.mono hsub
  have hconn : IsPreconnected (f '' connectedComponent x₁) :=
    isPreconnected_connectedComponent.image f hcont
  have hx₂ : x₂ ∈ connectedComponent x₁ := ConnectedComponents.coe_eq_coe'.1 heq.symm
  have hmem : f x₂ ∈ connectedComponent (f x₁) :=
    hconn.subset_connectedComponent ⟨x₁, mem_connectedComponent, rfl⟩ ⟨x₂, hx₂, rfl⟩
  exact (ConnectedComponents.coe_eq_coe'.2 hmem).symm

/-- Case 1 induction: contract all unstable rational components when `u ∘ ν` is component-wise
constant and `stableRange g n` holds. -/
private theorem contract_all_const
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) {β : H₂ X} {g n : ℕ}
    (hg : stableRange g n) :
    ∀ (N : ℕ) (A : MarkedCurve g n),
      Nat.card (ConnectedComponents A.curve.N) = N →
      ∀ (u : A.curve.C → X), Continuous u →
        IsHolomorphicOnNormalization J A.curve.surface A.curve.ν u →
        PushesCurveClass A.curve.surface A.curve.ν u β →
        (∀ x y : A.curve.N, ConnectedComponents.mk x = ConnectedComponents.mk y →
          u (A.curve.ν x) = u (A.curve.ν y)) →
      ∃ (B : MarkedCurve g n) (p : A.curve.C → B.curve.C) (v : B.curve.C → X),
        DM.Contraction A B p ∧
        (∀ z, v (p z) = u z) ∧
        Continuous v ∧
        IsHolomorphicOnNormalization J B.curve.surface B.curve.ν v ∧
        PushesCurveClass B.curve.surface B.curve.ν v β ∧
        (∀ K : ConnectedComponents B.curve.N, ¬ unstableRational B K) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN u hu_cont hu_hol hu_class hconst
    by_cases huns : ∃ K : ConnectedComponents A.curve.N, unstableRational A K
    · obtain ⟨K, hK⟩ := huns
      obtain ⟨A₁, p₁, hp₁, hlt⟩ := contractUnstableComponent g n hg A K hK
      obtain ⟨u₁, hu₁p, hu₁_cont, hu₁_hol, hu₁_class⟩ :=
        contractsOne_descent J hp₁ hu_cont hu_hol hu_class
          (fun _ _ x y hx hy => hconst x y (hx.trans hy.symm))
      have hconst₁ : ∀ x y : A₁.curve.N,
          ConnectedComponents.mk x = ConnectedComponents.mk y →
          u₁ (A₁.curve.ν x) = u₁ (A₁.curve.ν y) := by
        obtain ⟨_, _, _, _, _, f, j, _, hj, hfj, hjf⟩ := hp₁
        intro x y hxy
        have hν : ∀ w : A₁.curve.N, u₁ (A₁.curve.ν w) = u (A.curve.ν (j w)) := by
          intro w
          have h1 := (hjf (j w) (hfj w).1).2
          rw [(hfj w).2] at h1
          rw [h1, hu₁p]
        rw [hν x, hν y]
        apply hconst
        have hjxy := hj.continuous.mapsTo_connectedComponent y
          (ConnectedComponents.coe_eq_coe'.1 hxy)
        exact ConnectedComponents.coe_eq_coe'.2 hjxy
      obtain ⟨B, p₂, v, hp₂, hvp₂, hv_cont, hv_hol, hv_class, hno⟩ :=
        ih _ (hN ▸ hlt) A₁ rfl u₁ hu₁_cont hu₁_hol hu₁_class hconst₁
      exact ⟨B, p₂ ∘ p₁, v, Contraction.step hp₁ hp₂,
        fun z => (hvp₂ (p₁ z)).trans (hu₁p z), hv_cont, hv_hol, hv_class, hno⟩
    · push_neg at huns
      exact ⟨A, id, u, Contraction.iso (MarkedCurve.Iso.refl A), fun _ => rfl,
        hu_cont, hu_hol, hu_class, huns⟩

/-- Case 2 induction: on a curve with `r` extra marks (`stableRange g (n + r)`), where every
extra mark lies on a nonconstant component and every nonconstant component carries `≥ 3`
extra marks, contract all unstable rational components while preserving both invariants. -/
private theorem contract_with_extra_marks
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) {β : H₂ X} {g n r : ℕ}
    (hgr : stableRange g (n + r)) :
    ∀ (N : ℕ) (A : MarkedCurve g (n + r)),
      Nat.card (ConnectedComponents A.curve.N) = N →
      ∀ (u : A.curve.C → X), Continuous u →
        IsHolomorphicOnNormalization J A.curve.surface A.curve.ν u →
        PushesCurveClass A.curve.surface A.curve.ν u β →
        (∀ i : Fin r, ∃ x : A.curve.N,
          A.curve.ν x = A.mark (Fin.natAdd n i) ∧
          ∃ a b : A.curve.N,
            ConnectedComponents.mk a = ConnectedComponents.mk x ∧
            ConnectedComponents.mk b = ConnectedComponents.mk x ∧
            u (A.curve.ν a) ≠ u (A.curve.ν b)) →
        (∀ K : ConnectedComponents A.curve.N,
          (∃ a b : A.curve.N, ConnectedComponents.mk a = K ∧ ConnectedComponents.mk b = K ∧
            u (A.curve.ν a) ≠ u (A.curve.ν b)) →
          ∃ t : Fin 3 ↪ A.curve.N, ∀ m : Fin 3,
            ConnectedComponents.mk (t m) = K ∧
            ∃ i : Fin r, A.curve.ν (t m) = A.mark (Fin.natAdd n i)) →
      ∃ (B : MarkedCurve g (n + r)) (p : A.curve.C → B.curve.C) (v : B.curve.C → X),
        DM.Contraction A B p ∧
        (∀ z, v (p z) = u z) ∧
        Continuous v ∧
        IsHolomorphicOnNormalization J B.curve.surface B.curve.ν v ∧
        PushesCurveClass B.curve.surface B.curve.ν v β ∧
        (∀ K : ConnectedComponents B.curve.N, ¬ unstableRational B K) ∧
        (∀ i : Fin r, ∃ x : B.curve.N,
          B.curve.ν x = B.mark (Fin.natAdd n i) ∧
          ∃ a b : B.curve.N,
            ConnectedComponents.mk a = ConnectedComponents.mk x ∧
            ConnectedComponents.mk b = ConnectedComponents.mk x ∧
            v (B.curve.ν a) ≠ v (B.curve.ν b)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN u hu_cont hu_hol hu_class hI1 hI2
    by_cases huns : ∃ K : ConnectedComponents A.curve.N, unstableRational A K
    · obtain ⟨K₀, hK₀⟩ := huns
      obtain ⟨A₁, p₁, hp₁, hlt⟩ := contractUnstableComponent g (n + r) hgr A K₀ hK₀
      have hconst_of_uns : ∀ K : ConnectedComponents A.curve.N, unstableRational A K →
          ∀ x y : A.curve.N, ConnectedComponents.mk x = K → ConnectedComponents.mk y = K →
            u (A.curve.ν x) = u (A.curve.ν y) := by
        intro K hK x y hx hy
        by_contra hne
        obtain ⟨t, ht⟩ := hI2 K ⟨x, y, hx, hy, hne⟩
        have hsub : Set.range t ⊆ specialOn A K := by
          rintro _ ⟨m, rfl⟩
          obtain ⟨hmk, i, hi⟩ := ht m
          exact ⟨hmk, Or.inr ⟨Fin.natAdd n i, hi.symm⟩⟩
        have h3 : 3 ≤ (specialOn A K).ncard := by
          calc 3 = (Set.range t).ncard := by
                rw [← Set.image_univ, Set.ncard_image_of_injective _ t.injective,
                  Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
            _ ≤ (specialOn A K).ncard := Set.ncard_le_ncard hsub hK.2.1
        have := hK.2.2
        omega
      -- Every component with the same fibre property as hp₁ must be unstableRational
      have hconst_hp₁ : ∀ K : ConnectedComponents A.curve.N,
          (∀ x y : A.curve.C, p₁ x = p₁ y ↔ x = y ∨
            (x ∈ A.curve.ν '' {z | ConnectedComponents.mk z = K} ∧
             y ∈ A.curve.ν '' {z | ConnectedComponents.mk z = K})) →
          ∀ x y : A.curve.N, ConnectedComponents.mk x = K → ConnectedComponents.mk y = K →
            u (A.curve.ν x) = u (A.curve.ν y) := by
        obtain ⟨_, _, Kc, hKc, hfib_c, _⟩ := hp₁
        intro K hfib x y hx hy
        by_cases hKKc : K = Kc
        · exact hconst_of_uns Kc hKc x y (hKKc ▸ hx) (hKKc ▸ hy)
        · -- If K ≠ Kc, then p₁ is injective on A.curve.ν '' {z | mk z = K}? Wait:
          -- Actually if x = y, done; if x ≠ y, then if ν x = ν y, done;
          -- else p₁ (ν x) = p₁ (ν y) by hfib, so by hfib_c both ν x and ν y lie in ν '' E_c!
          by_cases hνeq : A.curve.ν x = A.curve.ν y
          · exact congrArg u hνeq
          · have hp_eq : p₁ (A.curve.ν x) = p₁ (A.curve.ν y) :=
              (hfib _ _).2 (Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)
            rcases (hfib_c _ _).1 hp_eq with heq | ⟨⟨x', hx', hxx'⟩, ⟨y', hy', hyy'⟩⟩
            · exact False.elim (hνeq heq)
            · rw [← hxx', ← hyy']
              exact hconst_of_uns Kc hKc x' y' hx' hy'
      obtain ⟨u₁, hu₁p, hu₁_cont, hu₁_hol, hu₁_class⟩ :=
        contractsOne_descent J hp₁ hu_cont hu_hol hu_class hconst_hp₁
      -- Unpack hp₁ to transport I1 and I2 to A₁
      have ⟨_, hmarks₁, Kc, hKc, _, f, j, hf, hj, hfj, hjf⟩ := hp₁
      have hKc_const : ∀ x y : A.curve.N,
          ConnectedComponents.mk x = Kc → ConnectedComponents.mk y = Kc →
          u (A.curve.ν x) = u (A.curve.ν y) := hconst_of_uns Kc hKc
      have hu₁_ν_f : ∀ x : A.curve.N, ConnectedComponents.mk x ≠ Kc →
          u₁ (A₁.curve.ν (f x)) = u (A.curve.ν x) := by
        intro x hx
        rw [(hjf x hx).2, hu₁p]
      have hu₁_ν_j : ∀ y : A₁.curve.N, u₁ (A₁.curve.ν y) = u (A.curve.ν (j y)) := by
        intro y
        have h1 := (hjf (j y) (hfj y).1).2
        rw [(hfj y).2] at h1
        rw [h1, hu₁p]
      have hI1' : ∀ i : Fin r, ∃ x : A₁.curve.N,
          A₁.curve.ν x = A₁.mark (Fin.natAdd n i) ∧
          ∃ a b : A₁.curve.N,
            ConnectedComponents.mk a = ConnectedComponents.mk x ∧
            ConnectedComponents.mk b = ConnectedComponents.mk x ∧
            u₁ (A₁.curve.ν a) ≠ u₁ (A₁.curve.ν b) := by
        intro i
        obtain ⟨x, hxν, a, b, ha, hb, hab⟩ := hI1 i
        have hxKc : ConnectedComponents.mk x ≠ Kc := by
          intro hEq
          exact hab (hKc_const a b (ha.trans hEq) (hb.trans hEq))
        have haKc : ConnectedComponents.mk a ≠ Kc := ha.symm ▸ hxKc
        have hbKc : ConnectedComponents.mk b ≠ Kc := hb.symm ▸ hxKc
        refine ⟨f x, ?_, f a, f b, ?_, ?_, ?_⟩
        · rw [(hjf x hxKc).2, hxν, hmarks₁]
        · exact contractsOne_f_mapsTo_component hf haKc ha
        · exact contractsOne_f_mapsTo_component hf hbKc hb
        · rw [hu₁_ν_f a haKc, hu₁_ν_f b hbKc]
          exact hab
      have hI2' : ∀ K : ConnectedComponents A₁.curve.N,
          (∃ a b : A₁.curve.N, ConnectedComponents.mk a = K ∧ ConnectedComponents.mk b = K ∧
            u₁ (A₁.curve.ν a) ≠ u₁ (A₁.curve.ν b)) →
          ∃ t : Fin 3 ↪ A₁.curve.N, ∀ m : Fin 3,
            ConnectedComponents.mk (t m) = K ∧
            ∃ i : Fin r, A₁.curve.ν (t m) = A₁.mark (Fin.natAdd n i) := by
        intro K ⟨a, b, ha, hb, hab⟩
        have hja_jb : ConnectedComponents.mk (j a) = ConnectedComponents.mk (j b) := by
          have := hj.continuous.mapsTo_connectedComponent b
            (ConnectedComponents.coe_eq_coe'.1 (ha.trans hb.symm))
          exact ConnectedComponents.coe_eq_coe'.2 this
        have hja_Kc : ConnectedComponents.mk (j a) ≠ Kc := (hfj a).1
        have hne_ja : u (A.curve.ν (j a)) ≠ u (A.curve.ν (j b)) := by
          rwa [← hu₁_ν_j a, ← hu₁_ν_j b]
        obtain ⟨t, ht⟩ := hI2 (ConnectedComponents.mk (j a))
          ⟨j a, j b, rfl, hja_jb.symm, hne_ja⟩
        have htKc : ∀ m : Fin 3, ConnectedComponents.mk (t m) ≠ Kc := fun m =>
          (ht m).1.symm ▸ hja_Kc
        let t₁ : Fin 3 ↪ A₁.curve.N :=
          ⟨fun m => f (t m), fun m₁ m₂ hm => by
            have h1 := congrArg j hm
            rw [(hjf (t m₁) (htKc m₁)).1, (hjf (t m₂) (htKc m₂)).1] at h1
            exact t.injective h1⟩
        refine ⟨t₁, fun m => ?_⟩
        obtain ⟨htm, i, hi⟩ := ht m
        refine ⟨?_, i, ?_⟩
        · have hcomp := contractsOne_f_mapsTo_component hf (htKc m) htm
          rw [(hfj a).2, ha] at hcomp
          exact hcomp
        · show A₁.curve.ν (f (t m)) = A₁.mark (Fin.natAdd n i)
          rw [(hjf (t m) (htKc m)).2, hi, hmarks₁]
      obtain ⟨B, p₂, v, hp₂, hvp₂, hv_cont, hv_hol, hv_class, hno, hI1B⟩ :=
        ih _ (hN ▸ hlt) A₁ rfl u₁ hu₁_cont hu₁_hol hu₁_class hI1' hI2'
      exact ⟨B, p₂ ∘ p₁, v, Contraction.step hp₁ hp₂,
        fun z => (hvp₂ (p₁ z)).trans (hu₁p z), hv_cont, hv_hol, hv_class, hno, hI1B⟩
    · push_neg at huns
      exact ⟨A, id, u, Contraction.iso (MarkedCurve.Iso.refl A), fun _ => rfl,
        hu_cont, hu_hol, hu_class, huns, hI1⟩

/-- From an infinite set `s`, extract an embedding `Fin 3 ↪ α` landing in `s`. -/
private theorem exists_fin3_emb_of_infinite {α : Type*} {s : Set α} (hs : s.Infinite) :
    ∃ t : Fin 3 ↪ α, ∀ m : Fin 3, t m ∈ s := by
  obtain ⟨x₀, hx₀⟩ := hs.nonempty
  obtain ⟨x₁, hx₁, hx₁₀⟩ := (hs.diff (Set.finite_singleton x₀)).nonempty
  obtain ⟨x₂, hx₂, hx₂_not⟩ := (hs.diff (Set.finite_singleton x₀ |>.union
    (Set.finite_singleton x₁))).nonempty
  have hx₀₁ : x₀ ≠ x₁ := fun h => hx₁₀ (h ▸ Set.mem_singleton x₀)
  have hx₀₂ : x₀ ≠ x₂ := fun h => hx₂_not (Or.inl (h ▸ Set.mem_singleton x₀))
  have hx₁₂ : x₁ ≠ x₂ := fun h => hx₂_not (Or.inr (h ▸ Set.mem_singleton x₁))
  refine ⟨⟨![x₀, x₁, x₂], fun a b hab => ?_⟩, fun m => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact absurd hab hx₀₁
    · exact absurd hab hx₀₂
    · exact absurd hab.symm hx₀₁
    · exact absurd hab hx₁₂
    · exact absurd hab.symm hx₀₂
    · exact absurd hab.symm hx₁₂
  · fin_cases m
    · exact hx₀
    · exact hx₁
    · exact hx₂

/-- Main theorem matching `src/Targets/XT3_GROMOV_WITTEN_COMPACT_BUBBLE_ASSEMBLY_CONTRACT.lean`. -/
theorem Basic.proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → ∀ T : Bubbling.LimitMap S,
        PushesCurveClass S.C.val.curve.surface S.C.val.curve.ν T.u β →
        ∃ (b : StableMap J β g n) (p : S.C.val.curve.C → b.domain.curve.C),
          DM.Contraction
            (ImplicitAtlas.Impl.Full.GW.GromovSeparated.restrictMarks S.C.val (Fin.castAddEmb S.ℓ))
            b.domain p ∧
          ∀ z, T.u z = b.u (p z) := by
  classical
  intro E X _ _ _ _ M D _ _ J β g n _ _ a S _ T hclass
  let A₀ : MarkedCurve g n := restrictMarks S.C.val (Fin.castAddEmb S.ℓ)
  by_cases hnc : ∃ x y : S.C.val.curve.N,
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧
      T.u (S.C.val.curve.ν x) ≠ T.u (S.C.val.curve.ν y)
  · -- Case 2: `T.u ∘ ν` is nonconstant on at least one component of `S.C.val.curve.N`.
    letI : Fintype (ConnectedComponents A₀.curve.N) := fintypeConnectedComponents A₀.curve.N
    let isNC : ConnectedComponents A₀.curve.N → Prop := fun K =>
      ∃ x y : A₀.curve.N, ConnectedComponents.mk x = K ∧ ConnectedComponents.mk y = K ∧
        T.u (A₀.curve.ν x) ≠ T.u (A₀.curve.ν y)
    let F : Finset (ConnectedComponents A₀.curve.N) := Finset.univ.filter isNC
    have hF_ne : F.Nonempty := by
      obtain ⟨x₀, y₀, hxy, hne⟩ := hnc
      exact ⟨ConnectedComponents.mk x₀, Finset.mem_filter.2
        ⟨Finset.mem_univ _, x₀, y₀, rfl, hxy.symm, hne⟩⟩
    set r : ℕ := F.card * 3 with hr_def
    have hr_pos : 0 < r := by
      have : 0 < F.card := Finset.card_pos.2 hF_ne
      omega
    have hgr : stableRange g (n + r) := by
      unfold stableRange
      have : 1 ≤ F.card := Finset.card_pos.2 hF_ne
      omega
    let bad : Set A₀.curve.N := A₀.curve.branchPoints ∪ A₀.curve.ν ⁻¹' Set.range A₀.mark
    have hbad_fin : bad.Finite :=
      A₀.curve.branchPoints_finite.union (preimage_mark_finite A₀)
    have hpick : ∀ K : ConnectedComponents A₀.curve.N,
        ∃ t : Fin 3 ↪ A₀.curve.N, ∀ m : Fin 3,
          ConnectedComponents.mk (t m) = K ∧ t m ∉ bad := by
      intro K
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      have hinf : ({y : A₀.curve.N | ConnectedComponents.mk y = ConnectedComponents.mk x} \ bad).Infinite := by
        have hEq : {y : A₀.curve.N | ConnectedComponents.mk y = ConnectedComponents.mk x} =
            connectedComponent x := by
          ext y; exact ConnectedComponents.coe_eq_coe'
        rw [hEq]
        exact (infinite_connectedComponent A₀.curve.N x).diff hbad_fin
      obtain ⟨t, ht⟩ := exists_fin3_emb_of_infinite hinf
      exact ⟨t, fun m => ⟨(ht m).1, (ht m).2⟩⟩
    choose pt hpt_comp hpt_good using hpick
    let eFin : Fin F.card ≃ ↥F := (F.equivFin).symm
    let eProd : Fin r ≃ Fin F.card × Fin 3 := finProdFinEquiv.symm
    let extra : Fin r → A₀.curve.N := fun i => pt (eFin (eProd i).1).1 (eProd i).2
    have hextra_good : ∀ i : Fin r, extra i ∉ bad := fun i => hpt_good _ _
    have hextra_comp : ∀ i : Fin r,
        ConnectedComponents.mk (extra i) = (eFin (eProd i).1).1 := fun i => hpt_comp _ _
    have hextra_inj : Function.Injective extra := by
      intro i₁ i₂ heq
      have hc : (eFin (eProd i₁).1).1 = (eFin (eProd i₂).1).1 := by
        rw [← hextra_comp i₁, ← hextra_comp i₂, heq]
      have h1 : (eProd i₁).1 = (eProd i₂).1 := eFin.injective (Subtype.ext hc)
      have h2 : (eProd i₁).2 = (eProd i₂).2 := by
        dsimp only [extra] at heq
        rw [h1] at heq
        exact (pt (eFin (eProd i₂).1).1).injective heq
      exact eProd.injective (Prod.ext h1 h2)
    have hextra_ν_inj : Function.Injective (A₀.curve.ν ∘ extra) := by
      intro i₁ i₂ heq
      apply hextra_inj
      by_contra hne
      exact (hextra_good i₁) (Or.inl ⟨extra i₂, hne, heq⟩)
    let mark_ext : Fin (n + r) → A₀.curve.C := Fin.addCases A₀.mark (A₀.curve.ν ∘ extra)
    have hlegal_ext : legalMarks A₀.curve.ν mark_ext := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂
        refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) i₁
        · refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) i₂
          · intro heq
            simp only [mark_ext, Fin.addCases_left] at heq
            exact congrArg (Fin.castAdd r) (A₀.legal.1 heq)
          · intro heq
            exfalso
            simp only [mark_ext, Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at heq
            exact (hextra_good b₂) (Or.inr ⟨a₁, heq⟩)
        · refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) i₂
          · intro heq
            exfalso
            simp only [mark_ext, Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at heq
            exact (hextra_good b₁) (Or.inr ⟨a₂, heq.symm⟩)
          · intro heq
            simp only [mark_ext, Fin.addCases_right] at heq
            exact congrArg (Fin.natAdd n) (hextra_ν_inj heq)
      · intro i
        refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) i
        · simp only [mark_ext, Fin.addCases_left]
          exact A₀.legal.2 a₁
        · simp only [mark_ext, Fin.addCases_right, Function.comp_apply]
          rintro ⟨x, y, hne, hxv, hyv⟩
          by_cases hx : x = extra b₁
          · exact (hextra_good b₁) (Or.inl ⟨y, hx ▸ hne, hx ▸ hxv.trans hyv.symm⟩)
          · exact (hextra_good b₁) (Or.inl ⟨x, Ne.symm hx, hxv.symm⟩)
    let A_ext : MarkedCurve g (n + r) := ⟨A₀.curve, mark_ext, hlegal_ext, A₀.genus_eq⟩
    have hI1_init : ∀ i : Fin r, ∃ x : A_ext.curve.N,
        A_ext.curve.ν x = A_ext.mark (Fin.natAdd n i) ∧
        ∃ a b : A_ext.curve.N,
          ConnectedComponents.mk a = ConnectedComponents.mk x ∧
          ConnectedComponents.mk b = ConnectedComponents.mk x ∧
          T.u (A_ext.curve.ν a) ≠ T.u (A_ext.curve.ν b) := by
      intro i
      refine ⟨extra i, ?_, ?_⟩
      · simp [A_ext, mark_ext, Fin.addCases_right]
      · have hmem : (eFin (eProd i).1).1 ∈ F := (eFin (eProd i).1).2
        obtain ⟨a, b, ha, hb, hab⟩ := (Finset.mem_filter.1 hmem).2
        exact ⟨a, b, ha.trans (hextra_comp i).symm, hb.trans (hextra_comp i).symm, hab⟩
    have hI2_init : ∀ K : ConnectedComponents A_ext.curve.N,
        (∃ a b : A_ext.curve.N, ConnectedComponents.mk a = K ∧ ConnectedComponents.mk b = K ∧
          T.u (A_ext.curve.ν a) ≠ T.u (A_ext.curve.ν b)) →
        ∃ t : Fin 3 ↪ A_ext.curve.N, ∀ m : Fin 3,
          ConnectedComponents.mk (t m) = K ∧
          ∃ i : Fin r, A_ext.curve.ν (t m) = A_ext.mark (Fin.natAdd n i) := by
      intro K hKnc
      have hKF : K ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hKnc⟩
      refine ⟨pt K, fun m => ⟨hpt_comp K m, ?_⟩⟩
      let j₀ : Fin F.card := eFin.symm ⟨K, hKF⟩
      let i₀ : Fin r := eProd.symm (j₀, m)
      refine ⟨i₀, ?_⟩
      change A₀.curve.ν (pt K m) = mark_ext (Fin.natAdd n i₀)
      simp only [mark_ext, Fin.addCases_right, Function.comp_apply, extra, i₀,
        Equiv.apply_symm_apply, j₀]
    obtain ⟨B_ext, p, v, hp, hvp, hv_cont, hv_hol, hv_class, hno_uns, hI1B⟩ :=
      contract_with_extra_marks J hgr (Nat.card (ConnectedComponents A_ext.curve.N))
        A_ext rfl T.u T.cont T.hol hclass hI1_init hI2_init
    let B : MarkedCurve g n := restrictMarks B_ext (Fin.castAddEmb r)
    have hstab : mapStable B.curve.analyticAut B.mark v := by
      refine mapStable_of_noConst_hol J B hv_hol fun K hK => ?_
      by_contra hconstK
      push_neg at hconstK
      -- Show `specialOn B_ext K = specialOn B K`
      have hsp_eq : specialOn B_ext K = specialOn B K := by
        ext x
        constructor
        · rintro ⟨hxK, hbr | ⟨k, hk⟩⟩
          · exact ⟨hxK, Or.inl hbr⟩
          · by_cases hkn : k.val < n
            · refine ⟨hxK, Or.inr ⟨⟨k.val, hkn⟩, ?_⟩⟩
              have hk_eq : Fin.castAddEmb r ⟨k.val, hkn⟩ = k := Fin.ext rfl
              show B_ext.mark (Fin.castAddEmb r ⟨k.val, hkn⟩) = B.curve.ν x
              rw [hk_eq]; exact hk
            · exfalso
              have hge : n ≤ k.val := Nat.le_of_not_lt hkn
              let i : Fin r := ⟨k.val - n, by omega⟩
              have hk_eq : Fin.natAdd n i = k := Fin.ext (by simp [i]; omega)
              obtain ⟨x', hx'ν, a, b, ha, hb, hab⟩ := hI1B i
              rw [hk_eq] at hx'ν
              have hxx' : x = x' := by
                by_contra hne
                exact B_ext.legal.2 k ⟨x, x', hne, hk.symm, hx'ν⟩
              rw [← hxx'] at ha hb
              exact hab (hconstK a b (ha.trans hxK) (hb.trans hxK))
        · rintro ⟨hxK, hbr | ⟨i, hi⟩⟩
          · exact ⟨hxK, Or.inl hbr⟩
          · exact ⟨hxK, Or.inr ⟨Fin.castAddEmb r i, hi⟩⟩
      have hgenus_cases : B.curve.componentGenus K = 0 ∨ B.curve.componentGenus K = 1 := by omega
      rcases hgenus_cases with hg0 | hg1
      · have huns : unstableRational B_ext K := by
          refine ⟨hg0, specialOn_finite B_ext K, ?_⟩
          rw [hsp_eq]; omega
        exact hno_uns K huns
      · have hcard0 : (specialOn B K).ncard = 0 := by omega
        have hempty : specialOn B K = ∅ :=
          (Set.ncard_eq_zero (specialOn_finite B K)).1 hcard0
        obtain ⟨hall, _, _⟩ := unique_component_of_specialOn_empty B K hempty
        obtain ⟨x', _, a, b, _, _, hab⟩ := hI1B ⟨0, hr_pos⟩
        exact hab (hconstK a b (hall (ConnectedComponents.mk a)) (hall (ConnectedComponents.mk b)))
    let b : StableMap J β g n :=
      { domain := B
        u := v
        hol := hv_hol
        represents := hv_class
        stable := hstab }
    have hmarks_eq : ∀ i : Fin n, A₀.mark i = (restrictMarks A_ext (Fin.castAddEmb r)).mark i := by
      intro i
      change A₀.mark i = Fin.addCases (motive := fun _ => A₀.curve.C) A₀.mark (A₀.curve.ν ∘ extra) (Fin.castAdd r i)
      simp [Fin.addCases_left]
    let e₀ : MarkedCurve.Iso A₀ (restrictMarks A_ext (Fin.castAddEmb r)) :=
      identIso (X := A₀) (restrictMarks A_ext (Fin.castAddEmb r)).legal hmarks_eq
    have hp_contr : DM.Contraction A₀ b.domain (p ∘ e₀.hom) :=
      contraction_comp_iso e₀ (contraction_restrict hp (Fin.castAddEmb r))
    exact ⟨b, p ∘ e₀.hom, hp_contr, fun z => (hvp z).symm⟩
  · -- Case 1: `T.u ∘ ν` is constant on every component of `S.C.val.curve.N`.
    push_neg at hnc
    -- Use `T.visible` to deduce that some `(a (S.idx (T.ψ k))).u ∘ ν` is component-wise constant.
    obtain ⟨k, hk⟩ := (T.visible 1 one_pos).exists
    have hconst_k : ∀ x y : (a (S.idx (T.ψ k))).domain.curve.N,
        ConnectedComponents.mk x = ConnectedComponents.mk y →
        (a (S.idx (T.ψ k))).u ((a (S.idx (T.ψ k))).domain.curve.ν x) =
          (a (S.idx (T.ψ k))).u ((a (S.idx (T.ψ k))).domain.curve.ν y) := by
      intro x y hxy
      by_contra hne
      set Ak : Set (a (S.idx (T.ψ k))).domain.curve.N :=
        {z | ConnectedComponents.mk z = ConnectedComponents.mk x}
      have hAk_clopen : IsClopen Ak := isClopen_comp' (ConnectedComponents.mk x)
      have hAk_conn : IsConnected Ak := by
        have hEq : Ak = connectedComponent x := by
          ext z; exact ConnectedComponents.coe_eq_coe'
        rw [hEq]
        exact isConnected_connectedComponent
      obtain ⟨Bk, _, hBk_conn, ⟨x', hx', y', hy', hne'⟩, _⟩ :=
        hk Ak hAk_clopen hAk_conn ⟨x, rfl, y, hxy.symm, hne⟩
      have hxy' : ConnectedComponents.mk x' = ConnectedComponents.mk y' := by
        have hy_mem : y' ∈ connectedComponent x' :=
          hBk_conn.isPreconnected.subset_connectedComponent hx' hy'
        exact (ConnectedComponents.coe_eq_coe'.2 hy_mem).symm
      exact hne' (hnc x' y' hxy')
    have hg : stableRange g n := stableRange_of_const_stableMap (a (S.idx (T.ψ k))) hconst_k
    obtain ⟨B, p, v, hp, hvp, hv_cont, hv_hol, hv_class, hno_uns⟩ :=
      contract_all_const J hg (Nat.card (ConnectedComponents A₀.curve.N))
        A₀ rfl T.u T.cont T.hol hclass hnc
    have hstab : mapStable B.curve.analyticAut B.mark v := by
      refine mapStable_of_noConst_hol J B hv_hol fun K hK => ?_
      exfalso
      have hgenus_cases : B.curve.componentGenus K = 0 ∨ B.curve.componentGenus K = 1 := by omega
      rcases hgenus_cases with hg0 | hg1
      · exact hno_uns K ⟨hg0, specialOn_finite B K, by omega⟩
      · have hcard0 : (specialOn B K).ncard = 0 := by omega
        have hempty : specialOn B K = ∅ :=
          (Set.ncard_eq_zero (specialOn_finite B K)).1 hcard0
        obtain ⟨_, hn0, hg_eq⟩ := unique_component_of_specialOn_empty B K hempty
        unfold stableRange at hg
        omega
    let b : StableMap J β g n :=
      { domain := B
        u := v
        hol := hv_hol
        represents := hv_class
        stable := hstab }
    exact ⟨b, p, hp, fun z => (hvp z).symm⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract
end
