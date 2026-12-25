import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
The dimension budget of the stable branches of a nodal stable curve: every branch of the
normalization is stable for its special points, and the branch dimensions add up to
`3g - 3 + n - δ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

theorem nodal_component_budget :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n),
    A.val.curve.numNodes ≤ 3*g+n-3 →
    ∀ (s : Fin (n+2*A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ [Fintype (ConnectedComponents A.val.curve.N)],
        (∀ K : ConnectedComponents A.val.curve.N,
          stableRange (A.val.curve.componentGenus K) (specialOn A.val K).ncard) ∧
        (∑ K : ConnectedComponents A.val.curve.N,
          (3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3)) =
          3*g+n-3-A.val.curve.numNodes := by
  intro g n hg A hδ s hs hr _
  classical
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  have hfin : ∀ K, (specialOn A.val K).Finite := fun K => (finite_range s).subset fun x hx => by
    rw [hr]
    rcases hx.2 with h | h
    exacts [Or.inr h, Or.inl h]
  have hgenus := A.val.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at hgenus
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hgenus
  have hst : ∀ K : ConnectedComponents A.val.curve.N,
      stableRange (A.val.curve.componentGenus K) (specialOn A.val K).ncard := by
    intro K
    unfold stableRange
    by_cases h0 : A.val.curve.componentGenus K = 0
    · have := ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable g n
        A.val A.property K
      unfold unstableRational at this
      have h2 : ¬ (specialOn A.val K).ncard ≤ 2 := fun h => this ⟨h0, hfin K, h⟩
      omega
    by_cases h1 : A.val.curve.componentGenus K = 1
    swap
    · omega
    have hm : (specialOn A.val K).ncard ≠ 0 := by
      intro hm
      have hempty : specialOn A.val K = ∅ := (ncard_eq_zero (hfin K)).1 hm
      set E : Set A.val.curve.N := ConnectedComponents.mk ⁻¹' {K} with hE
      have hmem : ∀ x ∈ E, x ∉ A.val.curve.branchPoints ∧ A.val.curve.ν x ∉ range A.val.mark := by
        intro x hx
        have hx' : x ∉ specialOn A.val K := by rw [hempty]; exact not_mem_empty x
        exact ⟨fun h => hx' ⟨hx, Or.inl h⟩, fun h => hx' ⟨hx, Or.inr h⟩⟩
      have hsat : A.val.curve.ν ⁻¹' (A.val.curve.ν '' E) = E := by
        refine Subset.antisymm (fun y hy => ?_) (subset_preimage_image _ _)
        obtain ⟨x, hx, hxy⟩ := hy
        by_cases h : x = y
        · exact h ▸ hx
        · exact absurd ⟨y, h, hxy⟩ (hmem x hx).1
      have hEc : IsClopen E := (isClopen_discrete {K}).preimage ConnectedComponents.continuous_coe
      have hEne : E.Nonempty := by
        obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
        exact ⟨x, hx⟩
      have himg : IsClopen (A.val.curve.ν '' E) := by
        refine ⟨?_, ?_⟩
        · rw [← A.val.curve.isQuotientMap.isClosed_preimage, hsat]
          exact hEc.1
        · rw [← A.val.curve.isQuotientMap.isOpen_preimage, hsat]
          exact hEc.2
      haveI := A.val.curve.connected
      have huniv : A.val.curve.ν '' E = univ := himg.eq_univ (hEne.image _)
      have hall : ∀ y : A.val.curve.N, y ∈ E := fun y => by
        rw [← hsat, huniv]
        exact mem_univ _
      have hsub : ∀ K' : ConnectedComponents A.val.curve.N, K' = K := fun K' => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K'
        exact hall y
      haveI : Subsingleton (ConnectedComponents A.val.curve.N) :=
        ⟨fun a b => (hsub a).trans (hsub b).symm⟩
      have hn : n = 0 := by
        by_contra hn
        obtain ⟨x, hx⟩ := A.val.curve.ν_surjective (A.val.mark ⟨0, Nat.pos_of_ne_zero hn⟩)
        exact (hmem x (hall x)).2 ⟨_, hx.symm⟩
      have hnodes : A.val.curve.numNodes = 0 := by
        unfold NodalCurve.numNodes
        have : A.val.curve.nodes = ∅ := by
          refine eq_empty_of_forall_not_mem fun c hc => ?_
          obtain ⟨a, b, hab, ha, hb⟩ := hc
          exact (hmem a (hall a)).1 ⟨b, hab, ha.trans hb.symm⟩
        rw [this]
        exact ncard_empty _
      rw [Fintype.sum_subsingleton _ K, h1, hnodes] at hgenus
      have hcard : Fintype.card (ConnectedComponents A.val.curve.N) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨K, hsub⟩
      rw [hcard] at hgenus
      unfold stableRange at hg
      omega
    omega
  refine ⟨hst, ?_⟩
  have hsum : ∑ K : ConnectedComponents A.val.curve.N, (specialOn A.val K).ncard =
      n + 2 * A.val.curve.numNodes := by
    have hU : (Finset.univ.biUnion fun K => (hfin K).toFinset) = (finite_range s).toFinset := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finite.mem_toFinset, hr]
      constructor
      · rintro ⟨K, -, h | h⟩
        exacts [Or.inr h, Or.inl h]
      · intro h
        refine ⟨ConnectedComponents.mk x, rfl, ?_⟩
        rcases h with h | h
        exacts [Or.inr h, Or.inl h]
    have hcard := congrArg Finset.card hU
    rw [Finset.card_biUnion] at hcard
    swap
    · intro K _ L _ hKL
      refine Finset.disjoint_left.2 fun x hx hy => hKL ?_
      rw [Finite.mem_toFinset] at hx hy
      exact hx.1.symm.trans hy.1
    simp only [← ncard_eq_toFinset_card _ (hfin _)] at hcard
    rw [hcard, ← ncard_eq_toFinset_card _ (finite_range s), ← Set.Nat.card_coe_set_eq, Nat.card_range_of_injective hs,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 : ∀ K : ConnectedComponents A.val.curve.N,
      3 ≤ 3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard := fun K => by
    have := hst K
    unfold stableRange at this
    omega
  have hmain : (∑ K : ConnectedComponents A.val.curve.N,
      (3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3)) +
      3 * Fintype.card (ConnectedComponents A.val.curve.N) =
      3 * (∑ K : ConnectedComponents A.val.curve.N, A.val.curve.componentGenus K) +
        (n + 2 * A.val.curve.numNodes) := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : 3 * Fintype.card (ConnectedComponents A.val.curve.N) =
        ∑ _K : ConnectedComponents A.val.curve.N, 3 := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ => Nat.sub_add_cancel (h3 K)
  have hg' : (∑ K : ConnectedComponents A.val.curve.N, A.val.curve.componentGenus K) +
      A.val.curve.numNodes + 1 = g + Fintype.card (ConnectedComponents A.val.curve.N) := by
    rw [← Nat.cast_sum] at hgenus
    omega
  unfold stableRange at hg
  omega

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
