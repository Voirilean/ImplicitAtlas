import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stability
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-! Counting special points and Schiffer parameters, including unmarked types.
The finite-fibre count follows GromovBasisLaws.Choice 350–366, 378–442,
and the summation follows Node.Universality.Existence.VectorCohomology.Count 133–149.
Here the bound on the number of nodes is a conclusion. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq β] (t : Finset β) (f : β → Set α)
    (hdisj : Set.PairwiseDisjoint (t : Set β) f) (hfin : ∀ b ∈ t, (f b).Finite) :
    (⋃ b ∈ t, f b).ncard = ∑ b ∈ t, (f b).ncard := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs_fin : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hs_fin]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))


theorem budget {g m : ℕ} (A : MarkedCurve g m) (hg : stableRange g m)
    (hs : IsStable (markedRelation g m) A) [Fintype (ConnectedComponents A.curve.N)] :
    A.curve.numNodes ≤ 3*g+m-3 ∧
    (∑ K : ConnectedComponents A.curve.N,
      (3 * A.curve.componentGenus K + (specialOn A K).ncard - 3)) =
        3*g+m-3-A.curve.numNodes := by
  classical
  -- Count `∑ K, (specialOn A K).ncard = 2 * numNodes + m`.
  have hbr_fin : A.curve.branchPoints.Finite := A.curve.branchPoints_finite
  have hmk_fin : (A.curve.ν ⁻¹' Set.range A.mark).Finite :=
    ChoiceForget.Dense.markPreimage_finite A
  have hdisj : Disjoint A.curve.branchPoints (A.curve.ν ⁻¹' Set.range A.mark) := by
    rw [Set.disjoint_left]
    rintro a ⟨b, hne, hab⟩ ⟨i, hi⟩
    exact A.legal.2 i ⟨a, b, hne, hi.symm, hab.symm.trans hi.symm⟩
  have hbr_card : A.curve.branchPoints.ncard = 2 * A.curve.numNodes := by
    have hpre : A.curve.branchPoints = A.curve.ν ⁻¹' A.curve.nodes := by
      ext a
      constructor
      · rintro ⟨b, hne, hab⟩; exact ⟨a, b, hne, rfl, hab.symm⟩
      · rintro ⟨x, y, hxy, hx, hy⟩
        by_cases hax : a = x
        · exact ⟨y, hax ▸ hxy, hy.symm⟩
        · exact ⟨x, hax, hx.symm⟩
    rw [hpre]
    have hsum := ncard_biUnion_finset (t := A.curve.nodes_finite.toFinset)
      (f := fun c => A.curve.ν ⁻¹' {c})
      (fun c _ d _ hcd => Set.disjoint_left.2 fun a ha hb => hcd (ha.symm.trans hb))
      (fun c _ => A.curve.fibre_finite c)
    have hun : (⋃ c ∈ A.curve.nodes_finite.toFinset, A.curve.ν ⁻¹' {c}) = A.curve.ν ⁻¹' A.curve.nodes := by
      ext a
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h, heq⟩ => heq ▸ h, fun h => ⟨A.curve.ν a, h, rfl⟩⟩
    rw [hun] at hsum
    rw [hsum]
    have h2 : ∀ c ∈ A.curve.nodes_finite.toFinset, (A.curve.ν ⁻¹' {c}).ncard = 2 := fun c hc =>
      A.curve.fibre_ncard_of_mem_nodes (A.curve.nodes_finite.mem_toFinset.mp hc)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    unfold NodalCurve.numNodes
    rw [Set.ncard_eq_toFinset_card A.curve.nodes A.curve.nodes_finite]
  have hmk_card : (A.curve.ν ⁻¹' Set.range A.mark).ncard = m := by
    have hsum := ncard_biUnion_finset (t := (Finset.univ : Finset (Fin m)))
      (f := fun i => A.curve.ν ⁻¹' {A.mark i})
      (fun i _ j _ hij => Set.disjoint_left.2 fun a ha hb =>
        hij (A.legal.1 (ha.symm.trans hb)))
      (fun i _ => A.curve.fibre_finite (A.mark i))
    have hun : (⋃ i ∈ (Finset.univ : Finset (Fin m)), A.curve.ν ⁻¹' {A.mark i}) =
        A.curve.ν ⁻¹' Set.range A.mark := by
      ext a; simp [eq_comm]
    rw [hun] at hsum
    rw [hsum]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (A.curve.ν ⁻¹' {A.mark i}).ncard = 1 :=
      fun i _ => A.mark_fibre_ncard i
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hsp_sum : ∑ K : ConnectedComponents A.curve.N, (specialOn A K).ncard =
      2 * A.curve.numNodes + m := by
    have hsum := ncard_biUnion_finset (t := (Finset.univ : Finset (ConnectedComponents A.curve.N)))
      (f := fun K => specialOn A K)
      (fun K _ L _ hKL => Set.disjoint_left.2 fun a ha hb => hKL (ha.1.symm.trans hb.1))
      (fun K _ => (hbr_fin.union hmk_fin).subset fun a ha => ha.2)
    have hun : (⋃ K ∈ (Finset.univ : Finset (ConnectedComponents A.curve.N)), specialOn A K) =
        A.curve.branchPoints ∪ (A.curve.ν ⁻¹' Set.range A.mark) := by
      ext a
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, specialOn, Set.mem_setOf_eq,
        Set.mem_union, Set.mem_preimage]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ConnectedComponents.mk a, rfl, h⟩⟩
    rw [hun] at hsum
    rw [← hsum, Set.ncard_union_eq hdisj hbr_fin hmk_fin, hbr_card, hmk_card]
  -- Arithmetic genus identity: `∑ (2 * g_K + s_K) = 2 * V + (2 * g + m - 2)`.
  have hgen := A.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at hgen
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hgen
  have h3 : ∀ K, 3 ≤ 3 * A.curve.componentGenus K + (specialOn A K).ncard := fun K => by
    have := condition A hg K (noUnstableRational_of_isStable g m A hs K)
    omega
  have hmain : (∑ K : ConnectedComponents A.curve.N,
      (3 * A.curve.componentGenus K + (specialOn A K).ncard - 3)) +
      3 * Fintype.card (ConnectedComponents A.curve.N) =
      3 * (∑ K : ConnectedComponents A.curve.N, A.curve.componentGenus K) +
        (2 * A.curve.numNodes + m) := by
    rw [← hsp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : 3 * Fintype.card (ConnectedComponents A.curve.N) =
        ∑ _K : ConnectedComponents A.curve.N, 3 := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ => Nat.sub_add_cancel (h3 K)
  have hg' : (∑ K : ConnectedComponents A.curve.N, A.curve.componentGenus K) +
      A.curve.numNodes + 1 = g + Fintype.card (ConnectedComponents A.curve.N) := by
    rw [← Nat.cast_sum] at hgen
    omega
  unfold stableRange at hg
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
