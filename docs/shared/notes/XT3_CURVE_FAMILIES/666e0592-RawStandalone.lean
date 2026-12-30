import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Points.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.WellDefined
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Rigid.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic
import ImplicitAtlas.Specs.Full.GW.StableMaps
import Mathlib

/-! Self-contained scratch check for the raw chart and fibrewise metric constructions.
No dependency on unfinished CurveFamilies modules. -/

/-! Pardon, Definition 9.1.1. Extension of the component argument in
GW.GromovBubbling.Marks.Stability (lines 104–143, 202–230, 246–312,
357–396) to stable types with no markings. A component with no special
point is necessarily the entire smooth curve. Its genus is at least two,
so finite_fixing applies also to the empty special set. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
variable {g m : ℕ} (A : MarkedCurve g m)

theorem unmarked_whole (K : ConnectedComponents A.curve.N)
    (hne : specialOn A K = ∅) : E A K = univ := by
  have hbranch : ∀ x ∈ E A K, x ∉ A.curve.branchPoints := by
    intro x hx hb
    exact Set.eq_empty_iff_forall_not_mem.mp hne x ⟨hx, Or.inl hb⟩
  have hpre : A.curve.ν ⁻¹' (A.curve.ν '' E A K) = E A K := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      by_contra hx
      exact hbranch y hy ⟨x, fun h => hx (h ▸ hy), hyx⟩
    · exact fun hx => ⟨x, hx, rfl⟩
  have hopen : IsOpen (A.curve.ν '' E A K) := by
    exact (Topology.IsQuotientMap.isOpen_preimage A.curve.isQuotientMap).mp
      (by rw [hpre]; exact (isClopen_E A K).2)
  have hclosed : IsClosed (A.curve.ν '' E A K) := by
    haveI := A.curve.t2Space_C
    exact ((isClopen_E A K).1.isCompact.image A.curve.isQuotientMap.continuous).isClosed
  haveI := A.curve.connected
  have himguniv : A.curve.ν '' E A K = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ((E_nonempty A K).image A.curve.ν)
  rw [himguniv, preimage_univ] at hpre
  exact hpre.symm

theorem condition (hm : stableRange g m) (K : ConnectedComponents A.curve.N)
    (h : ¬ unstableRational A K) :
    2 < 2 * A.curve.componentGenus K + (specialOn A K).ncard := by
  classical
  have hfin := specialOn_finite A K
  by_cases hne : (specialOn A K).Nonempty
  · have hpos := (Set.ncard_pos hfin).mpr hne
    have h0 : A.curve.componentGenus K = 0 → ¬ (specialOn A K).ncard ≤ 2 :=
      fun hK hle => h ⟨hK, hfin, hle⟩
    omega
  have hm0 : m = 0 := by
    by_contra hpos
    exact hne (specialOn_nonempty_of_pos A (by omega) K)
  have hE := unmarked_whole A K (Set.not_nonempty_iff_eq_empty.mp hne)
  have hall : ∀ x : A.curve.N, ConnectedComponents.mk x = K := by
    intro x
    change x ∈ E A K
    rw [hE]
    exact mem_univ x
  haveI : Unique (ConnectedComponents A.curve.N) :=
    ⟨⟨K⟩, fun L => by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L; exact hall x⟩
  have hnodes : A.curve.nodes = ∅ := by
    refine Set.eq_empty_iff_forall_not_mem.mpr ?_
    rintro c ⟨x, y, hxy, hx, hy⟩
    exact hne ⟨x, hall x, Or.inl ⟨y, hxy, hx.trans hy.symm⟩⟩
  have hgen := A.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents NodalCurve.numNodes at hgen
  rw [hnodes, Set.ncard_empty, finsum_eq_sum_of_fintype, Fintype.sum_unique,
    Nat.card_eq_fintype_card, Fintype.card_unique] at hgen
  rw [Subsingleton.elim (default : ConnectedComponents A.curve.N) K] at hgen
  unfold stableRange at hm
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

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
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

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

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! Schiffer points for stable normalization components with arbitrary special
sets. Chart restriction follows Node.Universality.Existence.VectorCohomology.Local
28–50. The poles are numbered by the sum of the component dimensions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

/-- Charts and chart change factors of an open submanifold agree with the ambient ones. -/
private lemma chart_restrict {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (W : TopologicalSpace.Opens N) (p : W) :
    chartAt ℂ p p = chartAt ℂ p.val p.val ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p),
        ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z ∧
          chartFactor W p z = chartFactor N p.val z := by
  refine ⟨rfl, ?_⟩
  have hW : Nonempty W := ⟨p⟩
  have hsymm : EqOn (chartAt ℂ p.val).symm (Subtype.val ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p).target :=
    (chartAt ℂ p.val).subtypeRestr_symm_eqOn hW
  have ht : (chartAt ℂ p).target ∈ 𝓝 (chartAt ℂ p p) :=
    (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
  filter_upwards [ht] with z hz
  have h1 : ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z := (hsymm hz).symm
  refine ⟨h1, ?_⟩
  unfold chartFactor
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with w hw
  have h2 : ((chartAt ℂ p).symm w).val = (chartAt ℂ p.val).symm w := (hsymm hw).symm
  rw [← h1, ← h2]
  rfl


theorem schiffer (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n) :
    A.val.curve.numNodes ≤ 3*g+n-3 ∧
    ∃ p : Fin (3*g+n-3 - A.val.curve.numNodes) → A.val.curve.N, Function.Injective p ∧
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) ∧
      (∀ i, p i ∉ A.val.curve.branchPoints) ∧
      ∀ (w : Fin (3*g+n-3 - A.val.curve.numNodes) → ℂ) (η : A.val.curve.N → ℂ),
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
        (∀ᶠ z in 𝓝 (chartAt ℂ x x),
          η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
        ((x ∈ A.val.curve.branchPoints ∨ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j) →
          h (chartAt ℂ x x) = 0)) →
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
          η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
          w i / (z - chartAt ℂ (p i) (p i)) + h z) → w = 0 := by
  classical
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents A.val.curve.N) := finite_connectedComponents A.val.curve.N
  letI : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
  let m := fun K => 3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3
  let W := compOpen A.val
  let S := fun K => (specialSet_finite A.val K).toFinset
  have step : ∀ K, ∃ p : Fin (m K) → W K, Function.Injective p ∧
      (∀ i, p i ∉ S K) ∧
      ∀ (v : Fin (m K) → ℂ) (ξ : W K → ℂ),
        (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
          (∀ᶠ z in 𝓝 (chartAt ℂ x x), ξ ((chartAt ℂ x).symm z) / chartFactor (W K) x z = h z) ∧
          (x ∈ S K → h (chartAt ℂ x x) = 0)) →
        (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
            ξ ((chartAt ℂ (p i)).symm z) / chartFactor (W K) (p i) z =
              v i / (z - chartAt ℂ (p i) (p i)) + h z) →
        v = 0 := by
    intro K
    haveI : CompactSpace (W K) := compOpen_compactSpace A.val K
    haveI : ConnectedSpace (W K) := compOpen_connectedSpace A.val K
    have hcard : (S K).card = (specialOn A.val K).ncard := by
      rw [← specialSet_ncard A.val K]
      exact (Set.ncard_eq_toFinset_card _ (specialSet_finite A.val K)).symm
    have hgen : Module.finrank ℂ (diffSpace (W K) 1 0) = A.val.curve.componentGenus K := by
      change _ = Module.finrank ℚ (VFC.HQ 1 (W K)) / 2
      rw [(DM.Impl.Deformation.holDiff_finrank (W K)).2]
      omega
    have hs : 3 ≤ 2 * Module.finrank ℂ (diffSpace (W K) 1 0) + (S K).card := by
      rw [hcard, hgen]
      exact condition A.val hg K (noUnstableRational_of_isStable g n A.val A.property K)
    have h := DM.Impl.Deformation.exists_schiffer_points (W K) (S K) hs
    rw [hgen, hcard] at h
    exact h
  choose p hp avoid hind using step
  obtain ⟨hδ, hsum⟩ := budget A.val hg A.property
  let e : (Σ K, Fin (m K)) ≃ Fin (3*g+n-3 - A.val.curve.numNodes) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact hsum)
  let q := fun i => (p (e.symm i).1 (e.symm i).2).val
  have hq : ∀ K i, q (e ⟨K,i⟩) = (p K i).val := fun K i =>
    congrArg (fun a : Σ K, Fin (m K) => (p a.1 a.2).val) (e.symm_apply_apply ⟨K,i⟩)
  have hK : ∀ K i, ConnectedComponents.mk (p K i).val = K := fun K i => (p K i).property
  have havoid : ∀ K i, (p K i).val ∉ specialOn A.val K :=
    fun K i hx => avoid K i ((specialSet_finite A.val K).mem_toFinset.mpr hx)
  refine ⟨hδ, q, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨L,j⟩,rfl⟩ := e.surjective b
    rw [hq,hq] at hab
    have he := (hK K i).symm.trans ((congrArg ConnectedComponents.mk hab).trans (hK L j))
    subst L
    exact congrArg (fun u => e ⟨K,u⟩) (hp K (Subtype.ext hab))
  · intro a j ha
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    rw [hq] at ha
    exact havoid K i ⟨hK K i, Or.inr ⟨j,ha.symm⟩⟩
  · intro a ha
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    rw [hq] at ha
    exact havoid K i ⟨hK K i, Or.inl ha⟩
  intro w η hreg hpole
  funext a
  obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
  suffices (fun j : Fin (m K) => w (e ⟨K,j⟩)) = 0 from congrFun this i
  apply hind K _ (fun x => η x.val)
  · intro x hx
    have hn : ∀ b, q b ≠ x.val := by
      intro b hb
      obtain ⟨⟨L,j⟩,rfl⟩ := e.surjective b
      rw [hq] at hb
      have hxK : ConnectedComponents.mk x.val = K := x.property
      have he := (hK L j).symm.trans ((congrArg ConnectedComponents.mk hb).trans hxK)
      subst L
      exact hx j (Subtype.ext hb)
    obtain ⟨h,hh,hev,hzero⟩ := hreg x.val hn
    obtain ⟨hc, hr⟩ := chart_restrict (W K) x
    rw [← hc] at hh hev hzero
    refine ⟨h, hh, ?_, ?_⟩
    · filter_upwards [hev, hr] with z hz ⟨h1,h2⟩
      rw [h1,h2]
      exact hz
    · intro hxS
      have hs : x.val ∈ specialOn A.val K := (specialSet_finite A.val K).mem_toFinset.mp hxS
      apply hzero
      rcases hs.2 with hb | ⟨j,hj⟩
      · exact Or.inl hb
      · exact Or.inr ⟨j,hj.symm⟩
  · intro j
    obtain ⟨h,hh,hev⟩ := hpole (e ⟨K,j⟩)
    obtain ⟨hc,hr⟩ := chart_restrict (W K) (p K j)
    rw [hq, ← hc] at hh hev
    refine ⟨h, hh, ?_⟩
    filter_upwards [hev, hr.filter_mono nhdsWithin_le_nhds] with z hz ⟨h1,h2⟩
    rw [h1,h2]
    exact hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! Pardon B.1.3. An everywhere Kodaira–Spencer injective family through
the specified stable nodal fibre. At the centre, independence follows from
the principal-part extraction. Openness uses the compactness of normalized
lifts and vanishing of vertical fields. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

theorem nodalKS (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n)
    (hA : A.val.curve.nodes.Nonempty) :
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, KSInjective F x) ∧ Nonempty (MarkedCurve.Iso (F.obj b).val A.val) := by
  obtain ⟨hδ, p, hp, hm, hbr, hind⟩ := schiffer g n hg A
  obtain ⟨F, b, e, hnode, hext⟩ :=
    plumbingFamilyWithLiftExtraction g n hg A hA hδ p hp hm hbr
  have hk : KSInjective F b := by
    intro v ξ h1 h2 h3 h4
    obtain ⟨w, hw, η, hreg, hprincipal⟩ := hext v ξ h1 h2 h3 h4
    exact hw (hind w η hreg hprincipal)
  haveI : FirstCountableTopology F.B := ⟨fun x => by
    rw [← (chartAt (BaseModel g n) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance⟩
  let S := {x : F.B | ¬ KSInjective F x}
  have hb : b ∉ closure S := by
    intro h
    obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp h
    obtain ⟨v, ξ, h1, h2, h3, h4, hne⟩ :=
      Openness.Limit.exists_nonzero_lift_of_tendsto g n hg F b hnode x ht hx
    have hv := hk v ξ h1 h2 h3 h4
    subst v
    rcases hne with hn | ⟨z,hz⟩
    · exact hn rfl
    apply hz
    apply Openness.Rigid.zero_vertical_lift_nodal g n hg F b hnode ξ h1 h2 h3 _ z
    intro i w hw
    rw [h4 i w hw]
    exact map_zero _
  let U := (closure S)ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  refine ⟨DM.Impl.Deformation.restrictData F U hU, ⟨b, hb⟩, ?_, e⟩
  intro x
  apply DM.Impl.Deformation.restrict_KSInjective F U hU x
  by_contra h
  exact x.property (subset_closure (show x.val ∈ S from h))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

section
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Set Filter
open scoped Manifold Topology ContDiff
open Universality.Existence.BufferedCousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

/-! Smooth fibres are dense in any holomorphic nodal family. A smoothing
parameter cannot vanish on an open set: its zero section would furnish a
right inverse to the differential at a critical point. -/
variable {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) (D : WorkingCover F b)

theorem smoothing (j : Fin D.δ) (W : Set F.B) (hw : IsOpen W) (hw' : W.Nonempty)
    (hV : W ⊆ D.Vn) : ∃ a ∈ W, D.τ j a ≠ 0 := by
  by_contra! h
  obtain ⟨a,ha⟩ := hw'
  let s : F.B → F.T := fun p => D.Z j p 0 0
  have ht := D.hδr.trans D.hδr_lt
  have ht' : ‖(0 : ℂ)‖ < D.δrPlus := by simpa using ht
  have hi : ∀ p ∈ W, s p ∈ D.Oplus j ∧ F.F.proj (s p) = p ∧
      D.X j (s p) = 0 ∧ D.Y j (s p) = 0 :=
    fun p hp => D.hinverse j p (hV hp) 0 0 ht' ht' (by rw [mul_zero,h p hp])
  have hs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω s W := by
    have ha' : ContMDiff 𝓘(ℂ, BaseModel g n)
        ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun p : F.B => ((p,(0:ℂ)),(0:ℂ))) :=
      (contMDiff_id.prod_mk contMDiff_const).prod_mk contMDiff_const
    exact (D.hZ j).comp ha'.contMDiffOn (fun p hp => ⟨hV hp, ht', ht', by
      change (0:ℂ) * 0 = D.τ j p
      rw [mul_zero,h p hp]⟩)
  have hd := (IsomProper.Assembly.hasMFDerivAt_real
    ((hs.contMDiffAt (hw.mem_nhds ha)).mdifferentiableAt (by simp))).mdifferentiableAt
  have hp := (F.geom.projection (s a)).mdifferentiableAt (by simp)
  have he : F.F.proj ∘ s =ᶠ[𝓝 a] id :=
    mem_of_superset (hw.mem_nhds ha) (fun p h => (hi p h).2.1)
  have hns := (D.hns j _ (hi a ha).1).mpr (hi a ha).2.2
  apply hns
  intro y
  refine ⟨mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) s a y,?_⟩
  have heq := he.mfderiv_eq (I := 𝓘(ℝ, BaseModel g n)) (I' := 𝓘(ℝ, BaseModel g n))
  rw [mfderiv_comp _ hp hd, mfderiv_id] at heq
  exact DFunLike.congr_fun heq y

theorem simultaneous (W : Set F.B) (hw : IsOpen W) (hw' : W.Nonempty)
    (hV : W ⊆ D.Vn) (S : Finset (Fin D.δ)) : ∃ a ∈ W, ∀ j ∈ S, D.τ j a ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨hw'.choose, hw'.choose_spec, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨y,hy,hτ⟩ := smoothing F b D i W hw hw' hV
    have ho : IsOpen (W ∩ D.τ i ⁻¹' ({0} : Set ℂ)ᶜ) :=
      ((D.hτ i).continuousOn.mono hV).isOpen_inter_preimage hw isClosed_singleton.isOpen_compl
    obtain ⟨x,⟨hx,hx'⟩,hs⟩ := ih _ ho ⟨y,hy,hτ⟩ (fun _ h => hV h.1)
    refine ⟨x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx'
    exact hs j hj

theorem singular (a : F.B) (z : (F.obj a).val.curve.C) :
    (F.realise a z).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      z ∈ (F.obj a).val.curve.nodes := by
  constructor
  · intro h
    obtain ⟨u,v,hne,huv⟩ := (F.geom.norm a).two_lifts (F.realise a z) h
    refine ⟨(F.norm a).symm u, (F.norm a).symm v, fun hh => hne ((F.norm a).symm.injective hh), ?_, ?_⟩
    · apply (F.realise a).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (huv u).mpr (.inl rfl)
    · apply (F.realise a).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (huv v).mpr (.inr rfl)
  rintro ⟨u,v,hne,hu,hv⟩ hs
  apply hne
  apply (F.norm a).injective
  have he : (F.geom.norm a).ν (F.norm a u) = F.realise a z := by rw [← F.descent, hu]
  exact (F.geom.norm a).unique_lift (F.norm a u) (F.norm a v) (by rwa [he]) (by rw [he,← F.descent,hv])

theorem dense_smooth (hg : stableRange g n) :
    Dense {a : F.B | (F.obj a).val.curve.nodes = ∅} := by
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨p,hp⟩
  rcases Set.eq_empty_or_nonempty (F.obj p).val.curve.nodes with hh|hh
  · exact ⟨p,hp,hh⟩
  obtain ⟨E⟩ := exists_working_cover hg F p hh F p (MarkedCurve.Iso.refl _)
  let G := F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∪ ⋃ j, E.O j
  have ho : IsOpen G := F.geom.open_smooth.union (isOpen_iUnion E.hO)
  have hG : ∀ z, F.F.proj z = p → z ∈ G := by
    intro z hz
    obtain ⟨x,hx⟩ := (F.realise p).surjective ⟨z,hz⟩
    have he : (F.realise p x).val = z := congrArg Subtype.val hx
    rw [← he]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨i,rfl⟩ := E.hq_all x ((singular F p x).mp h)
    exact mem_iUnion.mpr ⟨i,E.hpO i⟩
  obtain ⟨U,hU,hpU,hUG⟩ := IsomRigid.Limit.Basic.fibre_tube F p G ho hG
  obtain ⟨a,⟨⟨ha,haU⟩,_⟩,hτ⟩ := simultaneous F p E _ ((hw.inter hU).inter E.hVn)
    ⟨p,⟨hp,hpU⟩,E.hbVn⟩ inter_subset_right Finset.univ
  refine ⟨a, ha, Set.Subset.antisymm ?_ (Set.empty_subset _)⟩
  intro x hx
  exfalso
  have hs := (singular F a x).mpr hx
  let z := (F.realise a x).val
  have he : F.F.proj z = a := (F.realise a x).property
  have hz := hUG z (by rwa [he])
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hz.resolve_left hs)
  have hi' := E.O_subset i hi
  obtain ⟨h1,_⟩ := (E.hns i z hi').mp hs
  apply hτ i (Finset.mem_univ _)
  rw [← he, ← E.hprod i z hi', h1, zero_mul]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! Real charts at every smooth curve, extended to a total chart-indexing
function by choosing smoothings. No coverage is claimed at nodal inputs. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

theorem smooth_representative (g n : ℕ) (h : stableRange g n) (x : StableClasses g n) :
    ∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧
      ((∃ A : StableMarked g n, A.val.curve.nodes = ∅ ∧ DMcoarsePoint _ A = x) →
        DMcoarsePoint _ B = x) := by
  by_cases hx : ∃ A : StableMarked g n, A.val.curve.nodes = ∅ ∧ DMcoarsePoint _ A = x
  · obtain ⟨A,ha,he⟩ := hx
    exact ⟨A,ha,fun _ => he⟩
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  have hn : A.val.curve.nodes.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun ha => hx ⟨A,ha,rfl⟩)
  obtain ⟨F,b,_,_⟩ := nodalKS g n h A hn
  obtain ⟨a,_,ha⟩ := dense_iff_inter_open.mp (dense_smooth F h) _ isOpen_univ ⟨b,mem_univ _⟩
  exact ⟨F.obj a,ha,fun he => (hx he).elim⟩

theorem raw_charts :
    ∃ A : CurveCharts, ∀ g n (h : stableRange g n) x,
      VersalPatch (A g n h x) ∧ (∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧
        DMcoarsePoint _ B ∈ range (A g n h x).base) ∧
      ((∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧ DMcoarsePoint _ B = x) →
        x ∈ range (A g n h x).base) := by
  choose B hb he using smooth_representative
  choose P hp hc using fun g n h x => Smooth.Basic.exists_versal_smooth g n h
    (B g n h x) (hb g n h x)
  exact ⟨P, fun g n h x => ⟨hp g n h x, ⟨B g n h x,hb g n h x,hc g n h x⟩,
    fun hx => (congrArg (fun y => y ∈ range (P g n h x).base) (he g n h x hx)).mp (hc g n h x)⟩⟩

theorem holomorphic_charts :
    ∃ A : CurveCharts, ∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x) := by
  obtain ⟨A,hA⟩ := raw_charts
  exact ⟨A,fun g n h x => (hA g n h x).1.1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! Local countable bases of finite-dimensional charts descend to the
compact coarse space. No countability axiom on a whole patch is needed. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

theorem second_of_models {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, ∃ (M : Type) (t : TopologicalSpace M), letI := t; ∃ (_ : SecondCountableTopology M)
      (f : M → X), Continuous f ∧ IsOpenMap f ∧ x ∈ Set.range f) :
    SecondCountableTopology X := by
  classical
  choose M t sc f hc ho hm using h
  letI := t
  letI := sc
  choose B hB hb using fun x => exists_countable_basis (M x)
  obtain ⟨s, hs⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => Set.range (f x)) (fun x => (ho x).isOpen_range)
    (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  let W := ⋃ x ∈ s, (Set.image (f x)) '' B x
  have hw : W.Countable := s.countable_toSet.biUnion (fun x _ => (hB x).image _)
  refine IsTopologicalBasis.secondCountableTopology ?_ hw
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hu
    obtain ⟨x, _, V, hv, rfl⟩ := mem_iUnion₂.mp hu
    exact ho x _ ((hb x).2.isOpen hv)
  intro x U hx hu
  obtain ⟨i, hi, y, rfl⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨V, hv, hy, hsub⟩ := (hb i).2.exists_subset_of_mem_open
    (show y ∈ f i ⁻¹' U from hx) (hu.preimage (hc i))
  exact ⟨_, mem_iUnion₂.mpr ⟨i, hi, V, hv, rfl⟩, ⟨y, hy, rfl⟩, image_subset_iff.mpr hsub⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! Each fibre of the coarse universal curve is metrizable with its
intrinsic quotient topology. These metrics alone express continuity
within fibres. They do not supply the topology of a deforming family. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent.Fibre

variable {g n : ℕ}
abbrev proj (g n : ℕ) := UniversalCurve.coarseProjQuot (markedRelation g n)
abbrev Space (x : StableClasses g n) := {z : PointedClasses g n // proj g n z = x}

def lift (B : StableMarked g n) (y : B.val.curve.C) : Space (DMcoarsePoint _ B) :=
  ⟨intoUniversal B y,rfl⟩

theorem onto (B : StableMarked g n) : Function.Surjective (lift B) :=
  (coarseFibre_orbits (markedRelation g n) B).1

abbrev Aut (B : StableMarked g n) := automorphismGroup (markedRelation g n) B.val

theorem lift_iff (B : StableMarked g n) (x y : B.val.curve.C) :
    lift B x = lift B y ↔ ∃ γ : Aut B, γ.val x = y := by
  constructor
  · intro h
    obtain ⟨e,hi,hm,he⟩ := Quotient.exact (show intoUniversal B x = intoUniversal B y
      from congrArg Subtype.val h)
    exact ⟨⟨e,hi,hm⟩,he⟩
  · rintro ⟨γ,hγ⟩
    exact Subtype.ext (Quotient.sound ⟨γ.val,γ.property.1,γ.property.2,hγ⟩)

theorem auto_cont (B : StableMarked g n) (γ : Aut B) :
    Continuous (show B.val.curve.C → B.val.curve.C from γ.val) := by
  obtain ⟨i,hi⟩ := iso_mem_iff.mp γ.property.1
  change Continuous (⇑(show B.val.curve.C ≃ B.val.curve.C from γ.val))
  rw [← hi]
  exact i.continuous_hom

def intrinsic (B : StableMarked g n) : TopologicalSpace (Space (DMcoarsePoint _ B)) :=
  TopologicalSpace.coinduced (lift B) inferInstance

theorem open_lift (B : StableMarked g n) :
    @IsOpenMap _ _ _ (intrinsic B) (lift B) := by
  letI := intrinsic B
  intro U hu
  apply isOpen_coinduced.mpr
  have he : lift B ⁻¹' (lift B '' U) = ⋃ γ : Aut B, (fun x => γ.val x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨γ,rfl⟩ := (lift_iff B x y).mp h.symm
      exact ⟨γ,hy⟩
    · rintro ⟨γ,h⟩
      exact ⟨γ.val x,h,((lift_iff B _ _).mpr ⟨γ,rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion (fun γ => hu.preimage (auto_cont B γ))

theorem t2 (B : StableMarked g n) : @T2Space _ (intrinsic B) := by
  letI := intrinsic B
  letI := B.val.curve.t2Space_C
  haveI : Finite (Aut B) := B.property
  have hc : IsClosed {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2} := by
    have he : {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2} =
        ⋃ γ : Aut B, {p : B.val.curve.C × B.val.curve.C | γ.val p.1 = p.2} := by
      ext p
      rw [mem_setOf, lift_iff, mem_iUnion]
      rfl
    rw [he]
    apply isClosed_iUnion_of_finite
    intro γ
    letI : TopologicalSpace ((markedRelation g n).curve B.val) := B.val.curve.instTopC
    letI : T2Space ((markedRelation g n).curve B.val) := B.val.curve.t2Space_C
    have hγ : Continuous (fun z : B.val.curve.C × B.val.curve.C =>
        (γ.val z.1 : B.val.curve.C)) := (auto_cont B γ).comp continuous_fst
    exact isClosed_eq hγ continuous_snd
  refine ⟨fun z w hne => ?_⟩
  obtain ⟨u,rfl⟩ := onto B z
  obtain ⟨v,rfl⟩ := onto B w
  have hn := hc.isOpen_compl.mem_nhds
    (show (u,v) ∈ {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2}ᶜ from hne)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨S,hS,hoS,hu⟩ := mem_nhds_iff.mp hU
  obtain ⟨T,hT,hoT,hv⟩ := mem_nhds_iff.mp hV
  refine ⟨lift B '' S, lift B '' T, open_lift B _ hoS, open_lift B _ hoT,
    ⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hS hx,hT hy⟩) he.symm

theorem second_image {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨B,hB,hb⟩ := exists_countable_basis X
  haveI : Countable B := hB.to_subtype
  let W : Finset B → Set X := fun t => ⋃ i ∈ t, i.val
  let V : Finset B → Set Y := fun t => (f '' (W t)ᶜ)ᶜ
  have hwo : ∀ t, IsOpen (W t) :=
    fun _ => isOpen_biUnion (fun i _ => hb.2.isOpen i.property)
  have hvo : ∀ t, IsOpen (V t) :=
    fun t => (((hwo t).isClosed_compl.isCompact.image hf).isClosed).isOpen_compl
  refine IsTopologicalBasis.secondCountableTopology ?_ (countable_range V)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨t,rfl⟩
    exact hvo t
  intro y U hy hu
  let ι := {i : B // i.val ⊆ f ⁻¹' U}
  have hK := (isClosed_singleton (x := y) |>.preimage hf).isCompact
  have hcov : f ⁻¹' {y} ⊆ ⋃ i : ι, i.val.val := by
    intro x hx
    obtain ⟨A,hA,ha,haU⟩ := hb.2.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' U from show f x ∈ U from (show f x = y from hx).symm ▸ hy) (hu.preimage hf)
    exact mem_iUnion.mpr ⟨⟨⟨A,hA⟩,haU⟩,ha⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun i : ι => i.val.val)
    (fun i => hb.2.isOpen i.val.property) hcov
  classical
  let s := t.image (fun i : ι => i.val)
  refine ⟨V s,⟨s,rfl⟩,?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (ht (show x ∈ f ⁻¹' {y} from hxy))
    exact hx (mem_iUnion₂.mpr ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hi'⟩)
  · intro z hz
    obtain ⟨x,rfl⟩ := hsurj z
    have hx : x ∈ W s := by
      by_contra h
      exact hz ⟨x,h,rfl⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property hx'

theorem quotient_metric (B : StableMarked g n) :
    ∃ d : MetricSpace (Space (DMcoarsePoint _ B)), letI := d; Continuous (lift B) := by
  letI := intrinsic B
  haveI := t2 B
  have ht : Continuous (lift B) := continuous_coinduced_rng
  haveI : SecondCountableTopology B.val.curve.N := by
    apply second_of_models
    intro x
    let e := chartAt ℂ x
    exact ⟨e.source, inferInstance, e.secondCountableTopology_source,
      Subtype.val, continuous_subtype_val, e.open_source.isOpenMap_subtype_val,
      ⟨x,mem_chart_source ℂ x⟩,rfl⟩
  have hc := ht.comp B.val.curve.isQuotientMap.continuous
  have hsurj := (onto B).comp B.val.curve.ν_surjective
  haveI := second_image _ hc hsurj
  haveI : CompactSpace (Space (DMcoarsePoint _ B)) := by
    have hk := isCompact_range hc
    rw [hsurj.range_eq] at hk
    exact ⟨hk⟩
  exact ⟨metrizableSpaceMetric _, ht⟩

theorem by_class (x : StableClasses g n) :
    ∃ d : MetricSpace (Space x), letI := d
      ∀ (B : StableMarked g n) (h : DMcoarsePoint _ B = x),
        Continuous (fun z => (⟨intoUniversal B z,h⟩ : Space x)) := by
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  obtain ⟨d,hd⟩ := quotient_metric A
  letI := d
  refine ⟨d,?_⟩
  intro B h
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ B A).mp h)
  refine (hd.comp e.continuous_hom).congr fun z => ?_
  exact Subtype.ext (Quotient.sound (a := ⟨B,z⟩) (b := ⟨A,e.hom z⟩)
    (s := UniversalCurve.setoid (markedRelation g n)) ⟨e.hom,⟨e,rfl⟩,e.hom_mark,rfl⟩).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent.Fibre
end

/-! Truncate each distance at one and put distinct summands at distance
one. This works for an uncountable family, without separability. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent.SumMetric
variable {I : Type*} {X : I → Type*} [∀ i, MetricSpace (X i)]

def gap (x y : Σ i, X i) : ℝ :=
  if e : x.1 = y.1 then min 1 (dist (e ▸ x.2 : X y.1) y.2) else 1

theorem same {i : I} (x y : X i) :
    gap (X := X) ⟨i,x⟩ ⟨i,y⟩ = min 1 (dist x y) := by simp [gap]

theorem diff {i j : I} (h : i ≠ j) (x : X i) (y : X j) :
    gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = 1 := by simp [gap,h]

theorem nonneg (x y : Σ i, X i) : 0 ≤ gap x y := by
  unfold gap
  split
  · exact le_min zero_le_one dist_nonneg
  exact zero_le_one

theorem bound (x y : Σ i, X i) : gap x y ≤ 1 := by
  unfold gap
  split
  · exact min_le_left _ _
  exact le_rfl

theorem triangle (x y z : Σ i, X i) : gap x z ≤ gap x y + gap y z := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  by_cases h : i = j
  · subst j
    by_cases h' : i = k
    · subst k
      rw [same,same,same]
      by_cases hxy : 1 ≤ dist x y
      · rw [min_eq_left hxy]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
      by_cases hyz : 1 ≤ dist y z
      · rw [min_eq_left hyz]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
      rw [min_eq_right (le_of_not_ge hxy), min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (dist_triangle _ _ _)
    rw [diff h' y z]
    exact (bound _ _).trans (le_add_of_nonneg_left (nonneg _ _))
  rw [diff h x y]
  exact (bound _ _).trans (le_add_of_nonneg_right (nonneg _ _))

def metric (X : I → Type*) [∀ i, MetricSpace (X i)] : MetricSpace (Σ i, X i) where
  dist := gap
  dist_self := by rintro ⟨i,x⟩; change gap (X := X) ⟨i,x⟩ ⟨i,x⟩ = 0; rw [same,dist_self,min_eq_right zero_le_one]
  dist_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = gap (X := X) ⟨j,y⟩ ⟨i,x⟩
    by_cases h : i = j
    · subst j
      rw [same,same,dist_comm]
    rw [diff h, diff (Ne.symm h)]
  dist_triangle := triangle
  eq_of_dist_eq_zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    by_cases h : i = j
    · subst j
      change gap (X := X) ⟨i,x⟩ ⟨i,y⟩ = 0 at he
      rw [same] at he
      have hxy : x = y := by
        by_contra hn
        exact (ne_of_gt (lt_min zero_lt_one (dist_pos.mpr hn))) he
      rw [hxy]
    change gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = 0 at he
    rw [diff h] at he
    exact (one_ne_zero he).elim

theorem continuous_inclusion (i : I) :
    @Continuous _ _ _ (metric X).toUniformSpace.toTopologicalSpace (Sigma.mk i : X i → Σ i, X i) := by
  letI := metric X
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε,hε,fun y hy => ?_⟩
  change gap (X := X) ⟨i,y⟩ ⟨i,x⟩ < ε
  exact (same y x).trans_lt ((min_le_right _ _).trans_lt hy)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent.SumMetric
end

/-! A simultaneous choice of the two metrics for all stable types using
canonical coarse topologies. There is no metric choice in the geometric
hypotheses. On unused indices any metric, e.g. the discrete one, will do. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

theorem metric_choice {X : Type*} (t : TopologicalSpace X) (p : Prop)
    (h : p → @CompactSpace X t ∧ @T2Space X t ∧ @SecondCountableTopology X t) :
    ∃ d : MetricSpace X, p → d.toUniformSpace.toTopologicalSpace = t := by
  by_cases hp : p
  · letI := t
    obtain ⟨hK, hT, hS⟩ := h hp
    exact ⟨metrizableSpaceMetric X, fun _ => rfl⟩
  · letI : TopologicalSpace X := ⊥
    haveI : DiscreteTopology X := ⟨rfl⟩
    exact ⟨metrizableSpaceMetric X, fun h' => (hp h').elim⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

/-! A choice of metrics for the fibrewise continuity condition without a
global compactness assumption. This choice is only a fallback for indices
where no coarse topology is required. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

theorem point_metric (g n : ℕ) :
    ∃ d : MetricSpace (PointedClasses g n), letI := d
      ∀ B : StableMarked g n, Continuous (intoUniversal B) := by
  choose d hd using fun x : StableClasses g n => Fibre.by_class x
  letI := d
  let e := (Equiv.sigmaFiberEquiv (Fibre.proj g n)).symm
  letI := SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)
  let m := MetricSpace.induced e e.injective inferInstance
  refine ⟨m,?_⟩
  intro B
  apply (continuous_induced_rng (f := e) (t₂ := (SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)).toUniformSpace.toTopologicalSpace)).mpr
  letI : TopologicalSpace (Fibre.Space (DMcoarsePoint _ B)) :=
    (d (DMcoarsePoint _ B)).toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Σ x : StableClasses g n, Fibre.Space x) :=
    (SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)).toUniformSpace.toTopologicalSpace
  exact (SumMetric.continuous_inclusion (X := fun x : StableClasses g n => Fibre.Space x)
    (DMcoarsePoint _ B)).comp (hd _ B rfl)

theorem fibre_metrics : ∃ D : CurveMetrics, ContinuousFibres D := by
  choose p hp using point_metric
  choose d _ using fun g n => metric_choice (WT.dmTopology g n) False (fun h => h.elim)
  exact ⟨⟨d,p⟩,hp⟩

theorem raw_data :
    ∃ (D : CurveMetrics) (A : CurveCharts), ContinuousFibres D ∧
      ∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x) := by
  obtain ⟨D,hD⟩ := fibre_metrics
  obtain ⟨A,hA⟩ := holomorphic_charts
  exact ⟨D,A,hD,hA⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
end

open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent
#print axioms raw_charts
#print axioms holomorphic_charts
#print axioms Fibre.by_class
#print axioms point_metric
#print axioms fibre_metrics
#print axioms raw_data
