import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Enumeration of the nodes of a stable fibre

For a fibre of a holomorphic nodal family of stable curves of type `(g, n)` with at least one
node we enumerate the nodes, prove the classical bound `δ ≤ 3g + n - 3`, and identify the points
of the total space outside the smooth locus with the nodes.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

variable {g n : ℕ}

/-- The branch points are the preimages of the nodes. -/
theorem branchPoints_eq_preimage (Γ : NodalCurve) : Γ.branchPoints = Γ.ν ⁻¹' Γ.nodes := by
  ext a
  constructor
  · rintro ⟨b, hne, h⟩
    exact ⟨a, b, hne, rfl, h.symm⟩
  · rintro ⟨x, y, hne, hx, hy⟩
    by_cases hxa : x = a
    · exact ⟨y, fun h => hne (hxa.trans h), hy.symm⟩
    · exact ⟨x, Ne.symm hxa, hx.symm⟩

/-- There are two branch points over each node. -/
theorem finite_ncard_branchPoints (Γ : NodalCurve) :
    Γ.branchPoints.Finite ∧ Γ.branchPoints.ncard = 2 * Γ.nodes.ncard := by
  classical
  have hn : Γ.nodes.Finite := Γ.nodes_finite
  have h2 : ∀ c ∈ Γ.nodes, (Γ.ν ⁻¹' {c}).Finite := fun c hc =>
    Set.finite_of_ncard_ne_zero (by rw [Γ.fibre_ncard_of_mem_nodes hc]; decide)
  have hb : Γ.branchPoints.Finite := by
    rw [branchPoints_eq_preimage]
    exact hn.preimage' h2
  refine ⟨hb, ?_⟩
  have hm : ∀ a ∈ hb.toFinset, Γ.ν a ∈ hn.toFinset := by
    intro a ha
    rw [hb.mem_toFinset, branchPoints_eq_preimage] at ha
    exact hn.mem_toFinset.2 ha
  have hf : ∀ c ∈ hn.toFinset, (hb.toFinset.filter fun a => Γ.ν a = c).card = 2 := by
    intro c hc
    have hc' := hn.mem_toFinset.1 hc
    rw [← Γ.fibre_ncard_of_mem_nodes hc', ← Set.ncard_coe_Finset]
    congr 1
    ext a
    simp only [Finset.coe_filter, hb.mem_toFinset, mem_setOf_eq, mem_preimage,
      mem_singleton_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [branchPoints_eq_preimage, mem_preimage, h]
    exact hc'
  rw [Set.ncard_eq_toFinset_card _ hb, Set.ncard_eq_toFinset_card _ hn,
    Finset.card_eq_sum_card_fiberwise hm, Finset.sum_congr rfl hf, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- Each mark has exactly one preimage in the normalization. -/
theorem finite_ncard_markPreimage (A : MarkedCurve g n) :
    (A.curve.ν ⁻¹' range A.mark).Finite ∧ (A.curve.ν ⁻¹' range A.mark).ncard = n := by
  have h1 : ∀ c ∈ range A.mark, (A.curve.ν ⁻¹' {c}).Finite := by
    rintro _ ⟨i, rfl⟩
    exact Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
  have hinj : InjOn A.curve.ν (A.curve.ν ⁻¹' range A.mark) := by
    intro x hx y _ hxy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (A.mark_fibre_ncard i)
    have hxz : x ∈ A.curve.ν ⁻¹' {A.mark i} := by
      rw [mem_preimage, mem_singleton_iff, hi]
    have hyz : y ∈ A.curve.ν ⁻¹' {A.mark i} := by
      rw [mem_preimage, mem_singleton_iff, ← hxy, hi]
    rw [hz, mem_singleton_iff] at hxz hyz
    rw [hxz, hyz]
  refine ⟨(finite_range _).preimage' h1, ?_⟩
  rw [← Set.ncard_image_of_injOn hinj,
    Set.image_preimage_eq _ A.curve.ν_surjective, ← Set.image_univ,
    Set.ncard_image_of_injective _ A.legal.1, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- All special points of the normalization. -/
def specialSet (A : MarkedCurve g n) : Set A.curve.N :=
  A.curve.branchPoints ∪ A.curve.ν ⁻¹' range A.mark

theorem finite_ncard_specialSet (A : MarkedCurve g n) :
    (specialSet A).Finite ∧ (specialSet A).ncard = 2 * A.curve.nodes.ncard + n := by
  have hb := finite_ncard_branchPoints A.curve
  have hm := finite_ncard_markPreimage A
  have hd : Disjoint A.curve.branchPoints (A.curve.ν ⁻¹' range A.mark) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨i, hi⟩
    rw [branchPoints_eq_preimage, mem_preimage, ← hi] at ha
    exact A.mark_not_mem_nodes i ha
  refine ⟨hb.1.union hm.1, ?_⟩
  rw [specialSet, Set.ncard_union_eq hd hb.1 hm.1, hb.2, hm.2]

theorem specialOn_eq (A : MarkedCurve g n) (K : ConnectedComponents A.curve.N) :
    specialOn A K = {x | x ∈ specialSet A ∧ ConnectedComponents.mk x = K} := by
  ext x
  exact and_comm

/-- On a connected nodal curve with a node, every component of the normalization carries a
special point. -/
theorem specialOn_nonempty (A : MarkedCurve g n) (hne : A.curve.nodes.Nonempty)
    (K : ConnectedComponents A.curve.N) : (specialOn A K).Nonempty := by
  have : LocallyConnectedSpace A.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.curve.N
  have : ConnectedSpace A.curve.C := A.curve.connected
  rw [Set.nonempty_iff_ne_empty]
  intro h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  set E : Set A.curve.N := connectedComponent x with hE
  have hmem : ∀ y ∈ E, y ∉ A.curve.branchPoints := by
    intro y hy hyb
    have : y ∈ specialOn A (ConnectedComponents.mk x) := by
      refine ⟨?_, Or.inl hyb⟩
      exact ConnectedComponents.coe_eq_coe'.2 hy
    rw [h] at this
    exact this
  have hsat : A.curve.ν ⁻¹' (A.curve.ν '' E) = E := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨z, hz, hzy⟩
    by_cases hyz : z = y
    · exact hyz ▸ hz
    · exact absurd ⟨y, hyz, hzy⟩ (hmem z hz)
  have hclopen : IsClopen (A.curve.ν '' E) := by
    constructor
    · rw [← A.curve.isQuotientMap.isClosed_preimage, hsat]
      exact isClosed_connectedComponent
    · rw [← A.curve.isQuotientMap.isOpen_preimage, hsat]
      exact isOpen_connectedComponent
  have huniv : A.curve.ν '' E = univ :=
    hclopen.eq_univ ⟨_, mem_image_of_mem _ (mem_connectedComponent : x ∈ connectedComponent x)⟩
  have hEu : E = univ := by rw [← hsat, huniv, preimage_univ]
  obtain ⟨c, a, b, hab, ha, hb⟩ := hne
  exact hmem a (hEu ▸ mem_univ a) ⟨b, hab, ha.trans hb.symm⟩

/-- The classical bound on the number of nodes of a stable curve. -/
theorem ncard_nodes_le (A : MarkedCurve g n) (hs : IsStable (markedRelation g n) A)
    (hne : A.curve.nodes.Nonempty) : A.curve.nodes.ncard ≤ 3 * g + n - 3 := by
  classical
  have : LocallyConnectedSpace A.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.curve.N
  have : Finite (ConnectedComponents A.curve.N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents _
  have : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  obtain ⟨hfin, hcard⟩ := finite_ncard_specialSet A
  have hsum : ∑ K : ConnectedComponents A.curve.N, (specialOn A K).ncard =
      2 * A.curve.nodes.ncard + n := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin,
      Finset.card_eq_sum_card_fiberwise (f := fun x => ConnectedComponents.mk x)
        (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [specialOn_eq, ← Set.ncard_coe_Finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, hfin.mem_toFinset, mem_setOf_eq]
  have hK : ∀ K : ConnectedComponents A.curve.N,
      3 ≤ 2 * A.curve.componentGenus K + (specialOn A K).ncard := by
    intro K
    have hf : (specialOn A K).Finite := by
      rw [specialOn_eq]
      exact hfin.subset fun x hx => hx.1
    have h1 : 0 < (specialOn A K).ncard :=
      (Set.ncard_pos hf).2 (specialOn_nonempty A hne K)
    by_cases h0 : A.curve.componentGenus K = 0
    · have h2 : ¬ (specialOn A K).ncard ≤ 2 := fun h =>
        ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable g n A hs K
          ⟨h0, hf, h⟩
      omega
    · omega
  have htot : 3 * Fintype.card (ConnectedComponents A.curve.N) ≤
      2 * (∑ K : ConnectedComponents A.curve.N, A.curve.componentGenus K) +
        (2 * A.curve.nodes.ncard + n) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun K _ => hK K)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_comm] at h
    exact h
  have hg := A.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numNodes NodalCurve.numComponents at hg
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Nat.cast_sum] at hg
  have hδ : 0 < A.curve.nodes.ncard :=
    (Set.ncard_pos (show A.curve.nodes.Finite from A.curve.nodes_finite)).2 hne
  omega

/-- The points of a fibre outside the smooth locus of the family are exactly the nodes. -/
theorem not_mem_smoothLocus_iff_mem_nodes (F : CurveFamilyData g n) (b : F.B)
    (x : (F.obj b).val.curve.C) :
    (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      x ∈ (F.obj b).val.curve.nodes := by
  constructor
  · intro h
    obtain ⟨z, w, hzw, hq⟩ := (F.geom.norm b).two_lifts (F.realise b x) h
    refine ⟨(F.norm b).symm z, (F.norm b).symm w,
      fun e => hzw ((F.norm b).symm.injective e), ?_, ?_⟩
    · apply (F.realise b).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (hq z).2 (Or.inl rfl)
    · apply (F.realise b).injective
      rw [F.descent, Diffeomorph.apply_symm_apply]
      exact (hq w).2 (Or.inr rfl)
  · rintro ⟨a, c, hne, ha, hc⟩ h
    have e1 : (F.geom.norm b).ν (F.norm b a) = F.realise b x := by rw [← F.descent, ha]
    have e2 : (F.geom.norm b).ν (F.norm b c) = F.realise b x := by rw [← F.descent, hc]
    have h' := (F.geom.norm b).unique_lift (F.norm b a) (F.norm b c)
      (by rw [e1]; exact h) (e1.trans e2.symm)
    exact hne ((F.norm b).injective h')

/-- Enumeration of the nodes of a stable fibre with the bound `δ ≤ 3g + n - 3`. -/
theorem node_enumeration :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty →
        ∃ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
          Function.Injective q ∧
          (∀ j, q j ∈ (F.obj b).val.curve.nodes) ∧
          (∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) ∧
          δ ≤ 3 * g + n - 3 ∧
          (∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
              x ∈ (F.obj b).val.curve.nodes) := by
  intro g n _ F b hne
  have hfin : (F.obj b).val.curve.nodes.Finite := (F.obj b).val.curve.nodes_finite
  obtain ⟨δ, q, hq⟩ := hfin.fin_embedding
  have hδ : (F.obj b).val.curve.nodes.ncard = δ := by
    rw [← hq, ← Set.image_univ, Set.ncard_image_of_injective _ q.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨δ, q, q.injective, fun j => hq ▸ mem_range_self j, fun x hx => ?_, ?_,
    not_mem_smoothLocus_iff_mem_nodes F b⟩
  · rw [← hq] at hx
    exact hx
  · rw [← hδ]
    exact ncard_nodes_le _ (F.obj b).property hne

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
