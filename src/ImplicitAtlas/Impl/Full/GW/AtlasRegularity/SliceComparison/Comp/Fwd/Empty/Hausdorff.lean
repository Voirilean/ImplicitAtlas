import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Build

/-!
# Hausdorff Continuity Helpers (`B = ∅`)

Auxiliary lemmas for `Continuity.lean`:
- `total_realise_eq`: `R.total (R.realise c x).val = intoUniversal (R.obj c) x`.
- `smooth_of_not_node`: non-nodal points of a fibre lie in the smooth locus of `S.P.F`.
- `hausdorffDist_image_lt_of_compact`: continuous maps on an open neighborhood of a compact set
  are continuous with respect to Hausdorff distance on sets near that compact set.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

set_option maxHeartbeats 1600000

lemma total_realise_eq {g m : ℕ} (R : CurvePatch g m) (c : R.B)
    (x : (R.obj c).val.curve.C) :
    R.total (R.realise c x).val = intoUniversal (R.obj c) x := by
  have h : ∀ (b' : R.B) (_ : b' = c) (q : R.F.fibre b') (_ : q.val = (R.realise c x).val),
      Quotient.mk (UniversalCurve.setoid (markedRelation g m))
        ⟨R.obj b', (R.realise b').symm q⟩ = intoUniversal (R.obj c) x := by
    intro b' hb q hq
    subst hb
    rw [Subtype.ext hq, (R.realise b').symm_apply_apply]
    rfl
  exact h (R.F.proj (R.realise c x).val) (R.realise c x).property ⟨(R.realise c x).val, rfl⟩ rfl

lemma smooth_of_not_node {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : StableThickened J β α} (S : Slice a.val)
    {b : S.P.B} {x : (S.P.obj b).val.curve.C}
    (hx : x ∉ (S.P.obj b).val.curve.nodes) :
    (S.P.realise b x).val ∈
      S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
  by_contra hns
  obtain ⟨q₁, q₂, hne, hlifts⟩ := (S.P.geom.norm b).two_lifts (S.P.realise b x) hns
  let u₁ := (S.P.norm b).symm q₁
  let u₂ := (S.P.norm b).symm q₂
  have hu_ne : u₁ ≠ u₂ := fun h => hne (by simpa [u₁, u₂] using congrArg (S.P.norm b) h)
  have hν₁ : (S.P.obj b).val.curve.ν u₁ = x := by
    apply (S.P.realise b).injective
    rw [S.P.descent b u₁]
    simpa [u₁] using (hlifts q₁).mpr (Or.inl rfl)
  have hν₂ : (S.P.obj b).val.curve.ν u₂ = x := by
    apply (S.P.realise b).injective
    rw [S.P.descent b u₂]
    simpa [u₂] using (hlifts q₂).mpr (Or.inr rfl)
  exact hx ⟨u₁, u₂, hu_ne, hν₁, hν₂⟩

lemma exists_delta_hausdorff_image_lt {P Q : Type} {Y : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {gm : AN.GraphMetric P Q} {K Ω : Set (P × Q)} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    [MetricSpace Y] (Φ : P × Q → Y) (hΦ : ContinuousOn Φ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ENNReal, 0 < δ ∧
      ∀ A : Set (P × Q), A.Nonempty → K.Nonempty →
        @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace A K < δ →
        Metric.hausdorffDist (Φ '' A) (Φ '' K) < ε := by
  have hball_q : ∀ q ∈ K,
      ∃ rq : ENNReal, 0 < rq ∧
        ∀ q' ∈ @EMetric.ball _ gm.metric.toPseudoEMetricSpace q (rq + rq),
          dist (Φ q') (Φ q) < ε / 3 := by
    intro q hq
    have hca : @ContinuousAt _ _ gm.metric.toUniformSpace.toTopologicalSpace _ Φ q := by
      rw [gm.compatible]
      exact hΦ.continuousAt (hΩ.mem_nhds (hKΩ hq))
    have hnhds := hca (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0 < ε / 3)))
    obtain ⟨δq, hδq0, hδq_sub⟩ :=
      (@EMetric.mem_nhds_iff _ gm.metric.toPseudoEMetricSpace _ _).mp hnhds
    let rq : ENNReal := min (δq / 2) 1
    refine ⟨rq, lt_min (ENNReal.half_pos hδq0.ne') zero_lt_one, fun q' hq' => ?_⟩
    have h2 : rq + rq ≤ δq :=
      (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (ENNReal.add_halves δq)
    exact hδq_sub (lt_of_lt_of_le hq' h2)
  choose rq hrq0 hrq_est using hball_q
  have hcov : K ⊆ ⋃ q : K, @EMetric.ball _ gm.metric.toPseudoEMetricSpace q.1 (rq q.1 q.2) :=
    fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
      @EMetric.mem_ball_self _ gm.metric.toPseudoEMetricSpace _ _ (hrq0 q hq)⟩
  have hopen_cov : ∀ q : K,
      IsOpen (@EMetric.ball _ gm.metric.toPseudoEMetricSpace q.1 (rq q.1 q.2)) := fun q => by
    have h := @EMetric.isOpen_ball _ gm.metric.toPseudoEMetricSpace q.1 (rq q.1 q.2)
    rwa [gm.compatible] at h
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ hopen_cov hcov
  let δ : ENNReal := min (F.inf (fun q => rq q.1 q.2)) 1
  have hδ0 : 0 < δ :=
    lt_min ((Finset.lt_inf_iff (by simp : (0 : ENNReal) < ⊤)).mpr fun q _ => hrq0 q.1 q.2)
      zero_lt_one
  refine ⟨δ, hδ0, fun A _ _ hAK => ?_⟩
  letI : PseudoEMetricSpace (P × Q) := gm.metric.toPseudoEMetricSpace
  have hbound : ∀ (S₁ S₂ : Set (P × Q)),
      EMetric.hausdorffEdist S₁ S₂ < δ →
      (∀ q ∈ S₂, q ∈ K) ∨ (∀ q ∈ S₁, q ∈ K) →
      ∀ a ∈ S₁, ∃ b ∈ S₂, dist (Φ a) (Φ b) < 2 * ε / 3 := by
    intro S₁ S₂ hS₁₂ hside a ha
    have hinf := lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem ha) hS₁₂
    obtain ⟨b, hb, hab⟩ := EMetric.infEdist_lt_iff.mp hinf
    refine ⟨b, hb, ?_⟩
    rcases hside with hB | hA
    · obtain ⟨q, hqF, hbq⟩ := Set.mem_iUnion₂.mp (hF (hB b hb))
      have hδ_le : δ ≤ rq q.1 q.2 := (min_le_left _ _).trans (Finset.inf_le hqF)
      have haq : edist a q.1 < rq q.1 q.2 + rq q.1 q.2 :=
        calc edist a q.1 ≤ edist a b + edist b q.1 := edist_triangle _ _ _
          _ < δ + rq q.1 q.2 := ENNReal.add_lt_add hab hbq
          _ ≤ rq q.1 q.2 + rq q.1 q.2 := add_le_add_right hδ_le _
      have hbq2 : edist b q.1 < rq q.1 q.2 + rq q.1 q.2 := lt_of_lt_of_le hbq le_self_add
      calc dist (Φ a) (Φ b) ≤ dist (Φ a) (Φ q.1) + dist (Φ q.1) (Φ b) := dist_triangle _ _ _
        _ = dist (Φ a) (Φ q.1) + dist (Φ b) (Φ q.1) := by rw [dist_comm (Φ q.1)]
        _ < ε / 3 + ε / 3 := add_lt_add (hrq_est q.1 q.2 a haq) (hrq_est q.1 q.2 b hbq2)
        _ = 2 * ε / 3 := by ring
    · obtain ⟨q, hqF, haq⟩ := Set.mem_iUnion₂.mp (hF (hA a ha))
      have hδ_le : δ ≤ rq q.1 q.2 := (min_le_left _ _).trans (Finset.inf_le hqF)
      have hbq : edist b q.1 < rq q.1 q.2 + rq q.1 q.2 :=
        calc edist b q.1 ≤ edist b a + edist a q.1 := edist_triangle _ _ _
          _ = edist a b + edist a q.1 := by rw [edist_comm]
          _ < δ + rq q.1 q.2 := ENNReal.add_lt_add hab haq
          _ ≤ rq q.1 q.2 + rq q.1 q.2 := add_le_add_right hδ_le _
      have haq2 : edist a q.1 < rq q.1 q.2 + rq q.1 q.2 := lt_of_lt_of_le haq le_self_add
      calc dist (Φ a) (Φ b) ≤ dist (Φ a) (Φ q.1) + dist (Φ q.1) (Φ b) := dist_triangle _ _ _
        _ = dist (Φ a) (Φ q.1) + dist (Φ b) (Φ q.1) := by rw [dist_comm (Φ q.1)]
        _ < ε / 3 + ε / 3 := add_lt_add (hrq_est q.1 q.2 a haq2) (hrq_est q.1 q.2 b hbq)
        _ = 2 * ε / 3 := by ring
  have h1 : ∀ p ∈ Φ '' A, Metric.infDist p (Φ '' K) ≤ 2 * ε / 3 := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hbound A K hAK (Or.inl fun _ h => h) a ha
    exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem Φ hb)).trans hab.le
  have h2 : ∀ p ∈ Φ '' K, Metric.infDist p (Φ '' A) ≤ 2 * ε / 3 := by
    rintro _ ⟨a, ha, rfl⟩
    have hsymm : EMetric.hausdorffEdist K A < δ := by
      rw [EMetric.hausdorffEdist_comm]; exact hAK
    obtain ⟨b, hb, hab⟩ := hbound K A hsymm (Or.inr fun _ h => h) a ha
    exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem Φ hb)).trans hab.le
  have hle : Metric.hausdorffDist (Φ '' A) (Φ '' K) ≤ 2 * ε / 3 :=
    Metric.hausdorffDist_le_of_infDist (by linarith) h1 h2
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
