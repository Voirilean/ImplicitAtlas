import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.RemarkGraph

/-!
# Compact-cover Hausdorff graph closeness for fibre-identification lifts

Provides two compact-cover continuity lemmas analogous to `RemarkGraph.remark_graph_close`:
1. `graph_close_nonempty`: for `I ≠ ∅`, keeping `I`-graphs close in `gm_I` and remarking labels
   close for all `k ∈ K \ I` keeps the lifted `K`-graphs close in `gm_K`.
2. `graph_close_empty`: for `I = ∅`, keeping `Q`-graphs close in `gm_Q` and remarking labels
   close for all `k ∈ K` keeps the lifted `K`-graphs close in `gm_K`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GraphClose

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

/-- Abstract Hausdorff closeness for a family of maps on a compact metric set: if `S` and `K` are
ranges of `f_S` and `f_K`, and `K` is covered by finitely many balls `B(p, rad p / 2)` on which
`dist_dst (Φ_S x) (Φ_K p) < δ / 4` whenever `dist_src x p < rad p`, then `hausdorffEdist < δ`. -/
private lemma hausdorffEdist_lt_of_cover
    {Src Dst : Type} (mSrc : MetricSpace Src) (mDst : MetricSpace Dst)
    {A B : Type} (gA : A → Src) (gB : B → Src) (hA : A → Dst) (hB : B → Dst)
    {ι : Type} (t : Finset ι) (p : ι → Src) (q : ι → Dst) (rad : ι → ℝ)
    {δ δS : ℝ} (hδ : 0 < δ) (hδS : 0 < δS)
    (hcov : ∀ b : B, ∃ i ∈ t, @dist _ mSrc.toDist (gB b) (p i) < rad i / 2)
    (hδS_le : ∀ i ∈ t, δS ≤ rad i / 2)
    (hA_ctrl : ∀ i ∈ t, ∀ a : A, @dist _ mSrc.toDist (gA a) (p i) < rad i →
      @dist _ mDst.toDist (hA a) (q i) < δ / 4)
    (hB_ctrl : ∀ i ∈ t, ∀ b : B, @dist _ mSrc.toDist (gB b) (p i) < rad i →
      @dist _ mDst.toDist (hB b) (q i) < δ / 4)
    (hhd : letI := mSrc; EMetric.hausdorffEdist (Set.range gA) (Set.range gB) < ENNReal.ofReal δS) :
    letI := mDst; EMetric.hausdorffEdist (Set.range hA) (Set.range hB) < ENNReal.ofReal δ := by
  letI : MetricSpace Dst := mDst
  have hle : EMetric.hausdorffEdist (Set.range hA) (Set.range hB) ≤ ENNReal.ofReal (δ / 2) := by
    refine EMetric.hausdorffEdist_le_of_infEdist ?_ ?_
    · rintro _ ⟨a, rfl⟩
      have hex : ∃ b : B, @dist _ mSrc.toDist (gA a) (gB b) < δS := by
        letI : MetricSpace Src := mSrc
        have hinf : EMetric.infEdist (gA a) (Set.range gB) < ENNReal.ofReal δS :=
          lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem (mem_range_self a)) hhd
        obtain ⟨_, ⟨b, rfl⟩, hed⟩ := EMetric.infEdist_lt_iff.mp hinf
        rw [edist_dist] at hed
        exact ⟨b, (ENNReal.ofReal_lt_ofReal_iff hδS).mp hed⟩
      obtain ⟨b, hab⟩ := hex
      obtain ⟨i, hi, hbp⟩ := hcov b
      have hap : @dist _ mSrc.toDist (gA a) (p i) < rad i := by
        calc @dist _ mSrc.toDist (gA a) (p i)
            ≤ @dist _ mSrc.toDist (gA a) (gB b) + @dist _ mSrc.toDist (gB b) (p i) :=
              @dist_triangle _ mSrc.toPseudoMetricSpace _ _ _
          _ < δS + rad i / 2 := add_lt_add hab hbp
          _ ≤ rad i / 2 + rad i / 2 := add_le_add_right (hδS_le i hi) _
          _ = rad i := add_halves _
      have hbp' : @dist _ mSrc.toDist (gB b) (p i) < rad i := by
        have hpos : 0 < rad i := by linarith [hδS_le i hi]
        linarith
      have hd : dist (hA a) (hB b) < δ / 2 := by
        calc dist (hA a) (hB b)
            ≤ dist (hA a) (q i) + dist (q i) (hB b) := dist_triangle _ _ _
          _ = dist (hA a) (q i) + dist (hB b) (q i) := by rw [dist_comm (q i)]
          _ < δ / 4 + δ / 4 := add_lt_add (hA_ctrl i hi a hap) (hB_ctrl i hi b hbp')
          _ = δ / 2 := by ring
      refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨b, rfl⟩) ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hd)
    · rintro _ ⟨b, rfl⟩
      have hex : ∃ a : A, @dist _ mSrc.toDist (gB b) (gA a) < δS := by
        letI : MetricSpace Src := mSrc
        have hhd' : EMetric.hausdorffEdist (Set.range gB) (Set.range gA) < ENNReal.ofReal δS := by
          rwa [EMetric.hausdorffEdist_comm]
        have hinf : EMetric.infEdist (gB b) (Set.range gA) < ENNReal.ofReal δS :=
          lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem (mem_range_self b)) hhd'
        obtain ⟨_, ⟨a, rfl⟩, hed⟩ := EMetric.infEdist_lt_iff.mp hinf
        rw [edist_dist] at hed
        exact ⟨a, (ENNReal.ofReal_lt_ofReal_iff hδS).mp hed⟩
      obtain ⟨a, hba⟩ := hex
      obtain ⟨i, hi, hbp⟩ := hcov b
      have hap : @dist _ mSrc.toDist (gA a) (p i) < rad i := by
        calc @dist _ mSrc.toDist (gA a) (p i)
            ≤ @dist _ mSrc.toDist (gA a) (gB b) + @dist _ mSrc.toDist (gB b) (p i) :=
              @dist_triangle _ mSrc.toPseudoMetricSpace _ _ _
          _ = @dist _ mSrc.toDist (gB b) (gA a) + @dist _ mSrc.toDist (gB b) (p i) := by
              rw [@dist_comm _ mSrc.toPseudoMetricSpace (gA a)]
          _ < δS + rad i / 2 := add_lt_add hba hbp
          _ ≤ rad i / 2 + rad i / 2 := add_le_add_right (hδS_le i hi) _
          _ = rad i := add_halves _
      have hbp' : @dist _ mSrc.toDist (gB b) (p i) < rad i := by
        have hpos : 0 < rad i := by linarith [hδS_le i hi]
        linarith
      have hd : dist (hB b) (hA a) < δ / 2 := by
        calc dist (hB b) (hA a)
            ≤ dist (hB b) (q i) + dist (q i) (hA a) := dist_triangle _ _ _
          _ = dist (hB b) (q i) + dist (hA a) (q i) := by rw [dist_comm (q i)]
          _ < δ / 4 + δ / 4 := add_lt_add (hB_ctrl i hi b hbp') (hA_ctrl i hi a hap)
          _ = δ / 2 := by ring
      refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨a, rfl⟩) ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hd)
  exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))

set_option maxHeartbeats 2000000 in
/-- Nonempty-index graph closeness: given continuous fibre-identification germs `Ψ k` for
`k ∈ K \ I`, there exist open neighborhoods `O_k` of the center labels and a radius `δ_I > 0`
such that `gm_I`-close `I`-graphs lift to `gm_K`-close `K`-graphs. -/
theorem graph_close_nonempty {I K : Finset Idx} (hIK : I ⊆ K) (i₀ : ↥I)
    (gm_I : AN.GraphMetric (∀ i : ↥I, (data i.1).C) X)
    (gm_K : AN.GraphMetric (∀ k : ↥K, (data k.1).C) X)
    (Q : CurvePatch g (n + (data i₀.1).r))
    (u₀ : PartialHomeomorph (data i₀.1).C Q.T) (b₀ : Q.B)
    (a_I : StableThickened J β (FinFam data I))
    (ha_mem : ∀ w, a_I.1.φ i₀ w ∈ u₀.source)
    (ha_proj : ∀ w, Q.F.proj (u₀ (a_I.1.φ i₀ w)) = b₀)
    (y₀ : ∀ k : ↥(K \ I), Fin (data k.1).r → (Q.obj b₀).val.curve.C)
    (U' : ∀ k : ↥(K \ I), Set (PatchLabels Q (data k.1).r))
    (hU'_open : ∀ k, @IsOpen _ (Label.labelTop Q (data k.1).r) (U' k))
    (hU'_mem : ∀ k, (⟨b₀, y₀ k⟩ : PatchLabels Q (data k.1).r) ∈ U' k)
    (Ψ : ∀ k : ↥(K \ I), PatchLabels Q (data k.1).r × Q.T → (data k.1).C)
    (hΨ_cont : ∀ k, @ContinuousOn (PatchLabels Q (data k.1).r × Q.T) (data k.1).C
      (@instTopologicalSpaceProd _ _ (Label.labelTop Q (data k.1).r) _) _
      (Ψ k) (Label.domain (P := Q) (U' k)))
    {δ_K : ℝ} (hδ_K : 0 < δ_K) :
    ∃ (O_k : ∀ k : ↥(K \ I), Set (Q.B × (Fin (data k.1).r → Q.T))) (δ_I : ℝ),
      (∀ k, IsOpen (O_k k) ∧ (b₀, fun j => (Q.realise b₀ (y₀ k j)).val) ∈ O_k k) ∧
      0 < δ_I ∧
      ∀ (b : Q.B) (y : ∀ k : ↥(K \ I), Fin (data k.1).r → (Q.obj b).val.curve.C),
        (∀ k, (b, fun j => (Q.realise b (y k j)).val) ∈ O_k k) →
        (∀ k, (⟨b, y k⟩ : PatchLabels Q (data k.1).r) ∈ U' k) ∧
        ∀ (r : StableThickened J β (FinFam data I)),
          (∀ w, r.1.φ i₀ w ∈ u₀.source) →
          (∀ w, Q.F.proj (u₀ (r.1.φ i₀ w)) = b) →
          gm_I.hausdorffEdist r.1.image a_I.1.image < ENNReal.ofReal δ_I →
          gm_K.hausdorffEdist
            (Set.range fun w : r.1.domain.curve.C =>
              ((fun k : ↥K =>
                if hk : k.1 ∈ I then r.1.φ ⟨k.1, hk⟩ w
                else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
                  (⟨b, y ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (r.1.φ i₀ w))),
                r.1.u w))
            (Set.range fun w : a_I.1.domain.curve.C =>
              ((fun k : ↥K =>
                if hk : k.1 ∈ I then a_I.1.φ ⟨k.1, hk⟩ w
                else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
                  (⟨b₀, y₀ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (a_I.1.φ i₀ w))),
                a_I.1.u w)) <
            ENNReal.ofReal δ_K := by
  classical
  -- Unpack `U' k` in `Q.B × (Fin r → Q.T)`
  have hU'_prod : ∀ k : ↥(K \ I), ∃ S : Set (Q.B × (Fin (data k.1).r → Q.T)),
      IsOpen S ∧ (fun z : PatchLabels Q (data k.1).r =>
        (z.1, fun j => (Q.realise z.1 (z.2 j)).val)) ⁻¹' S = U' k := fun k =>
    isOpen_induced_iff.mp (hU'_open k)
  choose S₀ hS₀_open hS₀_eq using hU'_prod
  let qpt : a_I.1.domain.curve.C → (∀ k : ↥K, (data k.1).C) × X := fun w =>
    ((fun k : ↥K =>
      if hk : k.1 ∈ I then a_I.1.φ ⟨k.1, hk⟩ w
      else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
        (⟨b₀, y₀ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (a_I.1.φ i₀ w))),
      a_I.1.u w)
  let ppt : a_I.1.domain.curve.C → (∀ i : ↥I, (data i.1).C) × X := fun w =>
    ((fun i : ↥I => a_I.1.φ i w), a_I.1.u w)
  have hlocal : ∀ w : a_I.1.domain.curve.C,
      ∃ (S : ∀ k : ↥(K \ I), Set (Q.B × (Fin (data k.1).r → Q.T))) (rad : ℝ),
        (∀ k, IsOpen (S k) ∧ (b₀, fun j => (Q.realise b₀ (y₀ k j)).val) ∈ S k) ∧
        0 < rad ∧
        ∀ (b : Q.B) (y : ∀ k : ↥(K \ I), Fin (data k.1).r → (Q.obj b).val.curve.C),
          (∀ k, (b, fun j => (Q.realise b (y k j)).val) ∈ S k) →
          ∀ (c : ∀ i : ↥I, (data i.1).C) (x : X),
            c i₀ ∈ u₀.source → Q.F.proj (u₀ (c i₀)) = b →
            @dist _ gm_I.metric.toDist (c, x) (ppt w) < rad →
            @dist _ gm_K.metric.toDist
              ((fun k : ↥K =>
                if hk : k.1 ∈ I then c ⟨k.1, hk⟩
                else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
                  (⟨b, y ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (c i₀))), x)
              (qpt w) < δ_K / 4 := by
    intro w
    have hball_K : @IsOpen ((∀ k : ↥K, (data k.1).C) × X) inferInstance
        (@Metric.ball _ gm_K.metric.toPseudoMetricSpace (qpt w) (δ_K / 4)) := by
      rw [← gm_K.compatible]
      exact @Metric.isOpen_ball _ gm_K.metric.toPseudoMetricSpace _ _
    have hcenter_K : qpt w ∈ @Metric.ball _ gm_K.metric.toPseudoMetricSpace (qpt w) (δ_K / 4) :=
      @Metric.mem_ball_self _ gm_K.metric.toPseudoMetricSpace _ _ (by linarith)
    obtain ⟨V_C, V_X, hVC_open, hVX_open, hqC, hqX, hVCX_sub⟩ :=
      isOpen_prod_iff.mp hball_K (qpt w).1 (qpt w).2 hcenter_K
    obtain ⟨Vk, hVk, hVk_sub⟩ := isOpen_pi_iff'.mp hVC_open (qpt w).1 hqC
    -- For each `k ∈ K \ I`, pull back `Vk k` along `Ψ k` at `(⟨b₀, y₀ k⟩, u₀ (a_I.1.φ i₀ w))`
    have hpull : ∀ k : ↥(K \ I),
        ∃ (Sk : Set (Q.B × (Fin (data k.1).r → Q.T))) (Tk : Set Q.T),
          IsOpen Sk ∧ (b₀, fun j => (Q.realise b₀ (y₀ k j)).val) ∈ Sk ∧ Sk ⊆ S₀ k ∧
          IsOpen Tk ∧ u₀ (a_I.1.φ i₀ w) ∈ Tk ∧
          ∀ (b : Q.B) (y : Fin (data k.1).r → (Q.obj b).val.curve.C) (pt : Q.T),
            (b, fun j => (Q.realise b (y j)).val) ∈ Sk → pt ∈ Tk → Q.F.proj pt = b →
            Ψ k (⟨b, y⟩, pt) ∈ Vk ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩ := by
      intro k
      letI : TopologicalSpace (PatchLabels Q (data k.1).r) := Label.labelTop Q (data k.1).r
      have hkI : k.1 ∉ I := (Finset.mem_sdiff.mp k.2).2
      have hk_mem : Ψ k (⟨b₀, y₀ k⟩, u₀ (a_I.1.φ i₀ w)) ∈ Vk ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩ := by
        have h := (hVk ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩).2
        dsimp only [qpt] at h
        rwa [dif_neg hkI] at h
      have hdom : ((⟨b₀, y₀ k⟩ : PatchLabels Q (data k.1).r), u₀ (a_I.1.φ i₀ w)) ∈
          Label.domain (P := Q) (U' k) := ⟨hU'_mem k, ha_proj w⟩
      have hpre := hΨ_cont k _ hdom
        ((hVk ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩).1.mem_nhds hk_mem)
      obtain ⟨N, hN_nhds, hN_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
      obtain ⟨VL, hVL_nhds, VT, hVT_nhds, hVLT_sub⟩ := mem_nhds_prod_iff.mp hN_nhds
      have hVL_open : IsOpen (interior VL ∩ U' k) := isOpen_interior.inter (hU'_open k)
      have hVL_mem : (⟨b₀, y₀ k⟩ : PatchLabels Q (data k.1).r) ∈ interior VL ∩ U' k :=
        ⟨mem_interior_iff_mem_nhds.mpr hVL_nhds, hU'_mem k⟩
      obtain ⟨Sk_raw, hSk_open, hSk_eq⟩ := isOpen_induced_iff.mp hVL_open
      refine ⟨Sk_raw ∩ S₀ k, interior VT, hSk_open.inter (hS₀_open k),
        ⟨by rw [← hSk_eq] at hVL_mem; exact hVL_mem,
         by have h := hU'_mem k; rw [← hS₀_eq k] at h; exact h⟩,
        inter_subset_right, isOpen_interior, mem_interior_iff_mem_nhds.mpr hVT_nhds, ?_⟩
      intro b y pt hSk hpt hproj
      have hz_mem : (⟨b, y⟩ : PatchLabels Q (data k.1).r) ∈ interior VL ∩ U' k := by
        rw [← hSk_eq]; exact hSk.1
      exact hN_sub ⟨hVLT_sub ⟨interior_subset hz_mem.1, interior_subset hpt⟩, ⟨hz_mem.2, hproj⟩⟩
    choose Sk Tk hSk_open hSk_mem _ hTk_open hTk_mem hSk_maps using hpull
    -- Open neighborhood of `ppt w` in `(∀ i : ↥I, (data i.1).C) × X`
    let T_all : Set Q.T := ⋂ k : ↥(K \ I), Tk k
    have hTall_open : IsOpen T_all := isOpen_iInter_of_finite hTk_open
    have hTall_mem : u₀ (a_I.1.φ i₀ w) ∈ T_all := mem_iInter.mpr hTk_mem
    let Vi₀_extra : Set (data i₀.1).C := u₀.source ∩ u₀ ⁻¹' T_all
    have hVi₀_open : IsOpen Vi₀_extra := u₀.continuousOn.isOpen_inter_preimage u₀.open_source hTall_open
    let W_I : Set ((∀ i : ↥I, (data i.1).C) × X) :=
      ({c : ∀ i : ↥I, (data i.1).C |
        (∀ i : ↥I, c i ∈ Vk (inclEmb hIK i)) ∧ c i₀ ∈ Vi₀_extra}) ×ˢ V_X
    have hWI_open : @IsOpen ((∀ i : ↥I, (data i.1).C) × X)
        gm_I.metric.toUniformSpace.toTopologicalSpace W_I := by
      rw [gm_I.compatible]
      refine IsOpen.prod ?_ hVX_open
      have h1 : IsOpen {c : ∀ i : ↥I, (data i.1).C | ∀ i : ↥I, c i ∈ Vk (inclEmb hIK i)} := by
        have heq : {c : ∀ i : ↥I, (data i.1).C | ∀ i : ↥I, c i ∈ Vk (inclEmb hIK i)} =
            ⋂ i : ↥I, (fun c : ∀ i : ↥I, (data i.1).C => c i) ⁻¹' Vk (inclEmb hIK i) := by
          ext c; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i => (hVk (inclEmb hIK i)).1.preimage (continuous_apply i)
      exact h1.inter (hVi₀_open.preimage (continuous_apply i₀))
    have hw_WI : ppt w ∈ W_I := by
      refine ⟨⟨fun i => ?_, ⟨ha_mem w, hTall_mem⟩⟩, hqX⟩
      simpa [qpt, ppt, inclEmb, i.2] using (hVk (inclEmb hIK i)).2
    obtain ⟨rad, hrad_pos, hrad_sub⟩ :=
      (@Metric.isOpen_iff _ gm_I.metric.toPseudoMetricSpace _).mp hWI_open _ hw_WI
    refine ⟨Sk, rad, fun k => ⟨hSk_open k, hSk_mem k⟩, hrad_pos, ?_⟩
    intro b y hS c x hcu hproj hdist
    have hmem := hrad_sub hdist
    refine hVCX_sub ⟨hVk_sub fun k _ => ?_, hmem.2⟩
    by_cases hk : k.1 ∈ I
    · simp only [dif_pos hk]
      exact hmem.1.1 ⟨k.1, hk⟩
    · simp only [dif_neg hk]
      exact hSk_maps ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩ b (y _) (u₀ (c i₀))
        (hS _) (mem_iInter.mp hmem.1.2.2 _) hproj
  choose Sw radw hSw hradw_pos hdist_w using hlocal
  haveI : CompactSpace a_I.1.domain.curve.C := a_I.1.domain.curve.compactSpace_C
  have hppt_cont : Continuous ppt :=
    (continuous_pi (ChartSeparated.Basic.continuous_identification a_I.1)).prod_mk
      (a_I.1.domain.curve.isQuotientMap.continuous_iff.mpr a_I.1.smooth.continuous)
  let Ocov : a_I.1.domain.curve.C → Set a_I.1.domain.curve.C := fun w =>
    {w' | @dist _ gm_I.metric.toDist (ppt w') (ppt w) < radw w / 2}
  have hOcov_open : ∀ w, IsOpen (Ocov w) := fun w => by
    have hball : @IsOpen ((∀ i : ↥I, (data i.1).C) × X) inferInstance
        (@Metric.ball _ gm_I.metric.toPseudoMetricSpace (ppt w) (radw w / 2)) := by
      rw [← gm_I.compatible]
      exact @Metric.isOpen_ball _ gm_I.metric.toPseudoMetricSpace _ _
    exact hball.preimage hppt_cont
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover Ocov hOcov_open
    (fun w _ => mem_iUnion.mpr ⟨w, by
      show @dist _ gm_I.metric.toDist (ppt w) (ppt w) < radw w / 2
      rw [@dist_self _ gm_I.metric.toPseudoMetricSpace]
      exact half_pos (hradw_pos w)⟩)
  let O_k : ∀ k : ↥(K \ I), Set (Q.B × (Fin (data k.1).r → Q.T)) := fun k =>
    S₀ k ∩ ⋂ w ∈ t, Sw w k
  let δ_I : ℝ := if ht : t.Nonempty then t.inf' ht (fun w => radw w / 2) else 1
  have hδI_pos : 0 < δ_I := by
    dsimp only [δ_I]
    split_ifs with ht
    · exact (Finset.lt_inf'_iff ht).mpr fun w _ => half_pos (hradw_pos w)
    · exact one_pos
  refine ⟨O_k, δ_I, fun k =>
    ⟨(hS₀_open k).inter (isOpen_biInter_finset fun w _ => (hSw w k).1),
     ⟨by have h := hU'_mem k; rw [← hS₀_eq k] at h; exact h,
      mem_iInter₂.mpr fun w _ => (hSw w k).2⟩⟩, hδI_pos, ?_⟩
  intro b y hO
  refine ⟨fun k => by rw [← hS₀_eq k]; exact (hO k).1, fun r hrmem hrproj hhd => ?_⟩
  have hcov : ∀ w' : a_I.1.domain.curve.C, ∃ w ∈ t,
      @dist _ gm_I.metric.toDist (ppt w') (ppt w) < radw w / 2 := fun w' =>
    by simpa [Ocov] using mem_iUnion₂.mp (ht_cov (mem_univ w'))
  have hδI_le : ∀ w ∈ t, δ_I ≤ radw w / 2 := fun w hw => by
    dsimp only [δ_I]
    rw [dif_pos ⟨w, hw⟩]
    exact Finset.inf'_le _ hw
  exact hausdorffEdist_lt_of_cover gm_I.metric gm_K.metric
    (fun w : r.1.domain.curve.C => ((fun i => r.1.φ i w), r.1.u w)) ppt
    (fun w : r.1.domain.curve.C =>
      ((fun k : ↥K =>
        if hk : k.1 ∈ I then r.1.φ ⟨k.1, hk⟩ w
        else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
          (⟨b, y ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (r.1.φ i₀ w))), r.1.u w))
    qpt t ppt qpt radw hδ_K hδI_pos hcov hδI_le
    (fun w hw a ha => hdist_w w b y (fun k => mem_iInter₂.mp (hO k).2 w hw)
      (fun i => r.1.φ i a) (r.1.u a) (hrmem a) (hrproj a) ha)
    (fun w hw w' hw' => hdist_w w b₀ y₀ (fun k => (hSw w k).2)
      (fun i => a_I.1.φ i w') (a_I.1.u w') (ha_mem w') (ha_proj w') hw')
    hhd

set_option maxHeartbeats 2000000 in
omit [DecidableEq Idx] in
/-- Empty-index graph closeness: given continuous fibre-identification germs `Ψ k` for all `k ∈ K`
on a rigidifying curve patch `Q`, there exist open `U_Q ∋ q₀`, open `W_kj`, and `δ_Q > 0` such that
`gm_Q`-close graphs lift to `gm_K`-close `K`-graphs. -/
theorem graph_close_empty {K : Finset Idx} {ℓ : ℕ}
    (Q : CurvePatch g (n + ℓ)) (q₀ : Q.B)
    (gm_Q : AN.GraphMetric Q.T X)
    (gm_K : AN.GraphMetric (∀ k : ↥K, (data k.1).C) X)
    (u₀ : Q.F.fibre q₀ → X) (hu₀_cont : Continuous u₀)
    (y₀ : ∀ k : ↥K, Fin (data k.1).r → (Q.obj q₀).val.curve.C)
    (U' : ∀ k : ↥K, Set (PatchLabels Q (data k.1).r))
    (hU'_open : ∀ k, @IsOpen _ (Label.labelTop Q (data k.1).r) (U' k))
    (hU'_mem : ∀ k, (⟨q₀, y₀ k⟩ : PatchLabels Q (data k.1).r) ∈ U' k)
    (Ψ : ∀ k : ↥K, PatchLabels Q (data k.1).r × Q.T → (data k.1).C)
    (hΨ_cont : ∀ k, @ContinuousOn (PatchLabels Q (data k.1).r × Q.T) (data k.1).C
      (@instTopologicalSpaceProd _ _ (Label.labelTop Q (data k.1).r) _) _
      (Ψ k) (Label.domain (P := Q) (U' k)))
    {δ_K : ℝ} (hδ_K : 0 < δ_K) :
    ∃ (U_Q : Set Q.B) (W_kj : ∀ k : ↥K, Fin (data k.1).r → Set Q.T) (δ_Q : ℝ),
      IsOpen U_Q ∧ q₀ ∈ U_Q ∧
      (∀ k j, IsOpen (W_kj k j) ∧ (Q.realise q₀ (y₀ k j)).val ∈ W_kj k j) ∧
      0 < δ_Q ∧
      ∀ (q : Q.B), q ∈ U_Q →
        ∀ (y : ∀ k : ↥K, Fin (data k.1).r → (Q.obj q).val.curve.C),
          (∀ k j, (Q.realise q (y k j)).val ∈ W_kj k j) →
          (∀ k, (⟨q, y k⟩ : PatchLabels Q (data k.1).r) ∈ U' k) ∧
          ∀ (u : Q.F.fibre q → X),
            gm_Q.hausdorffEdist
              (Set.range fun w : Q.F.fibre q => (w.1, u w))
              (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ_Q →
            gm_K.hausdorffEdist
              (Set.range fun w : Q.F.fibre q => ((fun k : ↥K => Ψ k (⟨q, y k⟩, w.1)), u w))
              (Set.range fun w : Q.F.fibre q₀ => ((fun k : ↥K => Ψ k (⟨q₀, y₀ k⟩, w.1)), u₀ w)) <
              ENNReal.ofReal δ_K := by
  classical
  have unpack_label : ∀ (k : ↥K) (V : Set (PatchLabels Q (data k.1).r)),
      @IsOpen _ (Label.labelTop Q (data k.1).r) V → (⟨q₀, y₀ k⟩ : PatchLabels Q (data k.1).r) ∈ V →
      ∃ (U_B : Set Q.B) (W : Fin (data k.1).r → Set Q.T),
        IsOpen U_B ∧ q₀ ∈ U_B ∧
        (∀ j, IsOpen (W j) ∧ (Q.realise q₀ (y₀ k j)).val ∈ W j) ∧
        ∀ (q : Q.B) (y : Fin (data k.1).r → (Q.obj q).val.curve.C),
          q ∈ U_B → (∀ j, (Q.realise q (y j)).val ∈ W j) →
          (⟨q, y⟩ : PatchLabels Q (data k.1).r) ∈ V := by
    intro k V hV hzV
    obtain ⟨S_prod, hS_open, hS_eq⟩ := isOpen_induced_iff.mp hV
    have hmem : (q₀, fun j => (Q.realise q₀ (y₀ k j)).val) ∈ S_prod := by
      rw [← hS_eq] at hzV; exact hzV
    obtain ⟨U_B, W_pi, hUB_open, hWpi_open, hq₀_UB, hy₀_Wpi, hsub⟩ :=
      isOpen_prod_iff.mp hS_open _ _ hmem
    obtain ⟨W, hW, hWsub⟩ := isOpen_pi_iff'.mp hWpi_open _ hy₀_Wpi
    refine ⟨U_B, W, hUB_open, hq₀_UB, hW, fun q y hq hy => ?_⟩
    rw [← hS_eq]
    exact hsub ⟨hq, hWsub fun j _ => hy j⟩
  choose U_B₀ W₀ hUB₀_open hq₀_UB₀ hW₀_prop hUW₀_sub using
    fun k => unpack_label k (U' k) (hU'_open k) (hU'_mem k)
  let qpt : Q.F.fibre q₀ → (∀ k : ↥K, (data k.1).C) × X :=
    fun p => ((fun k : ↥K => Ψ k (⟨q₀, y₀ k⟩, p.1)), u₀ p)
  have hlocal : ∀ p : Q.F.fibre q₀,
      ∃ (U_B : Set Q.B) (W : ∀ k : ↥K, Fin (data k.1).r → Set Q.T) (rad : ℝ),
        IsOpen U_B ∧ q₀ ∈ U_B ∧
        (∀ k j, IsOpen (W k j) ∧ (Q.realise q₀ (y₀ k j)).val ∈ W k j) ∧
        0 < rad ∧
        ∀ (q : Q.B) (y : ∀ k : ↥K, Fin (data k.1).r → (Q.obj q).val.curve.C),
          q ∈ U_B → (∀ k j, (Q.realise q (y k j)).val ∈ W k j) →
          ∀ (pt : Q.T) (x : X), Q.F.proj pt = q →
            @dist _ gm_Q.metric.toDist (pt, x) (p.1, u₀ p) < rad →
            @dist _ gm_K.metric.toDist
              ((fun k : ↥K => Ψ k (⟨q, y k⟩, pt)), x) (qpt p) < δ_K / 4 := by
    intro p
    have hball_K : @IsOpen ((∀ k : ↥K, (data k.1).C) × X) inferInstance
        (@Metric.ball _ gm_K.metric.toPseudoMetricSpace (qpt p) (δ_K / 4)) := by
      rw [← gm_K.compatible]
      exact @Metric.isOpen_ball _ gm_K.metric.toPseudoMetricSpace _ _
    have hcenter_K : qpt p ∈ @Metric.ball _ gm_K.metric.toPseudoMetricSpace (qpt p) (δ_K / 4) :=
      @Metric.mem_ball_self _ gm_K.metric.toPseudoMetricSpace _ _ (by linarith)
    obtain ⟨V_C, V_X, hVC_open, hVX_open, hqC, hqX, hVCX_sub⟩ :=
      isOpen_prod_iff.mp hball_K (qpt p).1 (qpt p).2 hcenter_K
    obtain ⟨Vk, hVk, hVk_sub⟩ := isOpen_pi_iff'.mp hVC_open (qpt p).1 hqC
    have hpull : ∀ k : ↥K,
        ∃ (UBk : Set Q.B) (Wk : Fin (data k.1).r → Set Q.T) (Tk : Set Q.T),
          IsOpen UBk ∧ q₀ ∈ UBk ∧
          (∀ j, IsOpen (Wk j) ∧ (Q.realise q₀ (y₀ k j)).val ∈ Wk j) ∧
          IsOpen Tk ∧ p.1 ∈ Tk ∧
          ∀ (q : Q.B) (y : Fin (data k.1).r → (Q.obj q).val.curve.C) (pt : Q.T),
            q ∈ UBk → (∀ j, (Q.realise q (y j)).val ∈ Wk j) → pt ∈ Tk → Q.F.proj pt = q →
            Ψ k (⟨q, y⟩, pt) ∈ Vk k := by
      intro k
      letI : TopologicalSpace (PatchLabels Q (data k.1).r) := Label.labelTop Q (data k.1).r
      have hdom : ((⟨q₀, y₀ k⟩ : PatchLabels Q (data k.1).r), p.1) ∈
          Label.domain (P := Q) (U' k) := ⟨hU'_mem k, p.2⟩
      have hpre := hΨ_cont k _ hdom ((hVk k).1.mem_nhds (hVk k).2)
      obtain ⟨N, hN_nhds, hN_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
      obtain ⟨VL, hVL_nhds, VT, hVT_nhds, hVLT_sub⟩ := mem_nhds_prod_iff.mp hN_nhds
      have hVL_open : IsOpen (interior VL ∩ U' k) := isOpen_interior.inter (hU'_open k)
      have hVL_mem : (⟨q₀, y₀ k⟩ : PatchLabels Q (data k.1).r) ∈ interior VL ∩ U' k :=
        ⟨mem_interior_iff_mem_nhds.mpr hVL_nhds, hU'_mem k⟩
      obtain ⟨UBk, Wk, hUBk_open, hq₀_UBk, hWk_prop, hUWk_sub⟩ :=
        unpack_label k _ hVL_open hVL_mem
      refine ⟨UBk, Wk, interior VT, hUBk_open, hq₀_UBk, hWk_prop, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hVT_nhds, ?_⟩
      intro q y pt hq hy hpt hproj
      have hz_mem := hUWk_sub q y hq hy
      exact hN_sub ⟨hVLT_sub ⟨interior_subset hz_mem.1, interior_subset hpt⟩, ⟨hz_mem.2, hproj⟩⟩
    choose UBk Wk Tk hUBk_open hq₀_UBk hWk_prop hTk_open hp_Tk hmaps using hpull
    have hVTX_open : @IsOpen (Q.T × X) gm_Q.metric.toUniformSpace.toTopologicalSpace
        ((⋂ k : ↥K, Tk k) ×ˢ V_X) := by
      rw [gm_Q.compatible]
      exact (isOpen_iInter_of_finite hTk_open).prod hVX_open
    have hp_VTX : (p.1, u₀ p) ∈ (⋂ k : ↥K, Tk k) ×ˢ V_X := ⟨mem_iInter.mpr hp_Tk, hqX⟩
    obtain ⟨rad, hrad_pos, hrad_sub⟩ :=
      (@Metric.isOpen_iff (Q.T × X) gm_Q.metric.toPseudoMetricSpace _).mp hVTX_open _ hp_VTX
    refine ⟨⋂ k : ↥K, UBk k, Wk, rad, isOpen_iInter_of_finite hUBk_open, mem_iInter.mpr hq₀_UBk,
      hWk_prop, hrad_pos, ?_⟩
    intro q y hq hy pt x hproj hdist
    have hmem := hrad_sub hdist
    exact hVCX_sub ⟨hVk_sub fun k _ => hmaps k q (y k) pt (mem_iInter.mp hq k) (hy k)
      (mem_iInter.mp hmem.1 k) hproj, hmem.2⟩
  choose U_Bp Wp radp hUBp_open hq₀_UBp hWp_prop hradp_pos hdist_p using hlocal
  haveI : CompactSpace (Q.F.fibre q₀) := by
    haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
    rw [← isCompact_univ_iff, ← (Q.geom.norm q₀).onto.range_eq]
    exact isCompact_range (Q.geom.norm q₀).continuous
  let Ocov : Q.F.fibre q₀ → Set (Q.F.fibre q₀) := fun p =>
    {p' | @dist _ gm_Q.metric.toDist (p'.1, u₀ p') (p.1, u₀ p) < radp p / 2}
  have hOcov_open : ∀ p, IsOpen (Ocov p) := fun p => by
    have hball : @IsOpen (Q.T × X) inferInstance
        (@Metric.ball (Q.T × X) gm_Q.metric.toPseudoMetricSpace (p.1, u₀ p) (radp p / 2)) := by
      rw [← gm_Q.compatible]
      exact @Metric.isOpen_ball (Q.T × X) gm_Q.metric.toPseudoMetricSpace _ _
    exact hball.preimage (continuous_subtype_val.prod_mk hu₀_cont)
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover Ocov hOcov_open
    (fun p _ => mem_iUnion.mpr ⟨p, by
      show @dist _ gm_Q.metric.toDist (p.1, u₀ p) (p.1, u₀ p) < radp p / 2
      rw [@dist_self _ gm_Q.metric.toPseudoMetricSpace]
      exact half_pos (hradp_pos p)⟩)
  let U_Q : Set Q.B := (⋂ k : ↥K, U_B₀ k) ∩ ⋂ p ∈ t, U_Bp p
  let W_kj : ∀ k : ↥K, Fin (data k.1).r → Set Q.T := fun k j =>
    W₀ k j ∩ ⋂ p ∈ t, Wp p k j
  let δ_Q : ℝ := if ht : t.Nonempty then t.inf' ht (fun p => radp p / 2) else 1
  have hδQ_pos : 0 < δ_Q := by
    dsimp only [δ_Q]
    split_ifs with ht
    · exact (Finset.lt_inf'_iff ht).mpr fun p _ => half_pos (hradp_pos p)
    · exact one_pos
  refine ⟨U_Q, W_kj, δ_Q,
    (isOpen_iInter_of_finite hUB₀_open).inter (isOpen_biInter_finset fun p _ => hUBp_open p),
    ⟨mem_iInter.mpr hq₀_UB₀, mem_iInter₂.mpr fun p _ => hq₀_UBp p⟩,
    fun k j => ⟨(hW₀_prop k j).1.inter (isOpen_biInter_finset fun p _ => (hWp_prop p k j).1),
      ⟨(hW₀_prop k j).2, mem_iInter₂.mpr fun p _ => (hWp_prop p k j).2⟩⟩, hδQ_pos, ?_⟩
  intro q hq y hy
  refine ⟨fun k => hUW₀_sub k q (y k) (mem_iInter.mp hq.1 k) (fun j => (hy k j).1), fun u hhd => ?_⟩
  have hcov : ∀ p' : Q.F.fibre q₀, ∃ p ∈ t,
      @dist _ gm_Q.metric.toDist (p'.1, u₀ p') (p.1, u₀ p) < radp p / 2 := fun p' =>
    by simpa [Ocov] using mem_iUnion₂.mp (ht_cov (mem_univ p'))
  have hδQ_le : ∀ p ∈ t, δ_Q ≤ radp p / 2 := fun p hp => by
    dsimp only [δ_Q]
    rw [dif_pos ⟨p, hp⟩]
    exact Finset.inf'_le _ hp
  exact hausdorffEdist_lt_of_cover gm_Q.metric gm_K.metric
    (fun w : Q.F.fibre q => (w.1, u w)) (fun w : Q.F.fibre q₀ => (w.1, u₀ w))
    (fun w : Q.F.fibre q => ((fun k : ↥K => Ψ k (⟨q, y k⟩, w.1)), u w))
    qpt t (fun p => (p.1, u₀ p)) qpt radp hδ_K hδQ_pos hcov hδQ_le
    (fun p hp a ha => hdist_p p q y (mem_iInter₂.mp hq.2 p hp)
      (fun k j => mem_iInter₂.mp (hy k j).2 p hp) a.1 (u a) a.2 ha)
    (fun p hp b hb => hdist_p p q₀ y₀ (hq₀_UBp p) (fun k j => (hWp_prop p k j).2)
      b.1 (u₀ b) b.2 hb)
    hhd

end ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GraphClose
end
