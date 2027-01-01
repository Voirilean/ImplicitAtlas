import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.AnnulusPullback

/-!
# Upper bound on `srcNorm` for `modelWeightedAtlasData`

Proves `XT3_GW_FREDHOLM_WEIGHTED_MODEL_SRC_NORM_UPPER`: for good `(g, w)`, on a neighbourhood of
`0 : g.D.P`, the canonical embedding `A.srcMap w` satisfies
`srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖` for some `C₂ > 0`.
-/

noncomputable section
open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Monotonicity of `chartWeakCovWord` under restriction to any subset `V ⊆ U`. -/
lemma chartWeakCovWord_mono {ι : Type} [Fintype ι] {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f g → chartWeakCovWord V 0 w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: _, _, _, ⟨h, hw, hd⟩ =>
    ⟨h, chartWeakCovWord_mono hVU hw, cov_iff.2 fun i => chartWeakDeriv_mono hVU (cov_iff.1 hd i)⟩

/-- Monotonicity of `chartSobolevNormVec` under restriction to any subset `V ⊆ U`. -/
lemma chartSobolevNormVec_mono {ι : Type} [Fintype ι] {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    chartSobolevNormVec V k 2 f ≤ chartSobolevNormVec U k 2 f := by
  unfold chartSobolevNormVec
  refine Finset.sum_le_sum fun i _ => ?_
  unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  obtain ⟨G₀, hG₀⟩ := hf i
  have hU_fin : (⨅ G, ⨅ (_ : HasChartWeakJet U k 2 (fun y => f y i) G),
      chartJetNormPow U k 2 G) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf₂_le G₀ hG₀)
    unfold chartJetNormPow
    rw [ENNReal.sum_ne_top]
    intro ab hab
    have hmem := (hG₀ ab hab).2
    have hlt := hmem.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt ⊢
    intro htop
    have htop' : ∫⁻ y in U, ‖G₀ ab y‖ₑ ^ (2 : ℝ) = ⊤ := by
      simpa [enorm_eq_nnnorm] using htop
    rw [htop', ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  refine ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by rw [h2]; positivity) hU_fin)
    (ENNReal.rpow_le_rpow ?_ (by rw [h2]; positivity))
  refine le_iInf₂ fun G hG => ?_
  have hGV : HasChartWeakJet V k 2 (fun y => f y i) G := fun ab hab =>
    ⟨chartWeakDerivWord_mono hVU _ (hG ab hab).1,
      (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  refine (iInf₂_le G hGV).trans ?_
  exact Finset.sum_le_sum fun ab _ => lintegral_mono_set hVU

/-- Nonnegativity of `s` from `HasPieceNormSq r 0 k δ c f s`. -/
lemma hasPieceNormSq_nonneg {ι : Type} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (hp : HasPieceNormSq r 0 k δ c f s) : 0 ≤ s ∧ frameNormSq c ≤ s := by
  obtain ⟨H, _, _, hs⟩ := piece_elim hp
  have hmeas : MeasurableSet r.period := by
    have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    rcases r with t | t | ⟨t₁, t₂⟩ <;>
      exact (measurableSet_le measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
          (by first | exact measurableSet_le measurable_const h1.measurable
                    | exact measurableSet_le h1.measurable measurable_const
                    | exact (measurableSet_le measurable_const h1.measurable).inter
                        (measurableSet_le h1.measurable measurable_const)))
  have h1 : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∫ y in r.period, jE k H y * Real.exp (2 * δ * r.distance y) :=
    setIntegral_nonneg hmeas fun y _ => mul_nonneg (jE_nonneg k H y) (Real.exp_pos _).le
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `r` from `CompactSq k f r`. -/
lemma compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r := by
  obtain ⟨_, H, _, _, hr⟩ := compactSq_elim h
  rw [hr]
  exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ => jE_nonneg k H y

/-- Nonnegativity of `r` from `CylSq true k δ a f v r`. -/
lemma cylSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r : ℝ}
    (h : CylSq true k δ a f v r) : 0 ≤ r := by
  unfold CylSq at h
  simp only [↓reduceIte] at h
  split_ifs at h with ha
  · rcases h with ⟨x, y, hx, hy, rfl⟩
    exact add_nonneg (hasPieceNormSq_nonneg hx.2.2.2).1 (hasPieceNormSq_nonneg hy.2.2.2).1
  · rcases h with ⟨c, hc⟩
    exact (hasPieceNormSq_nonneg hc.2.2.2).1

/-- Target theorem: upper bound `srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖` near `0`. -/
theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := modelWeightedAtlasData hg hp
        ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ξ,
          srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖ := by
  intro I _ g w hg hw
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hk1 : 1 ≤ g.D.k := by omega
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hw.2.2.2.2.2] with p hwp hp
  have hsp : w.SpacesAt p := hwp.1
  let A := modelWeightedAtlasData hg hp
  let ι := G.UnitFrame (I := I)
  have hnode := hg.2.2.1.2 p hp
  -- 1. Core chart uniform constant
  let C_core : ℝ := (Fintype.card ι : ℝ) * Real.sqrt ((chartMultiIndices g.D.k).card : ℝ)
  -- 2. Node disc annulus constant (same geometry for all node ends)
  obtain ⟨C_node, hC_node0, hnode_ann⟩ := annulus_chartSobolevNormVec_le (ι := ι)
    (r := CylinderRegion.positive 0) (a := 1 / 16) (s_lo := 1 / 8) (s_hi := 2) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun y hy1 _ => by change 0 < y 1; linarith)
    (fun y hy0 hy1 hy2 _ => ⟨hy0, hy1, by linarith⟩)
    (fun y hy => by simp [CylinderRegion.distance]; exact hy.2.2)
    hk1 hδ0
  -- 3. Neck annulus constants (one per smoothed node j)
  have hneck_ex : ∀ j : {j : Fin g.D.N // p.1 j ≠ 0},
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {c : ι → ℝ} {f g_chart : PlaneCoord → ι → ℝ} {s : ℝ},
          IsPeriodicIn (CylinderRegion.finite 0 (6 * length (p.1 j.1))) f →
          HasPieceNormSq (CylinderRegion.finite 0 (6 * length (p.1 j.1))) 0 g.D.k g.D.δ c f s →
          (∀ y : PlaneCoord, 1 / 16 < y 1 → y 1 < 6 * length (p.1 j.1) - 1 / 16 →
            g_chart (endToDisc y) = f y) →
          IsChartSobolevVec {z | Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) < ‖z‖ ∧
              ‖z‖ < Real.exp (-(1 / 8))} g.D.k 2 g_chart ∧
            chartSobolevNormVec {z | Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) < ‖z‖ ∧
              ‖z‖ < Real.exp (-(1 / 8))} g.D.k 2 g_chart ≤ C * Real.sqrt s := fun j => by
    have hL : 4 < length (p.1 j.1) := (hnode.2.2 j.1).1 j.2
    exact annulus_chartSobolevNormVec_le (ι := ι)
      (r := CylinderRegion.finite 0 (6 * length (p.1 j.1)))
      (a := 1 / 16) (s_lo := 1 / 8) (s_hi := 6 * length (p.1 j.1) - 1 / 8)
      (b := 6 * length (p.1 j.1) - 1 / 16)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
      (fun y hy1 hy2 => ⟨by linarith, by linarith⟩)
      (fun y hy0 hy1 hy2 hy3 => ⟨hy0, hy1, by linarith, by linarith⟩)
      (fun y hy => by simp [CylinderRegion.distance]; exact ⟨hy.2.2.1, by linarith [hy.2.2.2]⟩)
      hk1 hδ0
  choose C_neck hC_neck0 hneck_ann using hneck_ex
  -- 4. End constant + remainder constant
  let C_end : ℝ := (Fintype.card ι : ℝ) +
    (Fintype.card ι : ℝ) * (2 : ℝ) ^ g.D.k * Real.sqrt ((chartMultiIndices g.D.k).card : ℝ)
  let C_chart : ModelChart g p → ℝ := fun a =>
    match a with
    | .inl _ => C_core
    | .inr (.inl _) => C_node
    | .inr (.inr j) => C_neck j
  let C₂ : ℝ := (∑ a : ModelChart g p, C_chart a) + (Fintype.card (NodeEnd g p) : ℝ) * C_end + 1
  have hC₂_pos : 0 < C₂ := by
    have h1 : 0 ≤ ∑ a : ModelChart g p, C_chart a := Finset.sum_nonneg fun a _ => by
      rcases a with i | e | j
      · dsimp [C_chart, C_core]; positivity
      · exact hC_node0
      · exact hC_neck0 j
    have h2 : 0 ≤ (Fintype.card (NodeEnd g p) : ℝ) * C_end := by dsimp [C_end]; positivity
    dsimp [C₂]; linarith
  refine ⟨C₂, hC₂_pos, fun ξ => ?_⟩
  have hsq : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hsp.2.2.1 ξ.1
  obtain ⟨_, a_sq, b_sq, ha_sq, hb_sq, hsum_sq⟩ := hsq
  have ha_le : ∀ i, a_sq i ≤ ‖ξ.1‖ ^ 2 := fun i => by
    have h1 : a_sq i ≤ ∑ l, a_sq l :=
      Finset.single_le_sum (fun l _ => compactSq_nonneg (ha_sq l)) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, b_sq j := Finset.sum_nonneg fun j _ => cylSq_nonneg (hb_sq j)
    linarith [sq_nonneg ‖w.coeff p ξ.1‖]
  have hb_le : ∀ j, b_sq j ≤ ‖ξ.1‖ ^ 2 := fun j => by
    have h1 : b_sq j ≤ ∑ l, b_sq l :=
      Finset.single_le_sum (fun l _ => cylSq_nonneg (hb_sq l)) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i, a_sq i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha_sq i)
    linarith [sq_nonneg ‖w.coeff p ξ.1‖]
  have hchart_bound : ∀ a : ModelChart g p,
      chartSobolevNormVec (A.dummyData.puncturedCore a) g.D.k 2 ((A.srcMap w ξ).1 a) ≤
        C_chart a * ‖ξ.1‖ := by
    intro a
    rcases a with i | e | j
    · -- Core chart
      obtain ⟨_, H, hH, hint, ha_eq⟩ := compactSq_elim (ha_sq i)
      have hpc_sub : A.dummyData.puncturedCore (.inl i) ⊆ disk 1 := fun y hy => hy.1
      have hfun_eq : ∀ y ∈ disk 1, (A.srcMap w ξ).1 (.inl i) y = g.coreField p (w.fld p ξ.1) i y := by
        intro y hy
        have hy2 : y ∈ (modelChart hg hp (.inl i)).target := Metric.ball_subset_ball (by norm_num) hy
        change g.frame i ((modelChart hg hp (.inl i)) ((modelChart hg hp (.inl i)).symm y))
            (w.fld p ξ.1 ((g.D.norm p).ν (g.c.patch p i y))) =
          g.frame i y (w.fld p ξ.1 (g.c.pos p i y))
        rw [(modelChart hg hp (.inl i)).right_inv hy2]
      have hcov_eq : HasCovJet (disk 1) 0 g.D.k ((A.srcMap w ξ).1 (.inl i)) H := by
        intro u hu
        have h1 : chartWeakCovWord (disk 1) 0 u (g.coreField p (w.fld p ξ.1) i) (H u) :=
          chartWeakCovWord_mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) (hH u hu)
        refine chartWeakCovWord_congr_left ?_ h1
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        exact (hfun_eq y hy).symm
      obtain ⟨hsob, hle⟩ := chartSobolevNormVec_le_of_covJet_jE Metric.isOpen_ball Subset.rfl hk1 hcov_eq hint
      refine (chartSobolevNormVec_mono hpc_sub hsob).trans (hle.trans ?_)
      change C_core * Real.sqrt (∫ y in disk 1, jE g.D.k H y) ≤ C_core * ‖ξ.1‖
      rw [← ha_eq]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (ha_le i)).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        (by dsimp [C_core]; positivity)
    · -- Node disc chart
      have hcyl := hb_sq e.1.1
      unfold CylSq at hcyl
      rw [if_pos e.2] at hcyl
      rcases hcyl with ⟨x, y, hx, hy, hxy⟩
      have hpiece : ∃ s_e : ℝ, s_e ≤ b_sq e.1.1 ∧
          IsPeriodicIn (CylinderRegion.positive 0) (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) ∧
          HasPieceNormSq (CylinderRegion.positive 0) 0 g.D.k g.D.δ
            (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
            (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) s_e := by
        cases hside : e.1.2
        · exact ⟨y, by linarith [(hasPieceNormSq_nonneg hx.2.2.2).1], hy.2.1, hy.2.2.2⟩
        · exact ⟨x, by linarith [(hasPieceNormSq_nonneg hy.2.2.2).1], hx.2.1, hx.2.2.2⟩
      obtain ⟨s_e, hs_le, hper_e, hp_e⟩ := hpiece
      have hpc_sub : A.dummyData.puncturedCore (.inr (.inl e)) ⊆
          {z | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-(1 / 8))} := by
        intro z hz
        have hz1 : z ∈ disk (Real.exp (-1 / 8)) := hz.1
        refine ⟨?_, ?_⟩
        · by_contra hle; push_neg at hle
          apply hz.2
          refine mem_iUnion.2 ⟨e, z, ?_, rfl⟩
          change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
          simpa [mem_closedBall, dist_zero_right] using hle
        · simpa [disk, mem_ball, dist_zero_right, neg_div] using hz1
      have hge : ∀ y : PlaneCoord, 1 / 16 < y 1 → y 1 < 3 →
          (A.srcMap w ξ).1 (.inr (.inl e)) (endToDisc y) = g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y := by
        intro y hy1 _
        have hnd := nodeDiscMap_endToDisc hg hp e (by linarith : 0 < y 1)
        change g.nodeFrame e.1.1 (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))))
            (g.node e.1.1) (w.fld p ξ.1 ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))))) = _
        rw [hnd]; rfl
      obtain ⟨hsob, hle⟩ := hnode_ann hper_e hp_e hge
      refine (chartSobolevNormVec_mono hpc_sub hsob).trans (hle.trans ?_)
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hs_le.trans (hb_le e.1.1))).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        hC_node0
    · -- Neck annulus chart
      have hcyl := hb_sq j.1
      unfold CylSq at hcyl
      rw [if_neg j.2] at hcyl
      rcases hcyl with ⟨c_j, hc_j⟩
      have hpc_sub : A.dummyData.puncturedCore (.inr (.inr j)) ⊆
          {z | Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) < ‖z‖ ∧ ‖z‖ < Real.exp (-(1 / 8))} := by
        intro z hz
        have hz1 : ‖p.1 j.1‖ * Real.exp (1 / 8) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8) := hz.1
        have hexp_eq : Real.exp (-(6 * length (p.1 j.1) - 1 / 8)) = ‖p.1 j.1‖ * Real.exp (1 / 8) := by
          unfold length
          have hpos : 0 < ‖p.1 j.1‖ := norm_pos_iff.2 j.2
          rw [show -(6 * (-Real.log ‖p.1 j.1‖ / 6) - 1 / 8) = Real.log ‖p.1 j.1‖ + 1 / 8 by ring,
            Real.exp_add, Real.exp_log hpos]
        rw [hexp_eq, show -(1 / 8 : ℝ) = -1 / 8 by ring]
        exact hz1
      have hge : ∀ y : PlaneCoord, 1 / 16 < y 1 → y 1 < 6 * length (p.1 j.1) - 1 / 16 →
          (A.srcMap w ξ).1 (.inr (.inr j)) (endToDisc y) = g.neckField p (w.fld p ξ.1) j.1 true y := by
        intro y hy1 hy2
        have hna := neckAnnulusMap_endToDisc hg hp j (by linarith : 0 < y 1) (by linarith)
        change g.nodeFrame j.1 (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y))))
            (g.node j.1) (w.fld p ξ.1 ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y))))) = _
        rw [hna]; rfl
      obtain ⟨hsob, hle⟩ := hneck_ann j hc_j.2.1 hc_j.2.2.2 hge
      refine (chartSobolevNormVec_mono hpc_sub hsob).trans (hle.trans ?_)
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hb_le j.1)).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        (hC_neck0 j)
  have hend_bound : ∀ e : NodeEnd g p,
      (∑ i, |(A.srcMap w ξ).2.1 e i|) +
        endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e) ≤
        C_end * ‖ξ.1‖ := by
    intro e
    have hcyl := hb_sq e.1.1
    unfold CylSq at hcyl
    rw [if_pos e.2] at hcyl
    rcases hcyl with ⟨x, y, hx, hy, hxy⟩
    have hpiece : ∃ s_e : ℝ, s_e ≤ b_sq e.1.1 ∧
        HasPieceNormSq (CylinderRegion.positive 0) 0 g.D.k g.D.δ
          (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) s_e := by
      cases hside : e.1.2
      · exact ⟨y, by linarith [(hasPieceNormSq_nonneg hx.2.2.2).1], hy.2.2.2⟩
      · exact ⟨x, by linarith [(hasPieceNormSq_nonneg hy.2.2.2).1], hx.2.2.2⟩
    obtain ⟨s_e, hs_le, hp_e⟩ := hpiece
    have hsqrt_le : Real.sqrt s_e ≤ ‖ξ.1‖ :=
      (Real.sqrt_le_sqrt (hs_le.trans (hb_le e.1.1))).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hc_sum : ∑ i, |(A.srcMap w ξ).2.1 e i| ≤ (Fintype.card ι : ℝ) * ‖ξ.1‖ := by
      have hc_le := (hasPieceNormSq_nonneg hp_e).2
      calc ∑ i, |(A.srcMap w ξ).2.1 e i|
          ≤ ∑ _i : ι, Real.sqrt s_e := Finset.sum_le_sum fun i _ =>
            Real.abs_le_sqrt ((Finset.single_le_sum (f := fun l => ((A.srcMap w ξ).2.1 e l) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hc_le)
        _ = (Fintype.card ι : ℝ) * Real.sqrt s_e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * ‖ξ.1‖ := mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
    have hrem : endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e) ≤
        (Fintype.card ι : ℝ) * (2 : ℝ) ^ g.D.k * Real.sqrt ((chartMultiIndices g.D.k).card : ℝ) * ‖ξ.1‖ :=
      (endSobolevNormVec_exp_mul_le hδ0 hδ1 hp_e).trans
        (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
    dsimp [C_end]; linarith
  unfold srcNorm CylindricalEllipticData.puncturedSobolevNorm
  have h1 : ∑ a : ModelChart g p,
      chartSobolevNormVec (A.dummyData.puncturedCore a) g.D.k 2 ((A.srcMap w ξ).1 a) ≤
      (∑ a : ModelChart g p, C_chart a) * ‖ξ.1‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => hchart_bound a
  have h2 : ∑ e : NodeEnd g p,
      ((∑ i, |(A.srcMap w ξ).2.1 e i|) +
        endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e)) ≤
      (Fintype.card (NodeEnd g p) : ℝ) * C_end * ‖ξ.1‖ := by
    calc ∑ e : NodeEnd g p,
          ((∑ i, |(A.srcMap w ξ).2.1 e i|) +
            endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e))
        ≤ ∑ _e : NodeEnd g p, C_end * ‖ξ.1‖ := Finset.sum_le_sum fun e _ => hend_bound e
      _ = (Fintype.card (NodeEnd g p) : ℝ) * C_end * ‖ξ.1‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  change (∑ a : ModelChart g p,
      chartSobolevNormVec (A.dummyData.puncturedCore a) g.D.k 2 ((A.srcMap w ξ).1 a)) +
    (∑ e : NodeEnd g p,
      ((∑ i, |(A.srcMap w ξ).2.1 e i|) +
        endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e))) ≤ C₂ * ‖ξ.1‖
  dsimp [C₂]; nlinarith [h1, h2, norm_nonneg ξ.1]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.Basic
