import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.JetL2

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)

variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {μ : Measure PlaneCoord} {δ : ℝ} {d : PlaneCoord → ℝ}
    {f : Raw ι} {J : Jets ι} {v : Hilbert ι k μ}

lemma projectionBound {α : Type} [Fintype α] {β : α → Type}
    [∀ i, NormedAddCommGroup (β i)] (x : PiLp 2 β) (i : α) :
    ‖x i‖ ≤ ‖x‖ := by
  have h : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg x]

lemma wordBound (x : PlaneCoord) (h : 0 ≤ δ * d x)
    (J : Jets ι) (a : List (Fin 2)) (ha : a.length ≤ k) (i : ι) :
    ‖J a x i‖ ≤ ‖bundle k δ d J x‖ := by
  let j : Fin (k+1) := ⟨a.length, Nat.lt_succ_of_le ha⟩
  let B := bundle k δ d J x
  have hle := (projectionBound (B j a.get) i).trans
    ((projectionBound (B j) a.get).trans (projectionBound B j))
  change ‖Real.exp (δ * d x) * J (List.ofFn a.get) x i‖ ≤ _ at hle
  rw [List.ofFn_get, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp h)).trans hle

lemma coordLp (ho : IsOpen U) (hf : ContinuousOn f U)
    (hm : μ ≤ volume.restrict U) (hpos : ∀ᵐ x ∂μ, 0 ≤ δ * d x)
    (hJ : HasCovJet U 0 k f J) (hv : (⇑v) =ᵐ[μ] bundle k δ d J)
    (a : List (Fin 2)) (ha : a.length ≤ k) (i : ι) :
    Memℒp (fun x => J a x i) 2 μ ∧ (eLpNorm (fun x => J a x i) 2 μ).toReal ≤ ‖v‖ := by
  have hl : eLpNorm (fun x => J a x i) 2 μ ≤ eLpNorm v 2 μ := by
    apply eLpNorm_mono_ae
    filter_upwards [hv, hpos] with x hx hp
    rw [hx]
    exact wordBound x hp J a ha i
  rw [Lp.norm_def]
  exact ⟨⟨(wordMeas hf ho _ (hJ _ ha) i).mono_measure hm,
    hl.trans_lt (Lp.memℒp v).2⟩, ENNReal.toReal_mono (Lp.memℒp v).2.ne hl⟩

lemma Rep.chart (ho : IsOpen U) (hf : ContinuousOn f U)
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ δ * d x)
    {u : Hilbert ι k (volume.restrict U)} (hu : Rep U δ d f u) (i : ι) :
    IsChartSobolev U k 2 (fun x => f x i) ∧
    chartSobolevNorm U k 2 (fun x => f x i) ≤ (chartMultiIndices k).card * ‖u‖ := by
  obtain ⟨J,hJ,hv⟩ := hu
  have h := coordLp ho hf le_rfl hpos hJ hv
  have hc := canonicalJet hJ i (fun a ha => (h a ha i).1)
  refine ⟨⟨_, hc⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U ho k 2 _ _ hc]
  apply (jetNormBounds U ho k 2 ⟨by norm_num, by norm_num⟩ _
    (fun ab hab => (hc ab hab).2)).2.trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ab hab => (h _ ?_ i).2
  simpa [canonicalWord] using (Finset.mem_filter.mp hab).2

lemma chartEvalBound (ho : IsOpen U) (hk : 2 ≤ k) (x : PlaneCoord) (hx : x ∈ U)
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ δ * d x) :
    ∃ C : ℝ, ∀ (f : Raw ι) (u : Hilbert ι k (volume.restrict U)),
      ContinuousOn f U → Rep U δ d f u → ‖f x‖ ≤ C * ‖u‖ := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hrel : IsChartRelCompact (Metric.ball x r) U :=
    ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans hs⟩
  have hk' : ChartSobolevPointwiseCondition k 0 2 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [ChartSobolevPointwiseCondition, Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
    linarith
  obtain ⟨C,hC,hest⟩ := interiorChartEstimate U ho k 0 2 ⟨by norm_num, by norm_num⟩ hk'
    _ Metric.isOpen_ball hrel
  refine ⟨C * (chartMultiIndices k).card, fun f u hf hu => ?_⟩
  rw [mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨hc, hb⟩ := hu.chart ho hf hpos i
  have hcont : ContinuousOn (fun z => f z i) U := (continuous_apply i).comp_continuousOn hf
  have hdiff : ContDiffOn ℝ (0 : ℕ) (fun z => f z i) U := by simpa using hcont
  exact (hest _ hc hdiff x (subset_closure (Metric.mem_ball_self hr))).1.trans
    (mul_le_mul_of_nonneg_left hb hC.le)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
