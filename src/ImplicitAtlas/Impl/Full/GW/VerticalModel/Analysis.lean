import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
Card XT3_GW_VERTICAL_MODEL, analytic input.

A sequence of continuous `W^{k,p}(U)` functions (`k p > 2`) which is Cauchy in the chart norm
converges pointwise on `U`, the limit is a continuous `W^{k,p}(U)` function and the convergence
holds in the chart norm.  The domain `U` is an arbitrary open subset of the plane: no
connectedness or boundary regularity is used, only the interior estimate on small balls
(Pardon, arXiv:1309.2370, B.1.7 and C.4) and the completeness of the a.e. classes.
-/

noncomputable section

namespace ImplicitAtlas.Full.GW.Vertical.Impl

open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

variable {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞}

theorem isChartSobolev_sub (hU : IsOpen U) (hp : IsSobolevExponent p) {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) (hg : IsChartSobolev U k p g) :
    IsChartSobolev U k p (fun x => f x - g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have h := addJet U hU k p hp f (fun x => (-1) * g x) F _ hF (smulJet U k p (-1) g G hG)
  exact ⟨_, congrJet U k p _ _ _ (Eventually.of_forall fun x => by ring) h⟩

theorem norm_eq_jet (hU : IsOpen U) {f : PlaneCoord → ℝ} {F : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : HasChartWeakJet U k p f F) :
    chartSobolevNorm U k p f = (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f F hF]

/-- Chart-norm convergence gives a.e. convergence along a subsequence. -/
theorem ae_subseq (hU : IsOpen U) (hp : IsSobolevExponent p) {f : ℕ → PlaneCoord → ℝ}
    {v : PlaneCoord → ℝ} (hf : ∀ n, IsChartSobolev U k p (f n)) (hv : IsChartSobolev U k p v)
    (h : Tendsto (fun n => chartSobolevNorm U k p (fun x => f n x - v x)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂volume.restrict U, Tendsto (fun i => f (ns i) x) atTop (𝓝 (v x)) := by
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have meas : ∀ {g : PlaneCoord → ℝ}, IsChartSobolev U k p g →
      AEStronglyMeasurable g (volume.restrict U) := by
    rintro g ⟨G, hG⟩
    have h1 : g =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    exact (hG (0, 0) h00).2.aestronglyMeasurable.congr h1.symm
  have bound : ∀ n, eLpNorm (f n - v) p (volume.restrict U) ≤
      ENNReal.ofReal (chartSobolevNorm U k p (fun x => f n x - v x)) := by
    intro n
    obtain ⟨G, hG⟩ := isChartSobolev_sub hU hp (hf n) hv
    have h1 : (fun x => f n x - v x) =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    have h2 := (jetNormBounds U hU k p hp G fun ab hab => (hG ab hab).2).1 (0, 0) h00
    rw [← norm_eq_jet hU hG] at h2
    rw [show f n - v = fun x => f n x - v x from rfl, eLpNorm_congr_ae h1,
      ← ENNReal.ofReal_toReal (hG (0, 0) h00).2.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h2
  have lim : Tendsto (fun n => eLpNorm (f n - v) p (volume.restrict U)) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le _) bound
  exact (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp.1).ne'
    (fun n => meas (hf n)) (meas hv) lim).exists_seq_tendsto_ae

/-- Completeness of `W^{k,p}(U)` in the space of continuous functions on `U`. -/
theorem sobolev_cauchy_limit (hU : IsOpen U) (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k 0 p) (f : ℕ → PlaneCoord → ℝ)
    (hf : ∀ n, IsChartSobolev U k p (f n)) (hc : ∀ n, ContinuousOn (f n) U)
    (hcau : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i j, m ≤ i → m ≤ j →
      chartSobolevNorm U k p (fun x => f i x - f j x) < ε) :
    ∃ g : PlaneCoord → ℝ, IsChartSobolev U k p g ∧ ContinuousOn g U ∧
      (∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
      Tendsto (fun n => chartSobolevNorm U k p (fun x => f n x - g x)) atTop (𝓝 0) := by
  -- uniform Cauchy property on small balls
  have local_ : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      UniformCauchySeqOn f atTop (Metric.ball x r) := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    have hcl : closure (Metric.ball x r) ⊆ Metric.closedBall x r :=
      Metric.closure_ball_subset_closedBall
    have hrel : IsChartRelCompact (Metric.ball x r) U :=
      ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl, hcl.trans hsub⟩
    obtain ⟨C, hC, hest⟩ :=
      Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate U hU k 0 p hp hk
        (Metric.ball x r) Metric.isOpen_ball hrel
    refine ⟨r, hr, Metric.ball_subset_closedBall.trans hsub, ?_⟩
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := hcau (ε / C) (div_pos hε hC)
    refine ⟨m, fun i hi j hj y hy => ?_⟩
    have hd : ContinuousOn (fun x => f i x - f j x) U := (hc i).sub (hc j)
    have h1 := (hest _ (isChartSobolev_sub hU hp (hf i) (hf j))
      (by exact_mod_cast contDiffOn_zero.mpr hd) y (subset_closure hy)).1
    rw [dist_eq_norm]
    refine h1.trans_lt ?_
    have h2 := mul_lt_mul_of_pos_left (hm i j hi hj) hC
    rwa [mul_div_cancel₀ _ hC.ne'] at h2
  have conv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (limUnder atTop fun n => f n x)) := by
    intro x hx
    obtain ⟨r, hr, -, huc⟩ := local_ x hx
    exact (huc.cauchySeq (Metric.mem_ball_self hr)).tendsto_limUnder
  set g : PlaneCoord → ℝ := fun x => limUnder atTop fun n => f n x with hg
  have gcont : ContinuousOn g U := by
    intro x hx
    obtain ⟨r, hr, hsub, huc⟩ := local_ x hx
    have htu : TendstoUniformlyOn f g atTop (Metric.ball x r) :=
      huc.tendstoUniformlyOn_of_tendsto fun y hy => conv y (hsub hy)
    have h1 : ContinuousOn g (Metric.ball x r) :=
      htu.continuousOn (Eventually.of_forall fun n => (hc n).mono hsub)
    exact (h1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousWithinAt
  -- the limit of the a.e. classes
  let F : ℕ → PlaneCoord →ₘ[volume.restrict U] ℝ := fun n =>
    AEEqFun.mk (f n) ((hc n).aestronglyMeasurable hU.measurableSet)
  have Frep : ∀ n, (F n : PlaneCoord → ℝ) =ᵐ[volume.restrict U] f n := fun n =>
    AEEqFun.coeFn_mk _ _
  have Fsob : ∀ n, F n ∈ ChartSobolevClasses U k p := by
    intro n
    obtain ⟨G, hG⟩ := hf n
    exact ⟨G, (hasChartWeakJet_congr (Frep n).symm G).mp hG⟩
  have FN : ∀ i j, chartSobolevClassNorm U k p (F i - F j) =
      chartSobolevNorm U k p (fun x => f i x - f j x) := fun i j =>
    chartSobolevNorm_congr_ae ((AEEqFun.coeFn_sub (F i) (F j)).trans ((Frep i).sub (Frep j)))
  have hB := chartClassBanach U hU k p hp
  obtain ⟨-, -, -, -, complete⟩ := hB
  obtain ⟨v, hvW, hv⟩ := complete F Fsob (fun ε hε => by
    obtain ⟨m, hm⟩ := hcau ε hε
    exact ⟨m, fun i j hi hj => (FN i j).trans_lt (hm i j hi hj)⟩)
  have vN : ∀ n, chartSobolevClassNorm U k p (F n - v) =
      chartSobolevNorm U k p (fun x => f n x - v x) := fun n =>
    chartSobolevNorm_congr_ae ((AEEqFun.coeFn_sub (F n) v).trans
      ((Frep n).sub (EventuallyEq.refl _ _)))
  have vlim : Tendsto (fun n => chartSobolevNorm U k p (fun x => f n x - v x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := hv ε hε
    refine ⟨m, fun n hn => ?_⟩
    have hnn : 0 ≤ chartSobolevNorm U k p (fun x => f n x - v x) := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← vN n]
    exact hm n hn
  obtain ⟨ns, hns, hae⟩ := ae_subseq hU hp hf hvW vlim
  have vg : (v : PlaneCoord → ℝ) =ᵐ[volume.restrict U] g := by
    filter_upwards [hae, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact tendsto_nhds_unique hx ((conv x hxU).comp hns.tendsto_atTop)
  refine ⟨g, ?_, gcont, conv, ?_⟩
  · obtain ⟨G, hG⟩ := hvW
    exact ⟨G, (hasChartWeakJet_congr vg G).mp hG⟩
  · refine vlim.congr fun n => ?_
    exact chartSobolevNorm_congr_ae ((EventuallyEq.refl _ _).sub vg)

end ImplicitAtlas.Full.GW.Vertical.Impl
