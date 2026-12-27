import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Window
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete

/-!
Bounds of the reference tail on small balls, and the difference estimate on a ball near the cut.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology ENNReal

theorem sob_order {U : Set PlaneCoord} {m k : ℕ} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => hG ab (index_mono h hab)⟩

theorem sob_of_enorm {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (h : chartSobolevENorm U k 2 f ≠ ⊤) : IsChartSobolev U k 2 f := by
  by_contra hc
  apply h
  have e : chartSobolevNormPow U k 2 f = ⊤ := by
    unfold chartSobolevNormPow
    exact iInf_eq_top.2 fun G => iInf_eq_top.2 fun hG => absurd ⟨G, hG⟩ hc
  unfold chartSobolevENorm
  rw [e]
  exact ENNReal.top_rpow_of_pos (by norm_num)

theorem sob_of_jets {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} {B : ℕ × ℕ → ℝ≥0∞}
    (hw : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    (hms : ∀ ab ∈ chartMultiIndices m, AEStronglyMeasurable (G ab) (volume.restrict U))
    (hB : ∀ ab ∈ chartMultiIndices m, ∫⁻ y in U, ENNReal.ofReal ((G ab y) ^ 2) ≤ B ab)
    (hfin : ∀ ab ∈ chartMultiIndices m, B ab < ⊤) :
    IsChartSobolev U m 2 f ∧
      chartSobolevENorm U m 2 f ^ 2 ≤ ∑ ab ∈ chartMultiIndices m, B ab := by
  have hjet : HasChartWeakJet U m 2 f G := fun ab hab =>
    ⟨hw ab hab, Tube.memL2_of_sq (hms ab hab) ((hB ab hab).trans_lt (hfin ab hab))⟩
  refine ⟨⟨G, hjet⟩, ?_⟩
  have h1 := ENNReal.rpow_le_rpow (Tube.enorm_le_jet hjet) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h1
  norm_num [ENNReal.rpow_two] at h1
  refine h1.trans ?_
  rw [Tube.jetPow_eq]
  exact Finset.sum_le_sum hB

theorem coord_dist (y z : PlaneCoord) (i : Fin 2) : |y i - z i| ≤ dist y z := by
  rw [dist_eq_norm]
  have h : (y - z) i ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have := Finset.single_le_sum (f := fun j => ‖(y - z) j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using this
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

theorem outward_refl {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (sgn : Bool) (y : PlaneCoord) : u.outward true (reflectAt sgn y) = u.outward sgn y := by
  unfold FloerCylinderMap.outward
  rw [refl_zero, refl_one]
  simp

/-- The reference tail on a ball inside the end. -/
theorem tail_ball {c δ : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) {m n : ℕ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m c f G)
    (hfin : floerTailJetPow m δ c G < ⊤) {z : PlaneCoord} {r : ℝ} (hr : r ≤ 1/2)
    (hz0 : z 0 ∈ Icc (0:ℝ) 1) (hz1 : c + r ≤ z 1) (i : Fin n) :
    IsChartSobolev (ball z r) m 2 (fun y => f y i) ∧
      chartSobolevENorm (ball z r) m 2 (fun y => f y i) ^ 2 ≤ 3 * floerTailJetPow m δ c G := by
  have hsub : ball z r ⊆ endStrip c := fun y hy => by
    have h := (coord_dist y z 1).trans_lt (mem_ball.1 hy)
    rw [abs_lt] at h
    show c < y 1
    linarith [h.1]
  have hbox : ball z r ⊆ Tube.box (-1) 2 c (z 1 + r) := fun y hy => by
    have h0 := (coord_dist y z 0).trans_lt (mem_ball.1 hy)
    have h1 := (coord_dist y z 1).trans_lt (mem_ball.1 hy)
    rw [abs_lt] at h0 h1
    have hs : c < y 1 := hsub hy
    exact ⟨⟨by linarith [h0.1, hz0.1], by linarith [h0.2, hz0.2]⟩, ⟨hs, by linarith [h1.2]⟩⟩
  have hrow : ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y ≤
      floerTailJetPow m δ c G :=
    Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod c, Tube.wsq δ (G j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
  obtain ⟨h1, h2⟩ := sob_of_jets (U := ball z r) (m := m) (f := fun y => f y i) (G := G i)
    (B := fun ab => 3 * ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y)
    (fun ab hab => Tube.word_restrict isOpen_ball (Seminorm.isOpen_endStrip' c) hsub _ _ _
      (hG i ab hab).1)
    (fun ab hab => (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun ab hab => by
      refine (Tube.sq_le_wsq hδ (s := c) measurableSet_ball (fun y hy => (hsub hy).le)
        (G i ab)).trans ?_
      have h1 : ENNReal.ofReal (Real.exp (-(2 * δ * c))) ≤ 1 := by
        rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
        positivity
      refine (mul_le_mul_right' h1 _).trans ?_
      rw [one_mul]
      refine (lintegral_mono_set hbox).trans ((Tube.box_le_band (hG i ab hab).2.1 _ _).trans ?_)
      exact mul_le_mul_left' (lintegral_mono_set (show Tube.band c (z 1 + r) ⊆ endPeriod c from
        fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)) _)
    (fun ab hab => by
      refine ENNReal.mul_lt_top (by norm_num) (lt_of_le_of_lt ?_ (lt_of_le_of_lt hrow hfin))
      exact Finset.single_le_sum
        (f := fun ab => ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y) (fun _ _ => zero_le _) hab)
  refine ⟨h1, h2.trans ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_left' hrow _

/-- The reference tail on a ball inside a patch. -/
theorem patch_ball (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (sgn : Bool)
    (A : FloerTube (floerOrbitAt x.raw.p x.raw.q sgn)) (j : Fin c.m) {m : ℕ} (hm : 4 ≤ m)
    (hmk : m ≤ x.raw.k) {z : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∈ closedBall z r, x.raw.map.outward sgn y ∈ A.image (y 0 : FloerTime) ∧
      x.raw.map.outward sgn y ∈ (extChartAt x.raw.target.I (c.patch j).base).source ∧
      reflectAt sgn y ∈ (c.patch j).region) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ : FloerAlong x.raw, x.raw.IsLocalSobolev m ξ →
      (∀ i, IsChartSobolev (ball z (r/2)) m 2 (fun y => x.raw.tubeExpr sgn A ξ y i)) ∧
      (∑ i, chartSobolevENorm (ball z (r/2)) m 2 (fun y => x.raw.tubeExpr sgn A ξ y i)) ≤
        C * ENNReal.ofReal (c.alongNorm m x.raw.δ ξ) := by
  letI := x.raw.target.σ.manifold
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  set P := c.patch j with hP
  set f : PlaneCoord → Fin P.dim → ℝ :=
    fun y => P.frame (extChartAt x.raw.target.I P.base (x.raw.map.outward sgn y)) with hf
  have hfS : ∀ i, IsChartSobolev (ball z r) x.raw.k 2 (fun y => f y i) :=
    Tube.coord_sobolev x.raw x.weighted.1 sgn P.base P.frame z (fun y hy => (h0 y hy).2.1)
  have hfc : ContinuousOn f (closedBall z r) :=
    P.frame.continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := x.raw.target.I) P.base).comp
        (Tube.outward_cont x.raw.map sgn).continuousOn fun y hy => (h0 y hy).2.1)
  have hlin : ContDiff ℝ ∞ fun w : ℝ × (Fin P.dim → ℝ) => (w.1, P.frame.symm w.2) :=
    contDiff_fst.prod (P.frame.symm.contDiff.comp contDiff_snd)
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × (Fin P.dim → ℝ)),
      W = (fun w => (w.1, P.frame.symm w.2)) ⁻¹' lS A P.base := ⟨_, rfl⟩
  have hWo : IsOpen W := hW ▸ (isOpen_lS A P.base).preimage hlin.continuous
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × (Fin P.dim → ℝ) → (Fin P.dim → ℝ) →L[ℝ] (Fin A.n → ℝ),
      ∀ w, Φ w = (Dl A P.base (w.1, P.frame.symm w.2)).comp
        (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E) := ⟨_, fun _ => rfl⟩
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    refine ContDiffOn.congr ?_ (fun w _ => hΦ w)
    refine ContDiffOn.clm_comp ?_ contDiffOn_const
    exact (Dl_smooth A P.base).comp hlin.contDiffOn (fun w hw => by rw [hW] at hw; exact hw)
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × (Fin P.dim → ℝ)),
      K = (fun y => (y 0, f y)) '' closedBall z r := ⟨_, rfl⟩
  have hKc : IsCompact K :=
    hK ▸ (isCompact_closedBall z r).image_of_continuousOn (Tube.cont0.continuousOn.prod hfc)
  have hback : ∀ y ∈ closedBall z r,
      (extChartAt x.raw.target.I P.base).symm (P.frame.symm (f y)) =
        x.raw.map.outward sgn y := by
    intro y hy
    simp only [hf, P.frame.symm_apply_apply]
    exact (extChartAt x.raw.target.I P.base).left_inv (h0 y hy).2.1
  have hKW : K ⊆ W := by
    rw [hK, hW]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · show P.frame.symm (f y) ∈ (extChartAt x.raw.target.I P.base).target
      simp only [hf, P.frame.symm_apply_apply]
      exact (extChartAt x.raw.target.I P.base).map_source (h0 y hy).2.1
    · show (extChartAt x.raw.target.I P.base).symm (P.frame.symm (f y)) ∈
        A.image (y 0 : FloerTime)
      rw [hback y hy]
      exact (h0 y hy).1
  have hR : (∑ i, chartSobolevENorm (ball z r) m 2 (fun y => f y i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => (enorm_ne_top (sob_order hmk (hfS i))).lt_top).ne
  have hrel : IsChartRelCompact (ball z (r/2)) (ball z r) := by
    have h1 : closure (ball z (r/2)) ⊆ closedBall z (r/2) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨C, hC, hmul⟩ := Multiplier.linearMultiplier P.dim P.dim A.n m hm (ball z r)
    (ball z (r/2)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs _ hR
  refine ⟨C, hC, fun ξ hloc => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : PlaneCoord → Fin P.dim → ℝ, ∀ y, q y = P.expr ξ (reflectAt sgn y) :=
    ⟨_, fun _ => rfl⟩
  have hqr : ∀ i, IsChartSobolev (ball z r) m 2 (fun y => q y i) ∧
      chartSobolevENorm (ball z r) m 2 (fun y => q y i) ≤
        chartSobolevENorm P.region m 2 (fun y => P.expr ξ y i) := by
    intro i
    simp only [hq]
    exact refl_sob sgn P.isOpen_region isOpen_ball
      (fun y hy => (h0 y (ball_subset_closedBall hy)).2.2) (hloc P i)
  obtain ⟨hs, hle⟩ := hmul f q (hfc.mono ball_subset_closedBall)
    (fun y hy => hK ▸ ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl (fun i => (hqr i).1)
  have hid : ∀ y ∈ ball z (r/2), Φ (y 0, f y) (q y) = x.raw.tubeExpr sgn A ξ y := by
    intro y hy
    have hy' : y ∈ closedBall z r :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hy)
    have e : x.raw.liftMap (reflectAt sgn y) = x.raw.map.outward sgn y :=
      outward_refl x.raw.map sgn y
    rw [hΦ, hq]
    show Dl A P.base (y 0, P.frame.symm (f y)) (P.frame.symm (P.frame
      (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
        (x.raw.liftMap (reflectAt sgn y)) (ξ (reflectAt sgn y))))) = _
    rw [P.frame.symm_apply_apply, e]
    simp only [hf, P.frame.symm_apply_apply]
    exact (Dlog_eq A P.base (y 0) (h0 y hy').2.1 (h0 y hy').1 _).symm
  have heq : ∀ i, (fun y => Φ (y 0, f y) (q y) i) =ᵐ[volume.restrict (ball z (r/2))]
      fun y => x.raw.tubeExpr sgn A ξ y i := by
    intro i
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hid y hy]
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨G, hG⟩ := hs i
    exact ⟨G, fun ab hab => ⟨Tube.word_congr_left (heq i) _ _ (hG ab hab).1, (hG ab hab).2⟩⟩
  · have h1 : ∀ i, chartSobolevENorm (ball z (r/2)) m 2 (fun y => x.raw.tubeExpr sgn A ξ y i) =
        chartSobolevENorm (ball z (r/2)) m 2 (fun y => Φ (y 0, f y) (q y) i) :=
      fun i => (Topo.enorm_congr (heq i)).symm
    simp only [h1]
    refine hle.trans (mul_le_mul_left' ?_ _)
    refine (Finset.sum_le_sum fun i _ => (hqr i).2).trans ?_
    have h2 : (∑ i, chartSobolevENorm P.region m 2 (fun y => P.expr ξ y i)) =
        ENNReal.ofReal (chartSobolevNormVec P.region m 2 (P.expr ξ)) := by
      unfold chartSobolevNormVec chartSobolevNorm
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (enorm_ne_top (hloc P i))).symm
    rw [h2]
    exact ENNReal.ofReal_le_ofReal (FloerModels.patch_le_alongNorm (c := c) (m := m) j ξ)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
