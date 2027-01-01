import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.CoverCyl

/-!
# Target Norm Upper Bound: Compact Annuli (Node Discs and Neck Annuli)

Proves the unified uniform Sobolev norm upper bound `annulus_norm_bound` on any open set `U`
contained in a compact annulus `{z | r_lo ≤ ‖z‖ ≤ r_hi}` whose cylindrical lifts lie in `r.strip`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private lemma planeToC_endToDisc_eq_exp_log (y : PlaneCoord) :
    planeToC (endToDisc y) = Complex.exp (discLogCLM y) := by
  have hre : (discLogCLM y).re = -y 1 := by simp [discLogCLM_apply]
  have him : (discLogCLM y).im = -(2 * Real.pi * y 0) := by simp [discLogCLM_apply]
  apply Complex.ext
  · rw [Complex.exp_re, hre, him, Real.cos_neg]; rfl
  · rw [Complex.exp_im, hre, him, Real.sin_neg]; simp [planeToC, endToDisc]

private lemma local_endToDisc_inverse (r : CylinderRegion) {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0)
    (hy₀_mem : plane (-Real.log ‖planeToC z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi)) ∈ r.strip) :
    ∃ (U₀ V₀ W₀ : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord),
      z₀ ∈ W₀ ∧ IsOpen W₀ ∧ IsChartRelCompact W₀ U₀ ∧
      IsOpen U₀ ∧ IsOpen V₀ ∧ V₀ ⊆ r.strip ∧ Set.MapsTo Φ U₀ V₀ ∧
      (∀ m : ℕ, ContDiffOn ℝ m Φ U₀) ∧ HasSmoothChartInverse U₀ Φ ∧
      (∀ z ∈ U₀, endToDisc (Φ z) = z) := by
  let w₀ : ℂ := planeToC z₀
  have hw₀ : w₀ ≠ 0 := fun h => hz₀ (planeToC.injective (h.trans (map_zero planeToC).symm))
  let y₀ : PlaneCoord := plane (-Real.log ‖w₀‖) (-Complex.arg w₀ / (2 * Real.pi))
  have hend_y₀ : endToDisc y₀ = z₀ := by
    rw [endToDisc_plane_log_arg hw₀]; exact planeToC.symm_apply_apply z₀
  have hdisc_y₀ : Complex.exp (discLogCLM y₀) = w₀ := by
    rw [← planeToC_endToDisc_eq_exp_log, hend_y₀]
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp r.isOpen_strip y₀ hy₀_mem
  let ρ : ℝ := min ρ₀ (1 / 5)
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (by norm_num)
  have hρ_sub : Metric.ball y₀ ρ ⊆ r.strip :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₀_sub
  let V₀ : Set PlaneCoord := Metric.ball y₀ ρ
  let divz : PlaneCoord → ℂ := fun z => planeToC z / w₀
  let H₀ : Set PlaneCoord := divz ⁻¹' Complex.slitPlane
  let Φ : PlaneCoord → PlaneCoord := fun z => y₀ + discLogInvCLM (Complex.log (divz z))
  let U₀ : Set PlaneCoord := H₀ ∩ Φ ⁻¹' V₀
  have hdiv_cont : Continuous divz := planeToC.continuous.div_const w₀
  have hH₀_open : IsOpen H₀ := Complex.isOpen_slitPlane.preimage hdiv_cont
  have hlog_sm : ContDiffOn ℝ ∞ (fun z => Complex.log (divz z)) H₀ := by
    have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
      (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
    have hlog_c : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane :=
      (hlog_diff.contDiffOn Complex.isOpen_slitPlane).restrict_scalars ℝ
    exact hlog_c.comp (planeToC.contDiff.div_const w₀).contDiffOn (fun _ hz => hz)
  have hΦ_sm : ContDiffOn ℝ ∞ Φ H₀ :=
    contDiffOn_const.add (discLogInvCLM.contDiff.comp_contDiffOn hlog_sm)
  have hU₀_open : IsOpen U₀ := hΦ_sm.continuousOn.isOpen_inter_preimage hH₀_open Metric.isOpen_ball
  have hz₀_H₀ : z₀ ∈ H₀ := by
    show w₀ / w₀ ∈ Complex.slitPlane; rw [div_self hw₀]; exact Complex.one_mem_slitPlane
  have hΦ_z₀ : Φ z₀ = y₀ := by simp [Φ, divz, w₀, div_self hw₀]
  have hz₀_U₀ : z₀ ∈ U₀ := ⟨hz₀_H₀, by rw [mem_preimage, hΦ_z₀]; exact Metric.mem_ball_self hρ_pos⟩
  have hleft : ∀ z ∈ H₀, endToDisc (Φ z) = z := by
    intro z hz
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp_log]
    have hdz_ne : divz z ≠ 0 := Complex.slitPlane_ne_zero hz
    simp only [Φ, map_add, discLogCLM_comp_inv, Complex.exp_add, hdisc_y₀, Complex.exp_log hdz_ne,
      divz]
    exact mul_div_cancel₀ _ hw₀
  have hright : ∀ y ∈ V₀, endToDisc y ∈ U₀ ∧ Φ (endToDisc y) = y := by
    intro y hy
    have hdist : ‖y - y₀‖ < 1 / 5 := by
      have : dist y y₀ < ρ := hy
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_right _ _)
    have h0_lt : |y 0 - y₀ 0| < 1 / 5 := by
      have h1 : |y 0 - y₀ 0| ≤ ‖y - y₀‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (y 1 - y₀ 1)])
      exact h1.trans_lt hdist
    let ζ : ℂ := discLogCLM (y - y₀)
    have hζ_im : |ζ.im| < Real.pi / 2 := by
      have him : ζ.im = -(2 * Real.pi * (y 0 - y₀ 0)) := by simp [ζ, discLogCLM_apply]
      rw [him, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hdiv_eq : divz (endToDisc y) = Complex.exp ζ := by
      simp only [divz, planeToC_endToDisc_eq_exp_log, ← hdisc_y₀, ← Complex.exp_sub, ζ, map_sub]
    have hslit : divz (endToDisc y) ∈ Complex.slitPlane := by
      rw [hdiv_eq]
      refine Or.inl ?_
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hζ_im],
        by linarith [abs_lt.mp hζ_im]⟩)
    have hlog_eq : Complex.log (divz (endToDisc y)) = ζ := by
      rw [hdiv_eq]
      exact Complex.log_exp (by linarith [abs_lt.mp hζ_im, Real.pi_pos])
        (by linarith [abs_lt.mp hζ_im, Real.pi_pos])
    have hΦ_eq : Φ (endToDisc y) = y := by
      simp only [Φ, hlog_eq, ζ, discLogInvCLM_comp, add_sub_cancel]
    exact ⟨⟨hslit, by rw [mem_preimage, hΦ_eq]; exact hy⟩, hΦ_eq⟩
  have himg : Φ '' U₀ = V₀ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.2
    · intro hy; exact ⟨endToDisc y, (hright y hy).1, (hright y hy).2⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU₀_open z₀ hz₀_U₀
  let W₀ : Set PlaneCoord := Metric.ball z₀ (ε / 2)
  have hW₀_rc : IsChartRelCompact W₀ U₀ :=
    ⟨(isCompact_closedBall z₀ (ε / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall (isCompact_closedBall z₀ (ε / 2)).isClosed),
     (closure_minimal Metric.ball_subset_closedBall (isCompact_closedBall z₀ (ε / 2)).isClosed).trans
      ((Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub)⟩
  refine ⟨U₀, V₀, W₀, Φ, Metric.mem_ball_self (half_pos hε_pos), Metric.isOpen_ball, hW₀_rc,
    hU₀_open, Metric.isOpen_ball, hρ_sub, fun _ hz => hz.2,
    fun m => (hΦ_sm.mono inter_subset_left).of_le (by exact_mod_cast le_top),
    ⟨by rw [himg]; exact Metric.isOpen_ball, endToDisc,
      fun m => (endToDisc_contDiff.of_le (by exact_mod_cast le_top)).contDiffOn,
      fun z hz => hleft z hz.1⟩,
    fun z hz => hleft z hz.1⟩

/-- Unified upper bound on `chartSobolevNormVec` over any open set `U` inside a compact annulus
whose cylindrical lifts lie in `r.strip`. -/
lemma annulus_norm_bound {ι κ : Type} [Fintype ι] [Fintype κ] (proj : ι → κ) (r : CylinderRegion)
    {U : Set PlaneCoord} (hU_open : IsOpen U)
    {r_lo r_hi : ℝ} (hr_lo : 0 < r_lo) (hU_sub : U ⊆ {z : PlaneCoord | r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi})
    (hK_strip : ∀ z : PlaneCoord, r_lo ≤ ‖z‖ → ‖z‖ ≤ r_hi →
      plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)) ∈ r.strip)
    (M : PlaneCoord → Matrix ι ι ℝ) (hM_sm : ContDiff ℝ ∞ (fun y i j => M y i j))
    (k' : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h_cyl : PlaneCoord → κ → ℝ) (F : PlaneCoord → ι → ℝ) (x : ℝ),
      0 ≤ x → ContinuousOn h_cyl r.strip → IsPeriodicIn r h_cyl →
      HasPieceNormSq r 0 k' δ 0 h_cyl x →
      (∀ y ∈ r.strip, endToDisc y ∈ U → F (endToDisc y) = (M y).mulVec (fun l => h_cyl y (proj l))) →
      chartSobolevNormVec U k' 2 F ≤ C * Real.sqrt x := by
  have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  let K : Set PlaneCoord := {z : PlaneCoord | r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : PlaneCoord) r_hi).of_isClosed_subset hclosed
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)
  have hloc : ∀ z₀ : K, ∃ (U₀ V₀ W₀ : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord),
      z₀.1 ∈ W₀ ∧ IsOpen W₀ ∧ IsChartRelCompact W₀ U₀ ∧
      IsOpen U₀ ∧ IsOpen V₀ ∧ V₀ ⊆ r.strip ∧ Set.MapsTo Φ U₀ V₀ ∧
      (∀ m : ℕ, ContDiffOn ℝ m Φ U₀) ∧ HasSmoothChartInverse U₀ Φ ∧
      (∀ z ∈ U₀, endToDisc (Φ z) = z) := fun z₀ =>
    local_endToDisc_inverse r (norm_pos_iff.mp (lt_of_lt_of_le hr_lo z₀.2.1))
      (hK_strip z₀.1 z₀.2.1 z₀.2.2)
  choose U₀ V₀ W₀ Φ hz₀W hW_open hW_rc hU₀_open hV₀_open hV₀_sub hΦ_maps hΦ_sm hΦ_inv hΦ_left
    using hloc
  obtain ⟨S, hS_cov⟩ := hK_compact.elim_finite_subcover
    (fun z₀ : K => W₀ z₀) (fun z₀ => hW_open z₀)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hz₀W ⟨z, hz⟩⟩)
  have hpiece_bound : ∀ z₀ : S, ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (h_cyl : PlaneCoord → κ → ℝ) (F : PlaneCoord → ι → ℝ) (x : ℝ),
        0 ≤ x → ContinuousOn h_cyl r.strip → IsPeriodicIn r h_cyl →
        HasPieceNormSq r 0 k' δ 0 h_cyl x →
        (∀ y ∈ r.strip, endToDisc y ∈ U → F (endToDisc y) = (M y).mulVec (fun l => h_cyl y (proj l))) →
        IsChartSobolevVec (W₀ z₀.1 ∩ U) k' 2 F ∧
        chartSobolevNormVec (W₀ z₀.1 ∩ U) k' 2 F ≤ C₀ * Real.sqrt x := by
    intro z₀
    obtain ⟨C_pb, hC_pb, V', hV'_open, hV'_rc, _, hpb⟩ :=
      pullback (ι := ι) (U₀ z₀.1) (V₀ z₀.1) (hU₀_open z₀.1) (hV₀_open z₀.1)
        (Φ z₀.1) (hΦ_sm z₀.1) (hΦ_maps z₀.1) (hΦ_inv z₀.1) k' 2 hp2
        (W₀ z₀.1) (hW_open z₀.1) (hW_rc z₀.1)
    have hV'_strip : V' ⊆ r.strip :=
      (subset_closure.trans hV'_rc.2).trans (hV₀_sub z₀.1)
    have hV'_rc_strip : IsChartRelCompact V' r.strip :=
      ⟨hV'_rc.1, hV'_rc.2.trans (hV₀_sub z₀.1)⟩
    obtain ⟨C_mul, hC_mul, hmul⟩ :=
      matrixMultiplier (ι := ι) r.strip r.isOpen_strip M
        (fun m => (hM_sm.of_le (by exact_mod_cast le_top)).contDiffOn)
        k' 2 hp2 V' hV'_open hV'_rc_strip
    have hV'_bdd : ∃ R : ℝ, ∀ y ∈ V', |y 0| ≤ R := by
      obtain ⟨R, hR⟩ := (hV'_rc.1.image (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.norm).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, subset_closure hy, rfl⟩⟩
    obtain ⟨C_cyl, hC_cyl, hcyl⟩ :=
      cyl_to_chartSobolev_bound proj r hV'_open hV'_strip hV'_bdd k' hδ
    refine ⟨C_pb * C_mul * C_cyl, by positivity, fun h_cyl F x hx hcont hper hp hF => ?_⟩
    let h_sub : PlaneCoord → ι → ℝ := fun y l => h_cyl y (proj l)
    obtain ⟨h1_sob, h1_le⟩ := hcyl h_cyl x hx hcont hper hp
    obtain ⟨h2_sob, h2_le⟩ := hmul h_sub h1_sob
    obtain ⟨h3_sob, h3_le⟩ := hpb (fun y => (M y).mulVec (h_sub y)) h2_sob
    have hWU_open : IsOpen (W₀ z₀.1 ∩ U) := (hW_open z₀.1).inter hU_open
    have hWU_sub : W₀ z₀.1 ∩ U ⊆ W₀ z₀.1 := inter_subset_left
    have hW_sub_U₀ : W₀ z₀.1 ⊆ U₀ z₀.1 := subset_closure.trans (hW_rc z₀.1).2
    have hcomp : ∀ l : ι, IsChartSobolev (W₀ z₀.1 ∩ U) k' 2 (fun z => F z l) ∧
        chartSobolevNorm (W₀ z₀.1 ∩ U) k' 2 (fun z => F z l) ≤
          chartSobolevNorm (W₀ z₀.1) k' 2 (fun z => ((M (Φ z₀.1 z)).mulVec (h_sub (Φ z₀.1 z))) l) := by
      intro l
      obtain ⟨G, hG⟩ := h3_sob l
      have hG_res : HasChartWeakJet (W₀ z₀.1 ∩ U) k' 2
          (fun z => ((M (Φ z₀.1 z)).mulVec (h_sub (Φ z₀.1 z))) l) G :=
        fun ab hab => ⟨restrictChartWeakDerivWord hWU_sub (chartDirectionWord ab) (hG ab hab).1,
          (hG ab hab).2.mono_measure (Measure.restrict_mono hWU_sub le_rfl)⟩
      have hae : (fun z => ((M (Φ z₀.1 z)).mulVec (h_sub (Φ z₀.1 z))) l) =ᵐ[volume.restrict (W₀ z₀.1 ∩ U)]
          (fun z => F z l) := by
        rw [EventuallyEq, ae_restrict_iff' hWU_open.measurableSet]
        refine ae_of_all _ fun z ⟨hzW, hzU⟩ => ?_
        have hzU₀ : z ∈ U₀ z₀.1 := hW_sub_U₀ hzW
        have hΦ_strip : Φ z₀.1 z ∈ r.strip := hV₀_sub z₀.1 (hΦ_maps z₀.1 hzU₀)
        have hinv_z : endToDisc (Φ z₀.1 z) = z := hΦ_left z₀.1 z hzU₀
        have heq := hF (Φ z₀.1 z) hΦ_strip (by rw [hinv_z]; exact hzU)
        rw [hinv_z] at heq
        exact (congrFun heq l).symm
      have hinv := aeInvariant (W₀ z₀.1 ∩ U) hWU_open k' 2 hp2 _ _ hae ⟨G, hG_res⟩
      refine ⟨hinv.1, ?_⟩
      rw [← hinv.2.2]
      unfold chartSobolevNorm chartSobolevENorm
      rw [weakJetNormAgreement_ae _ hWU_open k' 2 _ G hG_res,
        weakJetNormAgreement_ae _ (hW_open z₀.1) k' 2 _ G hG]
      have hle_enn : chartJetNormPow (W₀ z₀.1 ∩ U) k' 2 G ^ (1 / (2 : ℝ≥0∞).toReal) ≤
          chartJetNormPow (W₀ z₀.1) k' 2 G ^ (1 / (2 : ℝ≥0∞).toReal) := by
        unfold chartJetNormPow
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun ab _ => ?_) (by positivity)
        exact lintegral_mono_set hWU_sub
      have hfin : chartJetNormPow (W₀ z₀.1) k' 2 G ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
        rw [← weakJetNormAgreement_ae _ (hW_open z₀.1) k' 2 _ G hG]
        exact (aeInvariant _ (hW_open z₀.1) k' 2 hp2 _ _ EventuallyEq.rfl ⟨G, hG⟩).2.1
      exact ENNReal.toReal_mono hfin hle_enn
    refine ⟨fun l => (hcomp l).1, ?_⟩
    have hsum_le : chartSobolevNormVec (W₀ z₀.1 ∩ U) k' 2 F ≤
        chartSobolevNormVec (W₀ z₀.1) k' 2 (fun z => (M (Φ z₀.1 z)).mulVec (h_sub (Φ z₀.1 z))) :=
      Finset.sum_le_sum fun l _ => (hcomp l).2
    calc chartSobolevNormVec (W₀ z₀.1 ∩ U) k' 2 F
        ≤ C_pb * chartSobolevNormVec V' k' 2 (fun y => (M y).mulVec (h_sub y)) := hsum_le.trans h3_le
      _ ≤ C_pb * (C_mul * chartSobolevNormVec V' k' 2 h_sub) :=
          mul_le_mul_of_nonneg_left h2_le hC_pb.le
      _ ≤ C_pb * (C_mul * (C_cyl * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_le hC_mul.le) hC_pb.le
      _ = C_pb * C_mul * C_cyl * Real.sqrt x := by ring
  choose C₀ hC₀_pos hC₀ using hpiece_bound
  refine ⟨((chartMultiIndices k').card : ℝ) * (∑ z₀ : S, C₀ z₀) + 1,
    add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun z₀ _ => (hC₀_pos z₀).le)) one_pos,
    fun h_cyl F x hx hcont hper hp hF => ?_⟩
  have hU_cov : U ⊆ ⋃ z₀ : S, W₀ z₀.1 ∩ U := by
    intro z hz
    have hzK : z ∈ ⋃ i ∈ S, W₀ i := hS_cov (hU_sub hz)
    simp only [mem_iUnion, exists_prop] at hzK
    obtain ⟨z₀, hz₀S, hzW⟩ := hzK
    exact mem_iUnion.mpr ⟨⟨z₀, hz₀S⟩, hzW, hz⟩
  have hcov_res := chartSobolevNormVec_finiteCover_le hU_open (fun z₀ : S => W₀ z₀.1 ∩ U)
    (fun z₀ => (hW_open z₀.1).inter hU_open) hU_cov k' F
    (fun z₀ => (hC₀ z₀ h_cyl F x hx hcont hper hp hF).1)
  refine hcov_res.2.trans ?_
  calc ((chartMultiIndices k').card : ℝ) * ∑ z₀ : S, chartSobolevNormVec (W₀ z₀.1 ∩ U) k' 2 F
      ≤ ((chartMultiIndices k').card : ℝ) * ∑ z₀ : S, C₀ z₀ * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ =>
          (hC₀ z₀ h_cyl F x hx hcont hper hp hF).2) (Nat.cast_nonneg _)
    _ = (((chartMultiIndices k').card : ℝ) * ∑ z₀ : S, C₀ z₀) * Real.sqrt x := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (((chartMultiIndices k').card : ℝ) * (∑ z₀ : S, C₀ z₀) + 1) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper
