import ImplicitAtlas.Specs.Full.EL.LinearizedPerturbation
import ImplicitAtlas.Impl.Full.EL.LinearizedPerturbation.Reduction
import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Sector
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak

/-! Pardon, arXiv:1309.2370v6, B.5.9, the nodal lifting: a weighted solution on a bubble end,
`c + e^{-δ s} ρ`, descends to the punctured disc, extends continuously across the centre since
`δ > 0`, and solves the disc equation there; removability of the node gives `W^{k,2}(D²)`.  The
main ends have the same two rows. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

open ImplicitAtlas.Full.EL MeasureTheory Set Metric Filter Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (finiteCover)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (exponentTwo end_smooth)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (word_restrict word_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extMem_idx)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
  (localEllipticAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open scoped ENNReal Topology ContDiff

/-! ### Changing the function almost everywhere -/

theorem word_congr_left {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord U w f' g
  | [], _, h => EventuallyEq.trans (EventuallyEq.symm hf) h
  | _ :: w, _, ⟨m, h1, h2⟩ => ⟨m, word_congr_left hf w m h1, h2⟩

theorem sobolev_congr {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f f' : PlaneCoord → ℝ}
    (h : IsChartSobolev U k p f) (hf : f =ᵐ[volume.restrict U] f') : IsChartSobolev U k p f' := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun ab hab => ⟨word_congr_left hf _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

theorem sobolev_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} (h : IsChartSobolev U k p f) :
    IsChartSobolev W k p f := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun ab hab => ⟨word_restrict hU hW hWU _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hWU le_rfl)⟩⟩

theorem endSobolev_congr (dir : EndDirection) (N : ℝ) {k : ℕ} {f f' : PlaneCoord → ℝ}
    (h : IsEndSobolev (dir.region N) k f)
    (hf : f =ᵐ[volume.restrict (dir.region N).strip] f') : IsEndSobolev (dir.region N) k f' := by
  obtain ⟨hper, G, hG⟩ := h
  have hSm := (dir.region N).isOpen_strip.measurableSet
  refine ⟨?_, G, fun ab hab => ⟨word_congr_left hf _ _ (hG ab hab).1, (hG ab hab).2⟩⟩
  have h1 := (ae_restrict_iff' hSm).1 hf
  have h2 := (measurePreserving_add_right (volume : Measure PlaneCoord)
    (planeDir 0)).quasiMeasurePreserving.ae h1
  unfold IsEndPeriodic at hper ⊢
  filter_upwards [hper, (ae_restrict_iff' hSm).2 h1, (ae_restrict_iff' hSm).2
    (h2.mono fun y hy (hm : y ∈ (dir.region N).strip) => hy (by
      rw [mem_strip_iff] at hm ⊢
      have e := (dir.region N).distance_add_period y 1
      rw [one_smul] at e
      rwa [e]))] with y a b c
  rw [← c, ← b, a]

theorem chartNorm_zero (U : Set PlaneCoord) (k : ℕ) :
    chartSobolevNorm U k 2 (fun _ => 0) = 0 := by
  have hj : HasChartWeakJet U k 2 (fun _ => (0 : ℝ)) (fun _ _ => 0) := fun ab _ =>
    ⟨word_zero U _, zero_memℒp⟩
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h0 : chartJetNormPow U k 2 (fun _ _ => (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun ab _ => by simp [ENNReal.zero_rpow_of_pos h2]
  have hp : chartSobolevNormPow U k 2 (fun _ => (0 : ℝ)) = 0 :=
    le_antisymm (iInf₂_le_of_le _ hj h0.le) bot_le
  have h3 : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal := by norm_num
  rw [chartSobolevNorm, chartSobolevENorm, hp, ENNReal.zero_rpow_of_pos h3, ENNReal.zero_toReal]

theorem endNorm_zero (r : CylinderRegion) (k : ℕ) {f : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict r.strip] fun _ => 0) : endSobolevNorm r k f = 0 := by
  have hj : HasEndWeakJet r k f (fun _ _ => 0) := fun ab _ =>
    ⟨word_congr_left hf.symm _ _ (word_zero r.strip _), by simp⟩
  have h0 : endJetNormPow r k (fun _ _ => (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun ab _ => by simp
  have hp : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) = 0 := le_antisymm (iInf₂_le_of_le _ hj h0.le) bot_le
  have h3 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [endSobolevNorm, hp, ENNReal.zero_rpow_of_pos h3, ENNReal.zero_toReal]

/-! ### The disc function of a bubble end -/

theorem plane_decomp (w : PlaneCoord) : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

theorem deriv_param (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    fderiv ℝ (bubbleParam dir N) y (planeDir 1) =
      (-dir.outwardSign) • bubbleParam dir N y := by
  have hline : HasDerivAt (fun t : ℝ => y + t • planeDir 1) (planeDir 1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir 1)).const_add y
    rwa [one_smul] at h
  have hP : HasFDerivAt (bubbleParam dir N) (fderiv ℝ (bubbleParam dir N) y)
      (y + (0 : ℝ) • planeDir 1) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_bubbleParam dir N 1).differentiable (by norm_num) y).hasFDerivAt
  have h1 := hP.comp_hasDerivAt (0 : ℝ) hline
  have e : (bubbleParam dir N ∘ fun t : ℝ => y + t • planeDir 1) =
      fun t => Real.exp (-dir.outwardSign * t) • bubbleParam dir N y := by
    funext t
    have hl : ell dir N (y + t • planeDir 1) =
        ell dir N y + ((-dir.outwardSign * t : ℝ) : ℂ) := by
      have h0 : (y + t • planeDir 1) 0 = y 0 := by
        simp [planeDir, EuclideanSpace.single_apply]
      have h1 : (y + t • planeDir 1) 1 = y 1 + t := by
        simp [planeDir, EuclideanSpace.single_apply]
      apply Complex.ext
      · rw [Complex.add_re, Complex.ofReal_re]
        show -(dir.region N).distance (y + t • planeDir 1) =
          -(dir.region N).distance y + -dir.outwardSign * t
        rw [distance_eq, distance_eq, h1]
        ring
      · rw [Complex.add_im, Complex.ofReal_im, add_zero]
        show -dir.outwardSign * (2 * Real.pi) * (y + t • planeDir 1) 0 =
          -dir.outwardSign * (2 * Real.pi) * y 0
        rw [h0]
    rw [Function.comp_apply, bubbleParam_eq, bubbleParam_eq, hl, Complex.exp_add,
      ← Complex.ofReal_exp, mul_comm, ← Complex.real_smul]
    exact toPlane.map_smul _ _
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-dir.outwardSign * t) • bubbleParam dir N y)
      ((-dir.outwardSign) • bubbleParam dir N y) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-dir.outwardSign)).exp).smul_const
      (bubbleParam dir N y)
    simpa using h
  rw [e] at h1
  exact h1.unique h2

section Disc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rotation_injective {J : Matrix ι ι ℝ} (hJ : J * J = -1) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 ≠ 0) {w : ι → ℝ} (h : a • w - b • J.mulVec w = 0) : w = 0 := by
  have h1 : a • (a • w - b • J.mulVec w) + b • J.mulVec (a • w - b • J.mulVec w) = 0 := by
    rw [h, smul_zero, mulVec_zero, smul_zero, add_zero]
  rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, hJ, neg_mulVec, one_mulVec] at h1
  have h2 : (a ^ 2 + b ^ 2) • w = 0 := by
    rw [← h1]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  exact (smul_eq_zero.1 h2).resolve_left hab

set_option maxHeartbeats 1600000 in
theorem bubble_disc {dir : EndDirection} {N δ : ℝ} {k : ℕ} (hk : 6 ≤ k) (hδ : 0 < δ)
    (c : ι → ℝ) (ρ : PlaneCoord → ι → ℝ) (hρ : IsEndSobolevVec (dir.region N) k ρ)
    (op discOp : ChartFirstOrder ι) (J : Matrix ι ι ℝ) (hJ : J * J = -1)
    (hop : op.SmoothEllipticOn (dir.region N).strip)
    (hdisc : discOp.SmoothEllipticOn bubbleDisc)
    (hpull : ∀ y ∈ (dir.region N).strip, ∀ (v : ι → ℝ) (dv : Fin 2 → ι → ℝ),
      op.onJet y v (fun j => ∑ i, (fderiv ℝ (bubbleParam dir N) y (planeDir j)) i • dv i) =
        bubbleTargetPull dir N J (fun _ => discOp.onJet (bubbleParam dir N y) v dv) y)
    (f : PlaneCoord → ι → ℝ) (hf : IsChartSobolevVec bubbleDisc (k - 1) 2 f)
    (hweak : op.WeakEquation (dir.region N).strip
      (fun y => c + Real.exp (-δ * (dir.region N).distance y) • ρ y)
      (bubbleTargetPull dir N J f)) :
    ∃ V : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc k 2 V ∧ ContinuousOn V bubbleDisc ∧
      V 0 = c ∧ ∀ᵐ y ∂volume.restrict (dir.region N).strip,
        V (bubbleParam dir N y) = c + Real.exp (-δ * (dir.region N).distance y) • ρ y := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hSo := (dir.region N).isOpen_strip
  have hDo : IsOpen bubbleDisc := Metric.isOpen_ball
  have E : ∀ i : ι, EndRep dir N k (fun y => ρ y i) := fun i =>
    Classical.choice (exists_endRep hk (hρ i))
  set Q : PlaneCoord → PlaneCoord := fun z => back dir N (Complex.log (toPlane.symm z)) with hQ
  set W : PlaneCoord → ι → ℝ := fun y i =>
    c i + Real.exp (-δ * (dir.region N).distance y) * (E i).F y with hW
  set V : PlaneCoord → ι → ℝ := fun z => if z = 0 then c else W (Q z) with hV
  have hV0 : V 0 = c := if_pos rfl
  have hVne : ∀ z, z ≠ 0 → V z = W (Q z) := fun z hz => if_neg hz
  have hPQ : ∀ z, z ≠ 0 → bubbleParam dir N (Q z) = z := by
    intro z hz
    have hw : toPlane.symm z ≠ 0 := fun h => hz (by
      have := congrArg toPlane h
      simpa using this)
    rw [bubbleParam_eq, hQ, ell_back, Complex.exp_log hw, LinearIsometryEquiv.apply_symm_apply]
  have hdQ : ∀ z, (dir.region N).distance (Q z) = -Real.log ‖z‖ := fun z => by
    rw [hQ, distance_back, Complex.log_re, norm_toPlane_symm]
  have hVP : ∀ y ∈ (dir.region N).strip, V (bubbleParam dir N y) = W y := by
    intro y hy
    have hne := (bubbleParam_mem dir N y hy).2
    rw [hVne _ hne]
    obtain ⟨m, hm⟩ := param_shift dir N (hPQ _ hne)
    funext i
    simp only [hW, hm, (E i).periodic y hy m, (dir.region N).distance_add_period]
  have hdist : ∀ r : ℕ, ContDiff ℝ r fun y : PlaneCoord => (dir.region N).distance y := by
    intro r
    have h1 : ContDiff ℝ r fun y : PlaneCoord => y 1 := contDiff_euclidean.1 contDiff_id 1
    simp_rw [distance_eq]
    exact contDiff_const.mul (h1.sub contDiff_const)
  have hWs : ∀ i, ContDiffOn ℝ 1 (fun y => W y i) (dir.region N).strip := fun i =>
    contDiffOn_const.add (((Real.contDiff_exp.comp
      (contDiff_const.mul (hdist 1))).contDiffOn).mul (E i).smooth)
  have hbr : ∀ b : Branch dir N, ∀ z ∈ b.dom ∩ bubbleDisc, V z = W (b.map z) := by
    intro b z hz
    have h := hVP _ (b.mapsTo_strip hz.1 hz.2)
    rwa [b.right_inv z hz.1] at h
  set U' : Set PlaneCoord := bubbleDisc \ {0} with hU'
  have hU'o : IsOpen U' := hDo.sdiff isClosed_singleton
  have hVat : ∀ i, ∀ z ∈ U', ContDiffAt ℝ 1 (fun z => V z i) z := by
    intro i z hz
    obtain ⟨j, hj⟩ := exists_branch dir N (show z ≠ 0 from hz.2)
    set b := branch dir N j
    have hn : b.dom ∩ bubbleDisc ∈ 𝓝 z := (b.isOpen_dom.inter hDo).mem_nhds ⟨hj, hz.1⟩
    have h1 : ContDiffAt ℝ 1 (fun y => W y i) (b.map z) :=
      (hWs i).contDiffAt (hSo.mem_nhds (b.mapsTo_strip hj hz.1))
    have h2 : ContDiffAt ℝ 1 b.map z := (b.smooth 1).contDiffAt (b.isOpen_dom.mem_nhds hj)
    refine (h1.comp z h2).congr_of_eventuallyEq ?_
    filter_upwards [hn] with w hw
    exact congrFun (hbr b w hw) i
  have hVs : ∀ i, ContDiffOn ℝ 1 (fun z => V z i) U' := fun i z hz =>
    (hVat i z hz).contDiffWithinAt
  have hVc0 : ∀ i, ContinuousAt (fun z => V z i) 0 := by
    intro i
    obtain ⟨M, hM⟩ := (E i).bounded
    have hlim : Tendsto (fun z => V z i - c i) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z : PlaneCoord => ‖z‖ ^ δ * M) ?_ ?_
      · have hb : ball (0 : PlaneCoord) (Real.exp (-1)) ∈ 𝓝 (0 : PlaneCoord) :=
          ball_mem_nhds _ (Real.exp_pos _)
        filter_upwards [hb] with z hz
        by_cases h0 : z = 0
        · subst h0
          rw [hV0, sub_self, norm_zero, norm_zero, Real.zero_rpow hδ.ne', zero_mul]
        have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
        have hd : 1 ≤ (dir.region N).distance (Q z) := by
          rw [hdQ]
          have h := (Real.log_lt_iff_lt_exp hpos).2 (mem_ball_zero_iff.1 hz)
          linarith
        have he : Real.exp (-δ * (dir.region N).distance (Q z)) = ‖z‖ ^ δ := by
          rw [hdQ, Real.rpow_def_of_pos hpos]
          ring_nf
        rw [hVne z h0]
        simp only [hW, add_sub_cancel_left]
        rw [norm_mul, he, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left (by
          rw [Real.norm_eq_abs]
          exact hM _ hd) (Real.rpow_nonneg (norm_nonneg _) _)
      · have h := ((continuous_norm (E := PlaneCoord)).tendsto 0).rpow_const (p := δ)
          (Or.inr hδ.le)
        rw [norm_zero, Real.zero_rpow hδ.ne'] at h
        simpa only [zero_mul] using h.mul_const M
    have h := hlim.add_const (c i)
    simp only [sub_add_cancel, zero_add] at h
    rw [ContinuousAt, hV0]
    exact h
  have hVcont : ContinuousOn V bubbleDisc := by
    refine continuousOn_pi.2 fun i z hz => ?_
    by_cases h0 : z = 0
    · subst h0
      exact (hVc0 i).continuousWithinAt
    · exact (hVat i z ⟨hz, h0⟩).continuousAt.continuousWithinAt
  -- the continuous representative of the right hand side
  have hrep : ∀ i : ι, ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ (0 : ℕ) F bubbleDisc ∧
      (fun z => f z i) =ᵐ[volume.restrict bubbleDisc] F := by
    intro i
    refine representativeEmbedding bubbleDisc hDo (k - 1) 0 2 exponentTwo ?_ _ (hf i)
    have : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ k - 1 by omega)
    unfold ChartSobolevPointwiseCondition
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Nat.cast_zero, sub_zero]
    linarith
  choose F hFs hFae using hrep
  set fc : PlaneCoord → ι → ℝ := fun z i => F i z with hfc
  have hfcc : ContinuousOn fc bubbleDisc :=
    continuousOn_pi.2 fun i => (hFs i).continuousOn
  have hffc : f =ᵐ[volume.restrict bubbleDisc] fc := by
    filter_upwards [ae_all_iff.2 hFae] with z hz
    funext i
    exact hz i
  -- the classical equation on the end
  have hs : (fun y => c + Real.exp (-δ * (dir.region N).distance y) • ρ y)
      =ᵐ[volume.restrict (dir.region N).strip] W := by
    filter_upwards [ae_all_iff.2 fun i => (E i).ae] with y hy
    funext i
    simp only [hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy i]
  have hclass := classical_of_weak hSo op hop hWs hs hweak
  have hdiscae : ∀ᵐ y ∂volume.restrict (dir.region N).strip,
      discOp.applySmooth V (bubbleParam dir N y) = fc (bubbleParam dir N y) := by
    filter_upwards [hclass, ae_strip_of_ae_disc dir N hffc,
      ae_restrict_mem hSo.measurableSet] with y h1 h2 hy
    have hmem := bubbleParam_mem dir N y hy
    have hPd : DifferentiableAt ℝ V (bubbleParam dir N y) :=
      differentiableAt_pi.2 fun i => (hVat i _ ⟨hmem.1, hmem.2⟩).differentiableAt le_rfl
    have hP : DifferentiableAt ℝ (bubbleParam dir N) y :=
      (contDiff_bubbleParam dir N 1).differentiable (by norm_num) y
    have hcomp : W =ᶠ[𝓝 y] V ∘ bubbleParam dir N := by
      filter_upwards [hSo.mem_nhds hy] with x hx
      exact (hVP x hx).symm
    have hfd : ∀ j : Fin 2, fderiv ℝ W y (planeDir j) =
        ∑ i : Fin 2, (fderiv ℝ (bubbleParam dir N) y (planeDir j)) i •
          fderiv ℝ V (bubbleParam dir N y) (planeDir i) := by
      intro j
      rw [hcomp.fderiv_eq, fderiv_comp y hPd hP, ContinuousLinearMap.comp_apply,
        Fin.sum_univ_two]
      conv_lhs => rw [plane_decomp (fderiv ℝ (bubbleParam dir N) y (planeDir j))]
      rw [_root_.map_add, _root_.map_smul, _root_.map_smul]
    have happ : op.applySmooth W y = bubbleTargetPull dir N J
        (fun _ => discOp.applySmooth V (bubbleParam dir N y)) y := by
      have h := hpull y hy (V (bubbleParam dir N y))
        (fun i => fderiv ℝ V (bubbleParam dir N y) (planeDir i))
      unfold ChartFirstOrder.applySmooth
      rw [← hVP y hy]
      simp only [hfd]
      exact h
    rw [happ] at h1
    simp only [bubbleTargetPull] at h1
    rw [h2, deriv_param] at h1
    set a := discOp.applySmooth V (bubbleParam dir N y)
    set w := (-dir.outwardSign) • bubbleParam dir N y with hw
    have hne : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
      intro h0
      have h00 : w 0 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
      have h11 : w 1 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
      have hw0 : w = 0 := by
        rw [plane_decomp w, h00, h11, zero_smul, zero_smul, add_zero]
      rcases smul_eq_zero.1 (hw ▸ hw0) with h | h
      · exact (neg_ne_zero.2 (fun h' => by
          have := abs_sigma dir
          rw [h', abs_zero] at this
          exact zero_ne_one this)) h
      · exact hmem.2 h
    refine sub_eq_zero.1 (rotation_injective hJ hne ?_)
    rw [mulVec_sub, smul_sub, smul_sub]
    have h3 := sub_eq_zero.2 h1.symm
    rw [← h3]
    abel
  have hae : discOp.applySmooth V =ᵐ[volume.restrict bubbleDisc] fc :=
    ae_disc_of_ae_strip dir N (q := fun z => discOp.applySmooth V z = fc z) hdiscae
  -- the disc equation, first away from the centre
  have hsub : U' ⊆ bubbleDisc := diff_subset
  have hop' : discOp.SmoothEllipticOn U' :=
    ⟨fun d i j m => (hdisc.1 d i j m).mono hsub, fun i j m => (hdisc.2.1 i j m).mono hsub,
      fun x hx => hdisc.2.2 x (hsub hx)⟩
  have hpunct : discOp.WeakEquation U' V fc :=
    weak_of_classical hU'o discOp hop' hVs (EventuallyEq.refl _ V)
      (ae_restrict_of_ae_restrict_of_subset hsub hae.symm)
  have hfloc : IsChartSobolevLocVec bubbleDisc (k - 1) 2 fc := by
    intro i O hO hOU
    have hOs : O ⊆ bubbleDisc := subset_closure.trans hOU.2
    exact sobolev_congr (sobolev_restrict hDo hO hOs (hf i))
      (ae_restrict_of_ae_restrict_of_subset hOs (hFae i))
  have hrem := localEllipticAnalysis.2.2.2.2 discOp bubbleDisc {0} hDo hdisc
    (finite_singleton 0) (singleton_subset_iff.2 (mem_ball_self one_pos)) k hk V fc hVcont hfcc
    hfloc hpunct
  -- the global estimate: an interior disc and two sectors
  have hsob : ∀ i : ι, IsChartSobolev bubbleDisc k 2 (fun z => V z i) := by
    intro i
    have h0 : IsChartSobolev (ball (0 : PlaneCoord) (3 / 4)) k 2 (fun z => V z i) := by
      refine hrem.2 i _ isOpen_ball ⟨?_, ?_⟩
      · rw [closure_ball (0 : PlaneCoord) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
        exact isCompact_closedBall _ _
      · rw [closure_ball (0 : PlaneCoord) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
        exact closedBall_subset_ball (by norm_num)
    have hsec : ∀ (b : Branch dir N) (S : Set PlaneCoord), IsOpen S → IsCompact (closure S) →
        closure S ⊆ b.dom → S ⊆ bubbleDisc → IsChartSobolev S k 2 (fun z => V z i) := by
      intro b S hS hSc hSd hS1
      set a : PlaneCoord → ℝ := fun z => Real.exp (-δ * (dir.region N).distance (b.map z)) with ha
      have has : ∀ r : ℕ, ContDiffOn ℝ r a b.dom := fun r =>
        Real.contDiff_exp.comp_contDiffOn
          (contDiffOn_const.mul ((hdist r).comp_contDiffOn (b.smooth r)))
      have htm : Tm b.dom b.map (E i).G 0 (fun z => c i + a z * (E i).G (0, 0) (b.map z)) :=
        Tm.add _ _ _ (Tm.smooth _ _ fun _ => contDiffOn_const) (Tm.term _ _ has (0, 0) le_rfl)
      have h := sector_sobolev (E i) b hS hSc hSd hS1 hk1 htm
      refine sobolev_congr h ?_
      have h00 : (E i).F =ᵐ[volume.restrict (dir.region N).strip] (E i).G (0, 0) :=
        (E i).jet (0, 0) (extMem_idx.mpr (show 0 + 0 ≤ k by omega))
      have hSdom : S ⊆ b.dom := subset_closure.trans hSd
      have hP1 : Differentiable ℝ (bubbleParam dir N) :=
        (contDiff_bubbleParam dir N 1).differentiable (by norm_num)
      have hcomp : ∀ᵐ z ∂volume.restrict S, (E i).F (b.map z) = (E i).G (0, 0) (b.map z) := by
        have h := h00
        rw [Filter.EventuallyEq, ae_restrict_iff' hSo.measurableSet, ae_iff] at h
        rw [ae_restrict_iff' hS.measurableSet, ae_iff]
        refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
          volume hP1.differentiableOn h)
        intro z hz
        rw [mem_setOf_eq, Classical.not_imp] at hz
        refine ⟨b.map z, ?_, b.right_inv z (hSdom hz.1)⟩
        rw [mem_setOf_eq, Classical.not_imp]
        exact ⟨b.mapsTo_strip (hSdom hz.1) (hS1 hz.1), hz.2⟩
      filter_upwards [hcomp, ae_restrict_mem hS.measurableSet] with z hz hzS
      rw [hbr b z ⟨hSdom hzS, hS1 hzS⟩]
      simp only [hW, ha, hz]
    have h0c : Continuous fun z : PlaneCoord => z 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    set S1 : Set PlaneCoord := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 ∧ -(1 / 4) < z 0} with hS1def
    set S2 : Set PlaneCoord := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 ∧ z 0 < 1 / 4} with hS2def
    have hS1o : IsOpen S1 := (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const h0c))
    have hS2o : IsOpen S2 := (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt h0c continuous_const))
    have hcpt : ∀ S : Set PlaneCoord, S ⊆ bubbleDisc → IsCompact (closure S) := fun S hS =>
      (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure
        (closure_minimal (hS.trans ball_subset_closedBall) isClosed_ball)
    have hS1d : S1 ⊆ bubbleDisc := fun z hz => mem_ball_zero_iff.2 hz.2.1
    have hS2d : S2 ⊆ bubbleDisc := fun z hz => mem_ball_zero_iff.2 hz.2.1
    have haxis : ∀ z : PlaneCoord, z 1 = 0 → ‖z‖ = |z 0| := fun z hz => by
      have e : z = z 0 • planeDir 0 := by
        conv_lhs => rw [plane_decomp z, hz, zero_smul, add_zero]
      conv_lhs => rw [e]
      rw [norm_smul, planeDir, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have hre : ∀ z : PlaneCoord, (toPlane.symm z).re = z 0 ∧ (toPlane.symm z).im = z 1 := by
      intro z
      have h0 := toPlane_zero (toPlane.symm z)
      have h1 := toPlane_one (toPlane.symm z)
      rw [LinearIsometryEquiv.apply_symm_apply] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    have hS1c : closure S1 ⊆ (branchPos dir N).dom := by
      have hK : closure S1 ⊆ {z : PlaneCoord | 1 / 2 ≤ ‖z‖ ∧ -(1 / 4) ≤ z 0} :=
        closure_minimal (fun z hz => ⟨hz.1.le, hz.2.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_const h0c))
      intro z hz
      have h := hK hz
      show toPlane.symm z ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff, (hre z).1, (hre z).2]
      by_cases h1 : z 1 = 0
      · have e := haxis z h1
        refine Or.inl (lt_of_not_le fun h0 => ?_)
        rw [abs_of_nonpos h0] at e
        linarith [h.1, h.2]
      · exact Or.inr h1
    have hS2c : closure S2 ⊆ (branchNeg dir N).dom := by
      have hK : closure S2 ⊆ {z : PlaneCoord | 1 / 2 ≤ ‖z‖ ∧ z 0 ≤ 1 / 4} :=
        closure_minimal (fun z hz => ⟨hz.1.le, hz.2.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le h0c continuous_const))
      intro z hz
      have h := hK hz
      show -toPlane.symm z ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, (hre z).1, (hre z).2]
      by_cases h1 : z 1 = 0
      · have e := haxis z h1
        refine Or.inl (neg_pos.2 (lt_of_not_le fun h0 => ?_))
        rw [abs_of_nonneg h0] at e
        linarith [h.1, h.2]
      · exact Or.inr (neg_ne_zero.2 h1)
    set Wc : Fin 3 → Set PlaneCoord := ![ball 0 (3 / 4), S1, S2] with hWc
    have hWo : ∀ j, IsOpen (Wc j) := by
      intro j
      fin_cases j
      · exact isOpen_ball
      · exact hS1o
      · exact hS2o
    have hcov : bubbleDisc ⊆ ⋃ j, Wc j := by
      intro z hz
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [mem_iUnion]
      by_cases h2 : ‖z‖ < 3 / 4
      · exact ⟨0, mem_ball_zero_iff.2 h2⟩
      have h3 : 1 / 2 < ‖z‖ := by
        have := not_lt.1 h2
        linarith
      by_cases h4 : -(1 / 4) < z 0
      · exact ⟨1, h3, h1, h4⟩
      · exact ⟨2, h3, h1, by
          have := not_lt.1 h4
          linarith⟩
    have hWs' : ∀ j, IsChartSobolev (Wc j) k 2 (fun z => V z i) := by
      intro j
      fin_cases j
      · exact h0
      · exact hsec (branchPos dir N) S1 hS1o (hcpt S1 hS1d) hS1c hS1d
      · exact hsec (branchNeg dir N) S2 hS2o (hcpt S2 hS2d) hS2c hS2d
    exact (finiteCover (Fin 3) bubbleDisc hDo Wc hWo hcov k 2 exponentTwo
      (fun _ z => V z i) hWs' (fun z => V z i) (fun _ => EventuallyEq.refl _ _)).1
  refine ⟨V, hsob, hVcont, hV0, ?_⟩
  filter_upwards [hs, ae_restrict_mem hSo.measurableSet] with y h1 hy
  rw [hVP y hy, ← h1]

end Disc

/-! ### The lifting -/

set_option maxHeartbeats 800000 in
theorem proved : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ)
    (δb δm : ℝ), L.data.Admissible k δb δm → L.endDecay →
    ∀ R : ComparisonRealization L.data k δb δm, NodalLifting L k δb δm R := by
  intro ι _ _ L k δb δm hD _ R
  refine (nodalLifting_iff_representative L k δb δm R).2 fun x η hx => ?_
  obtain ⟨s, hs⟩ := R.classSW.exists_rep x
  obtain ⟨h, hh⟩ := R.classTOrd.exists_rep η
  have hsmem := R.classSW.rep_mem x s hs
  have hhmem := R.classTOrd.rep_mem η h hh
  have hWI : IsWeakImage L.data δb δm s (incTgtRep L.data h) :=
    R.realizesW x s _ hs (hx.symm ▸ R.incT_rep η h hh)
  have key : ∀ e, ∃ v : PlaneCoord → ι → ℝ,
      (match ordinaryEndModel L.data δb δm e with
        | none => IsChartSobolevVec bubbleDisc k 2 v ∧ ContinuousOn v bubbleDisc
        | some _ => IsEndSobolevVec (L.data.endData e).region k v) ∧
      (∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip,
        ordinarySrcExpr L.data δb δm (s.1, fun _ => v) e y = srcEndExpr L.data δb δm s e y) ∧
      (∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip,
        (incSrcRep L.data δb δm (s.1, fun _ => v)).2.2 e y = s.2.2 e y) ∧
      (incSrcRep L.data δb δm (s.1, fun _ => v)).2.1 e = s.2.1 e := by
    intro e
    have hSo := (L.data.endData e).region.isOpen_strip
    cases hsp : (L.data.endData e).spectral with
    | bubble J A =>
      have hmodel : ordinaryEndModel L.data δb δm e = none := by
        simp only [ordinaryEndModel, hsp, comparisonWeights]
      have hweight : L.data.endWeight δb δm e = δb := by
        simp only [CylindricalEllipticData.endWeight, hsp, EndSpectralData.weight]
      have hJ : J * J = -1 := by
        have h := (hD.ends e).spectral
        rw [hsp] at h
        exact h.1
      have hext := R.discOp_extension e
      unfold CylindricalEnd.HasBubbleDiscOperator at hext
      rw [hsp] at hext
      have htgt : (incTgtRep L.data h).2 e = bubbleTargetPull (L.data.endData e).direction
          (L.data.endData e).start J (h.2 e) := by
        simp only [incTgtRep, hsp]
      have hsrc : srcEndExpr L.data δb δm s e = fun y =>
          s.2.1 e + Real.exp (-δb * (L.data.endData e).region.distance y) • s.2.2 e y := by
        funext y
        simp only [srcEndExpr, hweight]
      have hfS : IsChartSobolevVec bubbleDisc (k - 1) 2 (h.2 e) := by
        have h' := hhmem.2.1 e
        rw [hmodel] at h'
        exact h'
      have hweak := hWI.2 e
      rw [hsrc, htgt] at hweak
      obtain ⟨V, h1, h2, h3, h4⟩ := bubble_disc hD.order hD.weights.1.1 (s.2.1 e) (s.2.2 e)
        (hsmem.2.2.1 e) (L.data.endData e).op (R.discOp e) J hJ (end_smooth hD e) hext.1 hext.2
        (h.2 e) hfS hweak
      have h4' : ∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip,
          V (bubbleParam (L.data.endData e).direction (L.data.endData e).start y) =
            s.2.1 e + Real.exp (-δb * (L.data.endData e).region.distance y) • s.2.2 e y := h4
      refine ⟨V, ?_, ?_, ?_, ?_⟩
      · rw [hmodel]
        exact ⟨h1, h2⟩
      · filter_upwards [h4'] with y hy
        simp only [ordinarySrcExpr, hmodel]
        rw [hy, hsrc]
      · filter_upwards [h4'] with y hy
        simp only [incSrcRep, ordinarySrcExpr, hmodel]
        rw [hy, h3, add_sub_cancel_left, smul_smul, ← Real.exp_add,
          show δb * (L.data.endData e).region.distance y +
            -δb * (L.data.endData e).region.distance y = 0 by ring, Real.exp_zero, one_smul]
      · simp only [incSrcRep, hmodel]
        exact h3
    | main m =>
      have hmodel : ordinaryEndModel L.data δb δm e = some δm := by
        simp only [ordinaryEndModel, hsp, comparisonWeights]
      have hweight : L.data.endWeight δb δm e = δm := by
        simp only [CylindricalEllipticData.endWeight, hsp, EndSpectralData.weight]
      have hc : s.2.1 e = 0 := hsmem.2.1 e (by rw [hsp]; trivial)
      refine ⟨s.2.2 e, ?_, ?_, ?_, ?_⟩
      · rw [hmodel]
        exact hsmem.2.2.1 e
      · refine Eventually.of_forall fun y => ?_
        simp only [ordinarySrcExpr, hmodel, srcEndExpr, hweight, hc, zero_add]
      · refine Eventually.of_forall fun y => ?_
        simp only [incSrcRep, hmodel]
      · simp only [incSrcRep, hmodel]
        exact hc.symm
  choose v hv using key
  set u : OrdinaryTuple L.data := (s.1, v) with hu
  have hexpr : ∀ e, ∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip,
      ordinarySrcExpr L.data δb δm u e y = srcEndExpr L.data δb δm s e y := fun e => (hv e).2.1
  have hrem : ∀ e, ∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip,
      (incSrcRep L.data δb δm u).2.2 e y = s.2.2 e y := fun e => (hv e).2.2.1
  have hcon : ∀ e, (incSrcRep L.data δb δm u).2.1 e = s.2.1 e := fun e => (hv e).2.2.2
  have hcore : (incSrcRep L.data δb δm u).1 = s.1 := rfl
  refine ⟨u, ⟨hsmem.1, fun e => (hv e).1, fun e => ?_⟩, ?_⟩
  · filter_upwards [hsmem.2.2.2 e, ae_restrict_of_ae_restrict_of_subset
      (L.data.endData e).collar_sub (hexpr e)] with y h1 h2
    rw [h2]
    exact h1
  have hmem : incSrcRep L.data δb δm u ∈ srcSections L.data k δb δm := by
    refine ⟨?_, fun e he => ?_, fun e i => ?_, fun e => ?_⟩
    · rw [hcore]
      exact hsmem.1
    · rw [hcon]
      exact hsmem.2.1 e he
    · refine endSobolev_congr (L.data.endData e).direction (L.data.endData e).start
        (hsmem.2.2.1 e i) ?_
      exact (hrem e).mono fun y hy => (congrFun hy i).symm
    · filter_upwards [hsmem.2.2.2 e, ae_restrict_of_ae_restrict_of_subset
        (L.data.endData e).collar_sub (hrem e)] with y h1 h2
      have e1 : srcEndExpr L.data δb δm (incSrcRep L.data δb δm u) e y =
          srcEndExpr L.data δb δm s e y := by
        simp only [srcEndExpr, hcon, h2]
      rw [hcore, e1]
      exact h1
  obtain ⟨x', hx'⟩ := R.classSW.surj _ hmem
  have hd := R.classSW.rel_add _ _ _ _ hs (R.classSW.rel_smul (-1) _ _ hx')
  have hn := R.classSW.norm_rep _ _ hd
  have hzero : srcNorm L.data k (s + (-1 : ℝ) • incSrcRep L.data δb δm u) = 0 := by
    set t := s + (-1 : ℝ) • incSrcRep L.data δb δm u with ht
    have t1 : ∀ a i, (fun y => t.1 a y i) = fun _ => 0 := fun a i => by
      funext y
      show s.1 a y i + (-1 : ℝ) * s.1 a y i = 0
      ring
    have t2 : ∀ e, t.2.1 e = 0 := fun e => by
      show s.2.1 e + (-1 : ℝ) • (incSrcRep L.data δb δm u).2.1 e = 0
      rw [hcon, neg_one_smul, add_neg_cancel]
    have t3 : ∀ e i, (fun y => t.2.2 e y i)
        =ᵐ[volume.restrict (L.data.endData e).region.strip] fun _ => 0 := fun e i => by
      filter_upwards [hrem e] with y hy
      show s.2.2 e y i + (-1 : ℝ) * (incSrcRep L.data δb δm u).2.2 e y i = 0
      rw [hy]
      ring
    have p1 : L.data.puncturedSobolevNorm k 2 t.1 = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => by
        rw [t1, chartNorm_zero]
    have p2 : ∀ e, ((∑ i, |t.2.1 e i|) +
        endSobolevNormVec (L.data.endData e).region k (t.2.2 e)) = 0 := fun e => by
      have q1 : ∑ i, |t.2.1 e i| = 0 := Finset.sum_eq_zero fun i _ => by
        rw [t2, Pi.zero_apply, abs_zero]
      have q2 : endSobolevNormVec (L.data.endData e).region k (t.2.2 e) = 0 :=
        Finset.sum_eq_zero fun i _ => endNorm_zero _ k (t3 e i)
      rw [q1, q2, add_zero]
    rw [srcNorm, p1, Finset.sum_eq_zero fun e _ => p2 e, add_zero]
  rw [hzero, norm_eq_zero] at hn
  have hxx : x = x' := by
    rw [neg_one_smul, add_neg_eq_zero] at hn
    exact hn
  rw [hxx]
  exact hx'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
