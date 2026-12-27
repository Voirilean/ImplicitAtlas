import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Chart

/-!
# Local sources on the disc of a bubble end

At an interior point of the disc a disc component is its own local source.  At a point of the
boundary circle it is read through a logarithmic branch of the bubble parameter, which carries a
neighbourhood of the point to the start of the end, where the compatibility with the punctured core
supplies a local source (Pardon, arXiv:1309.2370v6, (B.5.8) and §C.5).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Metric Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
  (HasSmoothChartInverse hasSmoothChartInverse_id)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (window isOpen_window)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
  (LocalSource inv_comp ae_comp sig sig_cases dist_sig endWindow end_source)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
open scoped ENNReal Topology ContDiff

/-- A logarithmic branch of the bubble parameter near a non zero point, with its inverse. -/
theorem exists_branch (dir : EndDirection) (N : ℝ) {z : PlaneCoord} (hz : z ≠ 0) :
    ∃ (U : Set PlaneCoord) (β : PlaneCoord → PlaneCoord), IsOpen U ∧ z ∈ U ∧
      (∀ r : ℕ, ContDiffOn ℝ r β U) ∧ (∀ x ∈ U, bubbleParam dir N (β x) = x) ∧
      (∀ x ∈ U, (dir.region N).distance (β x) = -Real.log ‖x‖) ∧ (∀ x ∈ U, |β x 0| < 1) ∧
      ∀ Ω : Set PlaneCoord, IsOpen Ω → Ω ⊆ U → HasSmoothChartInverse Ω β := by
  have hw : toPlane.symm z ≠ 0 := fun h => hz (by
    have := congrArg toPlane h
    simpa using this)
  have hc : ∀ n : ℕ, ContDiff ℝ n (bubbleParam dir N) := fun n => contDiff_bubbleParam dir N n
  have h0c : ContDiff ℝ (0 : ℕ) fun y : PlaneCoord => y 0 := contDiff_euclidean.1 contDiff_id 0
  have him : Continuous fun x : PlaneCoord => (ell dir N x).im := by
    show Continuous fun x : PlaneCoord => -dir.outwardSign * (2 * Real.pi) * x 0
    exact continuous_const.mul h0c.continuous
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  by_cases h : toPlane.symm z ∈ Complex.slitPlane
  · set B := branchPos dir N with hB
    refine ⟨B.dom, B.map, B.isOpen_dom, h, B.smooth, B.right_inv, B.distance,
      fun x hx => ?_, fun Ω hΩ hsub => ?_⟩
    · show |back dir N (Complex.log (toPlane.symm x)) 0| < 1
      rw [back_zero, Complex.log_im, abs_div, abs_mul, abs_neg, abs_sigma, one_mul,
        abs_of_pos h2π, div_lt_one h2π]
      exact (Complex.abs_arg_le_pi _).trans_lt (by linarith [Real.pi_pos])
    · have himg : B.map '' Ω =
          {x | (ell dir N x).im ∈ Ioo (-Real.pi) Real.pi} ∩ bubbleParam dir N ⁻¹' Ω := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hys : toPlane.symm y ∈ Complex.slitPlane := hsub hy
          refine ⟨?_, ?_⟩
          · show (ell dir N (back dir N (Complex.log (toPlane.symm y)))).im ∈
              Ioo (-Real.pi) Real.pi
            rw [ell_back, Complex.log_im]
            exact ⟨Complex.neg_pi_lt_arg _,
              lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hys)⟩
          · show bubbleParam dir N (B.map y) ∈ Ω
            rw [B.right_inv y (hsub hy)]
            exact hy
        · rintro ⟨hx, hxΩ⟩
          refine ⟨bubbleParam dir N x, hxΩ, ?_⟩
          show back dir N (Complex.log (toPlane.symm (bubbleParam dir N x))) = x
          rw [bubbleParam_eq, LinearIsometryEquiv.symm_apply_apply,
            Complex.log_exp hx.1 hx.2.le, back_ell]
      refine ⟨?_, bubbleParam dir N, fun r => (hc r).contDiffOn,
        fun y hy => B.right_inv y (hsub hy)⟩
      rw [himg]
      exact (isOpen_Ioo.preimage him).inter (hΩ.preimage (hc 0).continuous)
  · have h' : -toPlane.symm z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      push_neg at h
      refine Or.inl ?_
      rw [Complex.neg_re, neg_pos]
      exact lt_of_le_of_ne h.1 fun h0 => hw (Complex.ext h0 h.2)
    set B := branchNeg dir N with hB
    refine ⟨B.dom, B.map, B.isOpen_dom, h', B.smooth, B.right_inv, B.distance,
      fun x hx => ?_, fun Ω hΩ hsub => ?_⟩
    · have hxs : -toPlane.symm x ∈ Complex.slitPlane := hx
      have h1 : -Real.pi < Complex.arg (-toPlane.symm x) := Complex.neg_pi_lt_arg _
      have h2 : Complex.arg (-toPlane.symm x) < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hxs)
      show |back dir N (Complex.log (-toPlane.symm x) + Real.pi * Complex.I) 0| < 1
      have e : (Complex.log (-toPlane.symm x) + Real.pi * Complex.I).im =
          Complex.arg (-toPlane.symm x) + Real.pi := by
        rw [Complex.add_im, Complex.log_im]
        simp
      rw [back_zero, e, abs_div, abs_mul, abs_neg, abs_sigma, one_mul,
        abs_of_pos h2π, div_lt_one h2π,
        abs_of_pos (by linarith : (0 : ℝ) < Complex.arg (-toPlane.symm x) + Real.pi)]
      linarith
    · have himg : B.map '' Ω =
          {x | (ell dir N x).im ∈ Ioo 0 (2 * Real.pi)} ∩ bubbleParam dir N ⁻¹' Ω := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hys : -toPlane.symm y ∈ Complex.slitPlane := hsub hy
          have h1 : -Real.pi < Complex.arg (-toPlane.symm y) := Complex.neg_pi_lt_arg _
          have h2 : Complex.arg (-toPlane.symm y) < Real.pi :=
            lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hys)
          refine ⟨?_, ?_⟩
          · show (ell dir N (back dir N
              (Complex.log (-toPlane.symm y) + Real.pi * Complex.I))).im ∈ Ioo 0 (2 * Real.pi)
            have e : (Complex.log (-toPlane.symm y) + Real.pi * Complex.I).im =
                Complex.arg (-toPlane.symm y) + Real.pi := by
              rw [Complex.add_im, Complex.log_im]
              simp
            rw [ell_back, e]
            exact ⟨by linarith, by linarith⟩
          · show bubbleParam dir N (B.map y) ∈ Ω
            rw [B.right_inv y (hsub hy)]
            exact hy
        · rintro ⟨hx, hxΩ⟩
          refine ⟨bubbleParam dir N x, hxΩ, ?_⟩
          show back dir N (Complex.log (-toPlane.symm (bubbleParam dir N x)) +
            Real.pi * Complex.I) = x
          have e1 : -toPlane.symm (bubbleParam dir N x) =
              Complex.exp (ell dir N x - Real.pi * Complex.I) := by
            rw [bubbleParam_eq, LinearIsometryEquiv.symm_apply_apply, Complex.exp_sub,
              Complex.exp_pi_mul_I, div_neg, div_one]
          have e2 : (ell dir N x - Real.pi * Complex.I).im = (ell dir N x).im - Real.pi := by
            rw [Complex.sub_im]
            simp
          rw [e1, Complex.log_exp (by rw [e2]; linarith [hx.1]) (by rw [e2]; linarith [hx.2]),
            sub_add_cancel, back_ell]
      refine ⟨?_, bubbleParam dir N, fun r => (hc r).contDiffOn,
        fun y hy => B.right_inv y (hsub hy)⟩
      rw [himg]
      exact (isOpen_Ioo.preimage him).inter (hΩ.preimage (hc 0).continuous)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

/-- A family on the disc which agrees near the boundary with the end family of a glued sequence
has a local source at every point of the closed disc. -/
theorem disc_source (hD : D.Admissible k δb δm) {s : ℕ → SectionFamily D.A ι}
    {f : ℕ → D.E → PlaneCoord → ι → ℝ} {C : ℝ}
    (hs : ∀ n, D.IsPuncturedSobolevSection D.src k 2 (s n))
    (hf : ∀ n e, IsEndSobolevVec (D.endData e).region k (f n e))
    (hcomp : ∀ n e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      s n (D.endData e).chartIdx ((D.endData e).change y) =
        ((D.endData e).srcFrame y).mulVec (f n e y))
    (hsb : ∀ n, D.puncturedSobolevNorm k 2 (s n) ≤ C)
    (hfb : ∀ n e, endSobolevNormVec (D.endData e).region k (f n e) ≤ C)
    (e : D.E) (w : ℕ → PlaneCoord → ι → ℝ) (C' : ℝ)
    (hw : ∀ n, IsChartSobolevVec bubbleDisc k 2 (w n))
    (hwC : ∀ n, chartSobolevNormVec bubbleDisc k 2 (w n) ≤ C')
    (hfw : ∀ n y, 0 < (D.endData e).region.distance y → (D.endData e).region.distance y ≤ 1 →
      f n e y = w n (bubbleParam (D.endData e).direction (D.endData e).start y))
    (z : PlaneCoord) (hz : z ∈ closure bubbleDisc) :
    LocalSource k bubbleDisc w z := by
  have hball : bubbleDisc = ball (0 : PlaneCoord) 1 := rfl
  have hDo : IsOpen bubbleDisc := hball ▸ isOpen_ball
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hball, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
    exact hz
  rcases hz1.lt_or_eq with hlt | heq
  · refine ⟨bubbleDisc, w, C', bubbleDisc, id, fun _ => 1, hDo, hw, hwC, hDo, ?_,
      fun _ => contDiffOn_id, hasSmoothChartInverse_id _ hDo, fun _ hy => hy,
      fun _ => contDiffOn_const, fun n => Eventually.of_forall fun y => ?_⟩
    · rw [hball, mem_ball_zero_iff]
      exact hlt
    · simp
  have hz0 : z ≠ 0 := fun h => by
    rw [h, norm_zero] at heq
    exact zero_ne_one heq
  obtain ⟨V, β, hVo, hzV, hβs, hβr, hβd, hβ0, hβi⟩ :=
    exists_branch (D.endData e).direction (D.endData e).start hz0
  set E := D.endData e with hE
  have hreg : E.region = E.direction.region E.start := rfl
  have hy0d : E.region.distance (β z) = 0 := by
    rw [hreg, hβd z hzV, heq, Real.log_one, neg_zero]
  have hy0 : β z ∈ closure (endWindow E 0) := by
    have hσ : sig E.direction * sig E.direction = 1 := by
      rcases sig_cases E.direction with h | h <;> rw [h] <;> norm_num
    set c : ℝ → PlaneCoord := fun t => β z + (t * sig E.direction) • planeDir 1 with hc
    have hct : Tendsto c (𝓝[>] 0) (𝓝 (β z)) := by
      have hcc : Continuous c :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have h0 : c 0 = β z := by simp [hc]
      exact h0 ▸ (hcc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hct ?_
    filter_upwards [Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, one_pos⟩] with t ht
    have h1 : (c t) 0 = β z 0 := by simp [hc, planeDir]
    have h2 : (c t) 1 = β z 1 + t * sig E.direction := by simp [hc, planeDir]
    have h3 : sig E.direction * ((c t) 1 - E.start) = t := by
      have h4 : sig E.direction * (β z 1 - E.start) = 0 := by
        have h5 := hy0d
        rw [hreg, dist_sig] at h5
        exact h5
      rw [h2]
      linear_combination h4 + t * hσ
    have h5 := abs_lt.1 (hβ0 z hzV)
    refine ⟨?_, ?_⟩
    · show (c t) 0 ∈ Ioo (-1 : ℝ) 2
      rw [h1]
      exact ⟨h5.1, h5.2.trans one_lt_two⟩
    · show sig E.direction * ((c t) 1 - E.start) ∈ Ioo (0 : ℝ) (((0 : ℕ) : ℝ) + 1)
      rw [h3, Nat.cast_zero, zero_add]
      exact ht
  obtain ⟨U, u, C₀, Ω', Φ, M, hUo, hu, huC, hΩ'o, hy0Ω', hΦs, hΦi, hΦm, hMs, hae⟩ :=
    end_source hD hs hf hcomp hsb hfb e 0 (β z) hy0
  set O : Set PlaneCoord := V ∩ β ⁻¹' Ω' ∩ ball z (1 / 2) with hO
  have hOo : IsOpen O :=
    ((hβs 0).continuousOn.isOpen_inter_preimage hVo hΩ'o).inter isOpen_ball
  have hzO : z ∈ O := ⟨⟨hzV, hy0Ω'⟩, mem_ball_self (by norm_num)⟩
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (hOo.mem_nhds hzO)
  have hbr : ball z r ⊆ V := fun x hx => (hrs (ball_subset_closedBall hx)).1.1
  have hsub : ball z (r / 2) ⊆ closedBall z r :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hsubV : ball z (r / 2) ⊆ V := fun x hx => (hrs (hsub hx)).1.1
  have hmaps : MapsTo β (ball z (r / 2)) Ω' := fun x hx => (hrs (hsub hx)).1.2
  refine ⟨U, u, C₀, ball z (r / 2), Φ ∘ β, fun x => M (β x), hUo, hu, huC, isOpen_ball,
    mem_ball_self (half_pos hr), fun n => (hΦs n).comp ((hβs n).mono hsubV) hmaps,
    inv_comp (hβi _ isOpen_ball hsubV) hΦi hmaps, fun x hx => hΦm (hmaps hx),
    fun n => (hMs n).comp ((hβs n).mono hsubV) hmaps, fun n => ?_⟩
  have h1 : ∀ᵐ y ∂volume.restrict Ω', y ∈ endWindow E 0 → f n e y = M y *ᵥ u n (Φ y) := by
    have h2 := (ae_restrict_iff' (hΩ'o.inter (isOpen_window _ _ _)).measurableSet).1 (hae n)
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hΩ'o.measurableSet] with y hy hm hw'
    exact hy ⟨hm, hw'⟩
  have hW : IsOpen (ball z (r / 2) ∩ bubbleDisc) := isOpen_ball.inter hDo
  have hcl : closure (ball z (r / 2) ∩ bubbleDisc) ⊆ closedBall z (r / 2) :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have hcl' : closure (ball z (r / 2) ∩ bubbleDisc) ⊆ ball z r :=
    hcl.trans (closedBall_subset_ball (by linarith))
  have h3 := ae_comp (U := ball z r) (W := ball z (r / 2) ∩ bubbleDisc) (V' := Ω') (Φ := β)
    isOpen_ball (fun m => (hβs m).mono hbr) (hβi _ isOpen_ball hbr) hW
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl, hcl'⟩ hΩ'o
    (fun x hx => (hrs (ball_subset_closedBall (hcl' hx))).1.2) h1
  filter_upwards [h3, ae_restrict_mem hW.measurableSet] with x hx hxW
  have hxV : x ∈ V := hsubV hxW.1
  have hx1 : ‖x‖ < 1 := by
    have h := hxW.2
    rwa [hball, mem_ball_zero_iff] at h
  have hx2 : 1 / 2 < ‖x‖ := by
    have h := (hrs (hsub hxW.1)).2
    rw [mem_ball, dist_eq_norm] at h
    have h' := norm_sub_norm_le z x
    rw [norm_sub_rev] at h'
    linarith
  have hx0 : 0 < ‖x‖ := by linarith
  have hdx : E.region.distance (β x) = -Real.log ‖x‖ := by rw [hreg, hβd x hxV]
  have hd0 : 0 < E.region.distance (β x) := by
    rw [hdx]
    exact neg_pos.2 (Real.log_neg hx0 hx1)
  have hd1 : E.region.distance (β x) < 1 := by
    rw [hdx, ← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.2 hx0)).trans_lt ?_
    have h : ‖x‖⁻¹ < 2 := by
      rw [inv_eq_one_div, div_lt_iff hx0]
      linarith
    linarith
  have hwin : β x ∈ endWindow E 0 := by
    have h5 := abs_lt.1 (hβ0 x hxV)
    refine ⟨⟨h5.1, h5.2.trans one_lt_two⟩, ?_⟩
    show sig E.direction * ((β x) 1 - E.start) ∈ Ioo (0 : ℝ) (((0 : ℕ) : ℝ) + 1)
    have h6 : E.region.distance (β x) = sig E.direction * ((β x) 1 - E.start) := by
      rw [hreg, dist_sig]
    rw [← h6, Nat.cast_zero, zero_add]
    exact ⟨hd0, hd1⟩
  have e1 : f n e (β x) = w n x := by
    rw [hfw n (β x) hd0 hd1.le, hβr x hxV]
  show w n x = M (β x) *ᵥ u n (Φ (β x))
  rw [← e1]
  exact hx hwin

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
