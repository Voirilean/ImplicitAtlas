import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Solve
import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Reg

/-!
# Dipole harmonic functions on a compact Riemann surface

Dirichlet's principle: solve `-Δv = Δ(χ · Re (c / z))` weakly, and apply Weyl's lemma.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Metric Set Filter

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDipole

/-! ### The singular model in the plane -/

/-- The cut-off dipole `χ · Re (c / (z - a))`. -/
def sing (a c : ℂ) (χ : ContDiffBump a) (z : ℂ) : ℝ := χ z * (c / (z - a)).re

/-- Its Laplacian, extended by zero at the singularity. -/
def dens (a c : ℂ) (χ : ContDiffBump a) (z : ℂ) : ℝ := if z = a then 0 else lap (sing a c χ) z

section Planar
variable (a c : ℂ) (χ : ContDiffBump a)

theorem differentiableOn_pole : DifferentiableOn ℂ (fun z => c / (z - a)) {a}ᶜ :=
  (differentiableOn_const c).div (differentiableOn_id.sub_const a) fun _ hz => sub_ne_zero.2 hz

theorem sing_smooth : ContDiffOn ℝ ∞ (sing a c χ) {a}ᶜ :=
  χ.contDiff.contDiffOn.mul
    (contDiffOn_re_holomorphic isOpen_compl_singleton (differentiableOn_pole a c))

theorem sing_of_mem_inner {z : ℂ} (hz : z ∈ closedBall a χ.rIn) :
    sing a c χ z = (c / (z - a)).re := by
  unfold sing
  rw [χ.one_of_mem_closedBall hz, one_mul]

theorem sing_eventually_zero {z : ℂ} (hz : z ∉ closedBall a χ.rOut) :
    sing a c χ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [Metric.isClosed_ball.isOpen_compl.mem_nhds hz] with w hw
  unfold sing
  rw [χ.zero_of_le_dist (le_of_lt (not_le.1 hw)), zero_mul]

theorem dens_eq {z : ℂ} (hz : z ≠ a) : dens a c χ z = lap (sing a c χ) z := if_neg hz

theorem dens_zero_near {z : ℂ} (hz : z ∈ ball a χ.rIn) : dens a c χ z = 0 := by
  by_cases h : z = a
  · exact if_pos h
  rw [dens_eq a c χ h]
  have e : sing a c χ =ᶠ[𝓝 z] fun w => (c / (w - a)).re := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact sing_of_mem_inner a c χ (ball_subset_closedBall hw)
  rw [lap_congr e]
  exact lap_re_holomorphic isOpen_compl_singleton (differentiableOn_pole a c) h

theorem dens_zero_far {z : ℂ} (hz : z ∉ closedBall a χ.rOut) : dens a c χ z = 0 := by
  have h : z ≠ a := fun e => hz (by rw [e]; exact mem_closedBall_self χ.rOut_pos.le)
  rw [dens_eq a c χ h, lap_congr (sing_eventually_zero a c χ hz)]
  simp [lap]

theorem dens_continuous : Continuous (dens a c χ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ ball a χ.rIn
  · have e : dens a c χ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact dens_zero_near a c χ hw
    exact continuousAt_const.congr e.symm
  · have h : z ≠ a := fun e => hz (by rw [e]; exact mem_ball_self χ.rIn_pos)
    have e : dens a c χ =ᶠ[𝓝 z] lap (sing a c χ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
      exact dens_eq a c χ hw
    have d1 : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun w => fderiv ℝ (sing a c χ) w v) {a}ᶜ := fun v =>
      ((sing_smooth a c χ).fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply contDiffOn_const
    have d2 : ∀ v : ℂ,
        ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun u => fderiv ℝ (sing a c χ) u v) w v) {a}ᶜ :=
      fun v => ((d1 v).fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply contDiffOn_const
    have l : ContinuousOn (lap (sing a c χ)) {a}ᶜ :=
      ((d2 1).continuousOn.add (d2 Complex.I).continuousOn)
    exact (l.continuousAt (isOpen_compl_singleton.mem_nhds h)).congr e.symm

theorem fderiv_reflect (f : ℂ → ℝ) (b z v : ℂ) :
    fderiv ℝ (fun w => f (b - w)) z v = -fderiv ℝ f (b - z) v := by
  by_cases h : DifferentiableAt ℝ f (b - z)
  · have hd := h.hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub b)
    have e : (fun w => f (b - w)) = f ∘ HSub.hSub b := rfl
    rw [e, hd.fderiv]
    simp
  · have h' : ¬ DifferentiableAt ℝ (fun w => f (b - w)) z := by
      intro c'
      apply h
      have c'' : DifferentiableAt ℝ (fun w => f (b - w)) (b - (b - z)) := by
        rwa [sub_sub_cancel]
      have := c''.comp (b - z) ((differentiableAt_id (𝕜 := ℝ) (x := b - z)).const_sub b)
      simpa [Function.comp_def, sub_sub_cancel] using this
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
    simp

theorem lap_neg (f : ℂ → ℝ) (z : ℂ) : lap (fun w => -f w) z = -lap f z := by
  have e : ∀ v : ℂ, (fun w => fderiv ℝ (fun u => -f u) w v) = fun w => -fderiv ℝ f w v := by
    intro v
    funext w
    rw [fderiv_neg]
    rfl
  simp only [lap, e, fderiv_neg, ContinuousLinearMap.neg_apply]
  ring

theorem lap_reflect (f : ℂ → ℝ) (b z : ℂ) : lap (fun w => f (b - w)) z = lap f (b - z) := by
  have key : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ (fun u => f (b - u)) w v) z v =
      fderiv ℝ (fun w => fderiv ℝ f w v) (b - z) v := by
    intro v
    have e : (fun w => fderiv ℝ (fun u => f (b - u)) w v) =
        fun w => -(fun y => fderiv ℝ f y v) (b - w) := by
      funext w
      exact fderiv_reflect f b w v
    rw [e, fderiv_neg, ContinuousLinearMap.neg_apply,
      fderiv_reflect (fun y => fderiv ℝ f y v), neg_neg]
  simp only [lap, key]

theorem dens_odd (w : ℂ) : dens a c χ (a - w) = -dens a c χ (a + w) := by
  by_cases hw : w = 0
  · simp [hw, dens]
  have h1 : a - w ≠ a := fun e => hw (by simpa using e)
  have h2 : a + w ≠ a := fun e => hw (by simpa using e)
  rw [dens_eq a c χ h1, dens_eq a c χ h2]
  have odd : (fun z => sing a c χ (a + a - z)) = fun z => -sing a c χ z := by
    funext z
    have e1 : a + a - z = a - (z - a) := by ring
    have e2 : a - (z - a) - a = -(z - a) := by ring
    have e3 : χ z = χ (a + (z - a)) := by rw [add_sub_cancel]
    unfold sing
    rw [e1, χ.sub (z - a), ← e3, e2, div_neg, Complex.neg_re, mul_neg]
  have := lap_reflect (sing a c χ) (a + a) (a + w)
  rw [odd, lap_neg, show a + a - (a + w) = a - w by ring] at this
  exact this.symm

theorem dens_integral : ∫ z, dens a c χ z = 0 := by
  have h1 : ∫ w, dens a c χ (a + w) = ∫ z, dens a c χ z := integral_add_left_eq_self _ a
  have h2 : ∫ w, dens a c χ (a + -w) = ∫ w, dens a c χ (a + w) :=
    integral_neg_eq_self (fun w => dens a c χ (a + w)) volume
  have h3 : ∫ w, dens a c χ (a + -w) = -∫ w, dens a c χ (a + w) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show dens a c χ (a + -w) = -dens a c χ (a + w)
    rw [← sub_eq_add_neg]
    exact dens_odd a c χ w
  linarith

end Planar

/-! ### The singular function on the surface -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M]

theorem surf_smooth (p x : M) (c : ℂ) (a : ℂ) (ha : a = chartAt ℂ p p) (χ : ContDiffBump a)
    (hsub : closedBall a χ.rOut ⊆ (chartAt ℂ p).target) :
    ContDiffOn ℝ ∞ (coord x (ext p (sing a c χ)))
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {p}ᶜ) := by
  intro z0 hz0
  apply ContDiffAt.contDiffWithinAt
  by_cases hq : (chartAt ℂ x).symm z0 ∈ (chartAt ℂ p).source
  · have hov : z0 ∈ ov x p := ⟨hz0.1, hq⟩
    have htr : tr x p z0 ≠ a := by
      intro h
      rw [ha] at h
      exact hz0.2 ((chartAt ℂ p).injOn hq (mem_chart_source ℂ p) h)
    have e : coord x (ext p (sing a c χ)) =ᶠ[𝓝 z0] fun z => sing a c χ (tr x p z) := by
      filter_upwards [(isOpen_ov x p).mem_nhds hov] with z hz
      rw [coord_eq_tr _ hz, coord_ext p _ (tr_mem hz).1]
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact ((sing_smooth a c χ).contDiffAt (isOpen_compl_singleton.mem_nhds htr)).comp z0
      ((contDiffOn_tr x p).contDiffAt ((isOpen_ov x p).mem_nhds hov))
  · have hK : IsCompact ((chartAt ℂ p).symm '' closedBall a χ.rOut) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((chartAt ℂ p).continuousOn_symm.mono hsub)
    have hqK : (chartAt ℂ x).symm z0 ∉ (chartAt ℂ p).symm '' closedBall a χ.rOut := by
      rintro ⟨w, hw, e⟩
      exact hq (e ▸ (chartAt ℂ p).map_target (hsub hw))
    have e : coord x (ext p (sing a c χ)) =ᶠ[𝓝 z0] fun _ => (0:ℝ) := by
      filter_upwards [((chartAt ℂ x).continuousAt_symm hz0.1).preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hqK)] with z hz
      show (chartAt ℂ p).source.indicator (fun q => sing a c χ (chartAt ℂ p q))
        ((chartAt ℂ x).symm z) = 0
      by_cases h : (chartAt ℂ x).symm z ∈ (chartAt ℂ p).source
      · rw [indicator_of_mem h]
        have h' : chartAt ℂ p ((chartAt ℂ x).symm z) ∉ closedBall a χ.rOut := fun h' =>
          hz ⟨_, h', (chartAt ℂ p).left_inv h⟩
        exact (sing_eventually_zero a c χ h').self_of_nhds
      · rw [indicator_of_not_mem h]
    exact contDiffAt_const.congr_of_eventuallyEq e

/-- Green's identity for the singular function against a test function supported away from `p`. -/
theorem green (p x : M) (c a : ℂ) (ha : a = chartAt ℂ p p) (χ β : ContDiffBump a)
    (hχβ : χ.rOut < β.rIn) (hsub : closedBall a β.rOut ⊆ (chartAt ℂ p).target)
    {cq : ℂ} {r : ℝ} (hr : closedBall cq r ⊆ (chartAt ℂ x).target)
    (hp : ∀ z ∈ closedBall cq r, (chartAt ℂ x).symm z ≠ p)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball cq r) :
    ∫ z in ball cq r, ⟪grad (coord x (ext p (sing a c χ))) z, grad φ z⟫_ℝ =
      -∫ w, dens a c χ w * ext x φ ((chartAt ℂ p).symm w) := by
  have hsubχ : closedBall a χ.rOut ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (hχβ.le.trans β.rIn_lt_rOut.le)).trans hsub
  set S : M → ℝ := ext p (sing a c χ) with hS
  set Φ : M → ℝ := ext x φ with hΦ
  have sφ : tsupport φ ⊆ (chartAt ℂ x).target :=
    hs.trans (ball_subset_closedBall.trans hr)
  have Φs : Smooth Φ := smooth_ext x hφ hc sφ
  have hL : IsCompact ((chartAt ℂ x).symm '' tsupport φ) :=
    hc.image_of_continuousOn ((chartAt ℂ x).continuousOn_symm.mono sφ)
  have Φz : ∀ q : M, q ∉ (chartAt ℂ x).symm '' tsupport φ → Φ =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
    intro q hq
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hq] with y hy
    exact ext_eq_zero hy
  have pL : p ∉ (chartAt ℂ x).symm '' tsupport φ := by
    rintro ⟨z, hz, e⟩
    exact hp z (ball_subset_closedBall (hs hz)) e
  have Spt : ∀ w ∈ (chartAt ℂ p).target, coord p S =ᶠ[𝓝 w] sing a c χ := by
    intro w hw
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hw] with y hy
    exact coord_ext p _ hy
  set W : Set ℂ := ball cq r ∩ ov x p with hW
  have Wo : IsOpen W := isOpen_ball.inter (isOpen_ov x p)
  have stepA : ∫ z in ball cq r, ⟪grad (coord x S) z, grad φ z⟫_ℝ =
      ∫ z in W, ⟪grad (coord x S) z, grad φ z⟫_ℝ := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_ball inter_subset_left
      fun z hz => ?_
    have zt : z ∈ (chartAt ℂ x).target := hr (ball_subset_closedBall hz.1)
    have zp : (chartAt ℂ x).symm z ∉ (chartAt ℂ p).source := fun h => hz.2 ⟨hz.1, zt, h⟩
    have hK : IsCompact ((chartAt ℂ p).symm '' closedBall a χ.rOut) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt ℂ p).continuousOn_symm.mono hsubχ)
    have zK : (chartAt ℂ x).symm z ∉ (chartAt ℂ p).symm '' closedBall a χ.rOut := by
      rintro ⟨w, hw, e⟩
      exact zp (e ▸ (chartAt ℂ p).map_target (hsubχ hw))
    have e : coord x S =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [((chartAt ℂ x).continuousAt_symm zt).preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds zK)] with y hy
      show (chartAt ℂ p).source.indicator (fun q => sing a c χ (chartAt ℂ p q))
        ((chartAt ℂ x).symm y) = 0
      by_cases h : (chartAt ℂ x).symm y ∈ (chartAt ℂ p).source
      · rw [indicator_of_mem h]
        have h' : chartAt ℂ p ((chartAt ℂ x).symm y) ∉ closedBall a χ.rOut := fun h' =>
          hy ⟨_, h', (chartAt ℂ p).left_inv h⟩
        exact (sing_eventually_zero a c χ h').self_of_nhds
      · rw [indicator_of_not_mem h]
    rw [grad_zero_of_eventually e, inner_zero_left]
  have stepB : ∫ z in W, ⟪grad (coord x S) z, grad φ z⟫_ℝ =
      ∫ z in W, ⟪grad (fun y => coord p S (tr x p y)) z,
        grad (fun y => coord p Φ (tr x p y)) z⟫_ℝ := by
    refine setIntegral_congr_fun Wo.measurableSet fun z hz => ?_
    have e1 : coord x S =ᶠ[𝓝 z] fun y => coord p S (tr x p y) :=
      coord_eventuallyEq S hz.2
    have e2 : φ =ᶠ[𝓝 z] fun y => coord p Φ (tr x p y) := by
      filter_upwards [(isOpen_ov x p).mem_nhds hz.2] with y hy
      rw [← coord_eq_tr Φ hy, coord_ext x φ hy.1]
    show ⟪grad (coord x S) z, grad φ z⟫_ℝ = _
    rw [grad_congr e1, grad_congr e2]
  have himg : tr x p '' W = ov p x ∩ tr p x ⁻¹' ball cq r := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hov⟩, rfl⟩
      exact ⟨tr_mem hov, by rw [mem_preimage, tr_tr hov]; exact hz⟩
    · rintro ⟨hw, hb⟩
      exact ⟨tr p x w, ⟨hb, tr_mem hw⟩, tr_tr hw⟩
  have io : IsOpen (ov p x ∩ tr p x ⁻¹' ball cq r) :=
    (differentiableOn_tr p x).continuousOn.isOpen_inter_preimage (isOpen_ov p x) isOpen_ball
  have stepC : ∫ z in W, ⟪grad (fun y => coord p S (tr x p y)) z,
        grad (fun y => coord p Φ (tr x p y)) z⟫_ℝ =
      ∫ w in tr x p '' W, ⟪grad (coord p S) w, grad (coord p Φ) w⟫_ℝ := by
    refine integral_inner_grad_comp Wo.measurableSet (fun z hz => ?_)
      ((injOn_tr x p).mono inter_subset_right) (fun z hz => ?_) (fun z hz => ?_)
    · exact (differentiableOn_tr x p).differentiableAt ((isOpen_ov x p).mem_nhds hz.2)
    · have m := tr_mem hz.2
      have ne : (chartAt ℂ p).symm (tr x p z) ≠ p := by
        show (chartAt ℂ p).symm (chartAt ℂ p ((chartAt ℂ x).symm z)) ≠ p
        rw [(chartAt ℂ p).left_inv hz.2.2]
        exact hp z (ball_subset_closedBall hz.1)
      exact differentiableAt_of_smooth
        ((chartAt ℂ p).isOpen_inter_preimage_symm isOpen_compl_singleton)
        (surf_smooth p p c a ha χ hsubχ) ⟨m.1, ne⟩
    · exact differentiableAt_of_smooth (chartAt ℂ p).open_target (Φs p) (tr_mem hz.2).1
  set η : ℂ → ℝ := fun w => coord p Φ w * β w with hη
  have ηs : ContDiff ℝ ∞ η :=
    contDiff_mul_of_tsupport (chartAt ℂ p).open_target (Φs p) β.contDiff
      (by rw [β.tsupport_eq]; exact hsub)
  have ηc : HasCompactSupport η := β.hasCompactSupport.mul_left
  have atar : a ∈ (chartAt ℂ p).target := hsub (mem_closedBall_self β.rOut_pos.le)
  have ηz : ∀ w ∈ (chartAt ℂ p).target,
      (chartAt ℂ p).symm w ∉ (chartAt ℂ x).symm '' tsupport φ → η =ᶠ[𝓝 w] fun _ => (0:ℝ) := by
    intro w hw h
    filter_upwards [((chartAt ℂ p).continuousAt_symm hw).preimage_mem_nhds (Φz _ h)] with y hy
    show Φ ((chartAt ℂ p).symm y) * β y = 0
    rw [show Φ ((chartAt ℂ p).symm y) = 0 from hy, zero_mul]
  have pa : (chartAt ℂ p).symm a = p := by rw [ha, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have ηa : η =ᶠ[𝓝 a] fun _ => (0:ℝ) := ηz a atar (by rw [pa]; exact pL)
  have ηsupp : tsupport η ⊆ {a}ᶜ := by
    intro w hw e
    rw [mem_singleton_iff] at e
    subst e
    exact (not_mem_tsupport_iff_eventuallyEq.2 ηa) hw
  have ηone : ∀ w ∈ closedBall a χ.rOut, η =ᶠ[𝓝 w] coord p Φ := by
    intro w hw
    have hw' : w ∈ ball a β.rIn := closedBall_subset_ball hχβ hw
    filter_upwards [isOpen_ball.mem_nhds hw'] with y hy
    show coord p Φ y * β y = coord p Φ y
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one]
  have green := integral_inner_grad_eq_neg_lap (a := sing a c χ) (η := η) (U := {a}ᶜ)
    isOpen_compl_singleton (sing_smooth a c χ) ηs ηc ηsupp
  have stepE : ∫ w in tr x p '' W, ⟪grad (coord p S) w, grad (coord p Φ) w⟫_ℝ =
      ∫ w, ⟪grad (sing a c χ) w, grad η w⟫_ℝ := by
    rw [himg]
    have e1 : ∫ w in ov p x ∩ tr p x ⁻¹' ball cq r, ⟪grad (coord p S) w, grad (coord p Φ) w⟫_ℝ =
        ∫ w in ov p x ∩ tr p x ⁻¹' ball cq r, ⟪grad (sing a c χ) w, grad η w⟫_ℝ := by
      refine setIntegral_congr_fun io.measurableSet fun w hw => ?_
      have wt : w ∈ (chartAt ℂ p).target := hw.1.1
      show ⟪grad (coord p S) w, grad (coord p Φ) w⟫_ℝ = ⟪grad (sing a c χ) w, grad η w⟫_ℝ
      rw [grad_congr (Spt w wt)]
      by_cases h : w ∈ closedBall a χ.rOut
      · rw [grad_congr (ηone w h)]
      · rw [grad_zero_of_eventually (sing_eventually_zero a c χ h), inner_zero_left,
          inner_zero_left]
    rw [e1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    by_cases h : w ∈ closedBall a χ.rOut
    · have wt := hsubχ h
      have wL : (chartAt ℂ p).symm w ∉ (chartAt ℂ x).symm '' tsupport φ := by
        rintro ⟨z, hz, e⟩
        apply hw
        have zt := sφ hz
        have m : (chartAt ℂ p).symm w ∈ (chartAt ℂ x).source :=
          e ▸ (chartAt ℂ x).map_target zt
        refine ⟨⟨wt, m⟩, ?_⟩
        show chartAt ℂ x ((chartAt ℂ p).symm w) ∈ ball cq r
        rw [← e, (chartAt ℂ x).right_inv zt]
        exact hs hz
      rw [grad_zero_of_eventually (ηz w wt wL), inner_zero_right]
    · rw [grad_zero_of_eventually (sing_eventually_zero a c χ h), inner_zero_left]
  have stepF : ∫ w, lap (sing a c χ) w * η w =
      ∫ w, dens a c χ w * Φ ((chartAt ℂ p).symm w) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show lap (sing a c χ) w * η w = dens a c χ w * Φ ((chartAt ℂ p).symm w)
    by_cases hwa : w = a
    · rw [hwa, ηa.self_of_nhds, mul_zero, show dens a c χ a = 0 from if_pos rfl, zero_mul]
    rw [← dens_eq a c χ hwa]
    by_cases h : w ∈ closedBall a χ.rOut
    · rw [(ηone w h).self_of_nhds]
      rfl
    · rw [dens_zero_far a c χ h, zero_mul, zero_mul]
  rw [stepA, stepB, stepC, stepE, green, stepF]

/-! ### Assembly -/

theorem holomorphic_chart (x : M) {F : ℂ → ℂ} {cq : ℂ} {δ : ℝ}
    (hF : DifferentiableOn ℂ F (ball cq δ)) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => F (chartAt ℂ x y))
      ((chartAt ℂ x).source ∩ (chartAt ℂ x) ⁻¹' ball cq δ) := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F (ball cq δ) :=
    contMDiffOn_iff_contDiffOn.2
      ((hF.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn)
  exact h1.comp (contMDiffOn_chart.mono inter_subset_left) inter_subset_right

/-- On every compact Riemann surface there is a harmonic function with a prescribed simple
dipole singularity at one point. -/
theorem dipoleExistence (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) (c : ℂ) :
    ∃ u : M → ℝ,
      (∀ x, x ≠ p → ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ p ∉ V ∧
        ∃ F : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F V ∧ ∀ y ∈ V, u y = (F y).re) ∧
      ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt ℂ p).source ∧
        ∃ H : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H V ∧ ∀ y ∈ V, y ≠ p →
          u y = (c / (chartAt ℂ p y - chartAt ℂ p p)).re + (H y).re := by
  obtain ⟨A⟩ := exists_atlas p
  set a : ℂ := chartAt ℂ p p with ha
  have haz : A.z A.i0 = a := by
    show chartAt ℂ (A.x A.i0) (A.x A.i0) = a
    rw [A.hx0]
  set r0 : ℝ := A.r A.i0 with hr0
  have r0pos : 0 < r0 := A.hr A.i0
  have hsub0 : closedBall a (2*r0) ⊆ (chartAt ℂ p).target := by
    have h := A.hsub A.i0
    rw [A.hx0] at h
    exact h
  let χ : ContDiffBump a := ⟨r0/4, r0/2, by positivity, by linarith⟩
  let β : ContDiffBump a := ⟨3*r0/4, r0, by positivity, by linarith⟩
  have χin : χ.rIn = r0/4 := rfl
  have χout : χ.rOut = r0/2 := rfl
  have χβ : χ.rOut < β.rIn := by
    show r0/2 < 3*r0/4
    linarith
  have hsubβ : closedBall a β.rOut ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (show r0 ≤ 2*r0 by linarith)).trans hsub0
  have hsubχ : closedBall a χ.rOut ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (show r0/2 ≤ 2*r0 by linarith)).trans hsub0
  set f : ℂ → ℝ := dens a c χ with hf
  have fsupp : ∀ z, f z ≠ 0 → z ∈ ball (A.z A.i0) (A.r A.i0) := by
    intro z hz
    rw [haz]
    by_contra h
    exact hz (dens_zero_far a c χ fun h' =>
      h (closedBall_subset_ball (show r0/2 < r0 by linarith) h'))
  obtain ⟨v, an, hv, hg, hb, heq⟩ := exists_weak_solution A f (dens_continuous a c χ) fsupp
    (dens_integral a c χ)
  set S : M → ℝ := ext p (sing a c χ) with hS
  let E : M → (ℂ → ℝ) → ℕ → ℂ → ℝ := fun x G n z =>
    coord x (v n) z + coord x S z - an n - G z
  let Good : M → ℂ → ℝ → (ℂ → ℝ) → Prop := fun x cq δ G =>
    closedBall cq δ ⊆ (chartAt ℂ x).target ∧
    (∀ n, IntegrableOn (fun z => E x G n z ^ 2) (ball cq δ)) ∧
    Tendsto (fun n => ∫ z in ball cq δ, E x G n z ^ 2) atTop (𝓝 0) ∧
    (∀ z ∈ ball cq δ, (chartAt ℂ x).symm z ≠ p → ContinuousAt G z)
  have So : ∀ x : M, IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {p}ᶜ) := fun x =>
    (chartAt ℂ x).isOpen_inter_preimage_symm isOpen_compl_singleton
  have Ss : ∀ x : M, ContDiffOn ℝ ∞ (coord x S)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {p}ᶜ) := fun x =>
    surf_smooth p x c a ha χ hsubχ
  -- two good discs give the same value at a common point
  have cons : ∀ (x1 : M) (c1 : ℂ) (δ1 : ℝ) (G1 : ℂ → ℝ), Good x1 c1 δ1 G1 →
      ∀ (x2 : M) (c2 : ℂ) (δ2 : ℝ) (G2 : ℂ → ℝ), Good x2 c2 δ2 G2 → ∀ y : M, y ≠ p →
      y ∈ (chartAt ℂ x1).source → chartAt ℂ x1 y ∈ ball c1 δ1 →
      y ∈ (chartAt ℂ x2).source → chartAt ℂ x2 y ∈ ball c2 δ2 →
      G1 (chartAt ℂ x1 y) = G2 (chartAt ℂ x2 y) := by
    intro x1 c1 δ1 G1 h1 x2 c2 δ2 G2 h2 y hy y1 b1 y2 b2
    set z1 : ℂ := chartAt ℂ x1 y with hz1
    have z1t : z1 ∈ (chartAt ℂ x1).target := (chartAt ℂ x1).map_source y1
    have z1s : (chartAt ℂ x1).symm z1 = y := (chartAt ℂ x1).left_inv y1
    have z1ov : z1 ∈ ov x1 x2 := ⟨z1t, by
      show (chartAt ℂ x1).symm z1 ∈ (chartAt ℂ x2).source
      rw [z1s]; exact y2⟩
    have z1tr : tr x1 x2 z1 = chartAt ℂ x2 y := by
      show chartAt ℂ x2 ((chartAt ℂ x1).symm z1) = _
      rw [z1s]
    set T : Set ℂ := (ov x1 x2 ∩ tr x1 x2 ⁻¹' ball c2 δ2) ∩ ball c1 δ1 ∩
      ((chartAt ℂ x1).target ∩ (chartAt ℂ x1).symm ⁻¹' {p}ᶜ) with hT
    have To : IsOpen T :=
      (((differentiableOn_tr x1 x2).continuousOn.isOpen_inter_preimage (isOpen_ov x1 x2)
        isOpen_ball).inter isOpen_ball).inter (So x1)
    have z1T : z1 ∈ T := by
      refine ⟨⟨⟨z1ov, ?_⟩, b1⟩, z1t, ?_⟩
      · show tr x1 x2 z1 ∈ ball c2 δ2
        rw [z1tr]; exact b2
      · show (chartAt ℂ x1).symm z1 ≠ p
        rw [z1s]; exact hy
    obtain ⟨ρ0, ρ0pos, hρ0⟩ := Metric.isOpen_iff.1 To z1 z1T
    set ρ : ℝ := ρ0/2 with hρ
    have ρpos : 0 < ρ := by positivity
    have sub : closedBall z1 ρ ⊆ T := (closedBall_subset_ball (by rw [hρ]; linarith)).trans hρ0
    obtain ⟨K, K0, hK⟩ := exists_change_bound x1 x2 (a := z1) (δ := ρ)
      (fun z hz => (sub hz).1.1.1)
    set H : ℂ → ℝ := fun z => G1 z - G2 (tr x1 x2 z) with hH
    have zne : ∀ z ∈ closedBall z1 ρ, (chartAt ℂ x1).symm z ≠ p := fun z hz => (sub hz).2.2
    have zov : ∀ z ∈ closedBall z1 ρ, z ∈ ov x1 x2 := fun z hz => (sub hz).1.1.1
    have trne : ∀ z ∈ closedBall z1 ρ, (chartAt ℂ x2).symm (tr x1 x2 z) ≠ p := by
      intro z hz
      show (chartAt ℂ x2).symm (chartAt ℂ x2 ((chartAt ℂ x1).symm z)) ≠ p
      rw [(chartAt ℂ x2).left_inv (zov z hz).2]
      exact zne z hz
    have trc : ∀ z ∈ closedBall z1 ρ, ContinuousAt (tr x1 x2) z := fun z hz =>
      (differentiableOn_tr x1 x2).continuousOn.continuousAt ((isOpen_ov x1 x2).mem_nhds (zov z hz))
    have G1c : ContinuousOn G1 (closedBall z1 ρ) := fun z hz =>
      (h1.2.2.2 z (sub hz).1.2 (zne z hz)).continuousWithinAt
    have G2c : ContinuousOn (fun z => G2 (tr x1 x2 z)) (closedBall z1 ρ) := fun z hz =>
      (ContinuousAt.comp (g := G2) (h2.2.2.2 _ (sub hz).1.1.2 (trne z hz)) (trc z hz)
        ).continuousWithinAt
    have Hc : ContinuousOn H (closedBall z1 ρ) := G1c.sub G2c
    have wc : ∀ n, ContinuousOn (fun z => coord x1 (v n) z + coord x1 S z) (closedBall z1 ρ) := by
      intro n z hz
      have m := (sub hz).2
      exact ((hv n x1).continuousOn.continuousAt
        ((chartAt ℂ x1).open_target.mem_nhds m.1) |>.add
        ((Ss x1).continuousOn.continuousAt ((So x1).mem_nhds m))).continuousWithinAt
    have E1c : ∀ n, ContinuousOn (E x1 G1 n) (closedBall z1 ρ) := fun n =>
      ((wc n).sub continuousOn_const).sub G1c
    have trw : ∀ n, ∀ z ∈ closedBall z1 ρ, E x2 G2 n (tr x1 x2 z) =
        coord x1 (v n) z + coord x1 S z - an n - G2 (tr x1 x2 z) := by
      intro n z hz
      simp only [E]
      rw [← coord_eq_tr (v n) (zov z hz), ← coord_eq_tr S (zov z hz)]
    have E2c : ∀ n, ContinuousOn (fun z => E x2 G2 n (tr x1 x2 z)) (closedBall z1 ρ) := fun n =>
      (((wc n).sub continuousOn_const).sub G2c).congr (trw n)
    have bound : ∀ n, ∫ z in ball z1 ρ, H z ^ 2 ≤
        2 * (∫ z in ball c1 δ1, E x1 G1 n z ^ 2) +
          2 * (K * ∫ z in ball c2 δ2, E x2 G2 n z ^ 2) := by
      intro n
      have i1 : IntegrableOn (fun z => E x1 G1 n z ^ 2) (ball z1 ρ) :=
        integrableOn_ball_of_continuousOn ((E1c n).pow 2)
      have i2 : IntegrableOn (fun z => E x2 G2 n (tr x1 x2 z) ^ 2) (ball z1 ρ) :=
        integrableOn_ball_of_continuousOn ((E2c n).pow 2)
      have iH : IntegrableOn (fun z => H z ^ 2) (ball z1 ρ) :=
        integrableOn_ball_of_continuousOn (Hc.pow 2)
      have a1 : IntegrableOn (fun z => 2 * E x1 G1 n z ^ 2) (ball z1 ρ) := i1.const_mul 2
      have a2 : IntegrableOn (fun z => 2 * E x2 G2 n (tr x1 x2 z) ^ 2) (ball z1 ρ) :=
        i2.const_mul 2
      have le : ∫ z in ball z1 ρ, H z ^ 2 ≤
          ∫ z in ball z1 ρ, (2 * E x1 G1 n z ^ 2 + 2 * E x2 G2 n (tr x1 x2 z) ^ 2) := by
        refine setIntegral_mono_on iH (a1.add a2) measurableSet_ball fun z hz => ?_
        have id : H z = E x2 G2 n (tr x1 x2 z) - E x1 G1 n z := by
          rw [trw n z (ball_subset_closedBall hz)]
          simp only [E, hH]
          ring
        rw [id]
        nlinarith [sq_nonneg (E x2 G2 n (tr x1 x2 z) + E x1 G1 n z)]
      rw [integral_add a1 a2, integral_mul_left, integral_mul_left] at le
      refine le.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      · exact setIntegral_mono_set (h1.2.1 n) (Eventually.of_forall fun z => sq_nonneg _)
          (show ball z1 ρ ⊆ ball c1 δ1 from
            fun z hz => (sub (ball_subset_closedBall hz)).1.2).eventuallyLE
      · exact hK (fun w => E x2 G2 n w ^ 2) (ball c2 δ2) (fun w => sq_nonneg _) (h2.2.1 n)
          fun z hz => (sub (ball_subset_closedBall hz)).1.1.2
    have zero : ∫ z in ball z1 ρ, H z ^ 2 = 0 := by
      have t : Tendsto (fun n => 2 * (∫ z in ball c1 δ1, E x1 G1 n z ^ 2) +
          2 * (K * ∫ z in ball c2 δ2, E x2 G2 n z ^ 2)) atTop (𝓝 0) := by
        have := (h1.2.2.1.const_mul 2).add ((h2.2.2.1.const_mul K).const_mul 2)
        simpa using this
      exact le_antisymm (ge_of_tendsto' t bound) (integral_nonneg fun z => sq_nonneg _)
    have ae0 : (fun z => H z ^ 2) =ᵐ[volume.restrict (ball z1 ρ)] fun _ => (0:ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
        (integrableOn_ball_of_continuousOn (Hc.pow 2))).1 zero
    have eq0 := Measure.eqOn_open_of_ae_eq ae0 isOpen_ball
      ((Hc.pow 2).mono ball_subset_closedBall) continuousOn_const
    have h0 : H z1 ^ 2 = 0 := eq0 (mem_ball_self ρpos)
    have h0' : G1 z1 - G2 (tr x1 x2 z1) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
    rw [z1tr] at h0'
    exact sub_eq_zero.1 h0'
  -- good discs away from `p`
  have away : ∀ q : M, q ≠ p → ∃ (i : Fin A.n) (δ : ℝ) (F : ℂ → ℂ),
      q ∈ (chartAt ℂ (A.x i)).source ∧ 0 < δ ∧
      (∀ z ∈ closedBall (chartAt ℂ (A.x i) q) δ, (chartAt ℂ (A.x i)).symm z ≠ p) ∧
      DifferentiableOn ℂ F (ball (chartAt ℂ (A.x i) q) δ) ∧
      Good (A.x i) (chartAt ℂ (A.x i) q) δ fun z => (F z).re := by
    intro q hq
    obtain ⟨i, qs, qb⟩ := A.cover q
    set x : M := A.x i with hx
    set cq : ℂ := chartAt ℂ x q with hcq
    have big : closedBall (A.z i) (A.r i) ⊆ (chartAt ℂ x).target :=
      (closedBall_subset_closedBall (by linarith [A.hr i])).trans (A.hsub i)
    set U : Set ℂ := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' {p}ᶜ with hU
    have cqU : cq ∈ U := ⟨(chartAt ℂ x).map_source qs, by
      show (chartAt ℂ x).symm cq ≠ p
      rw [hcq, (chartAt ℂ x).left_inv qs]; exact hq⟩
    have cqb : cq ∈ ball (A.z i) (A.r i) := qb
    obtain ⟨ρ, ρpos, hρ⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (So x)) cq ⟨cqb, cqU⟩
    set δ : ℝ := ρ/4 with hδ
    have δpos : 0 < δ := by positivity
    have sub : closedBall cq (2*δ) ⊆ ball (A.z i) (A.r i) ∩ U :=
      (closedBall_subset_ball (by rw [hδ]; linarith)).trans hρ
    have sδ : closedBall cq δ ⊆ closedBall cq (2*δ) := closedBall_subset_closedBall (by linarith)
    have Bsub : ball cq (2*δ) ⊆ ball (A.z i) (A.r i) := fun z hz =>
      (sub (ball_subset_closedBall hz)).1
    have vs : ∀ n, ContDiffOn ℝ ∞ (coord x (v n)) (chartAt ℂ x).target := fun n => hv n x
    set w : ℕ → ℂ → ℝ := fun n z => coord x (v n) z + coord x S z with hw
    have ws : ∀ n, ContDiffOn ℝ ∞ (w n) U := fun n =>
      ((vs n).mono inter_subset_left).add (Ss x)
    have gv : ∀ n, ContinuousOn (grad (coord x (v n))) (closedBall (A.z i) (A.r i)) := fun n =>
      (continuousOn_grad (chartAt ℂ x).open_target (vs n)).mono big
    have vc : ∀ n, ContinuousOn (coord x (v n)) (closedBall (A.z i) (A.r i)) := fun n =>
      (vs n).continuousOn.mono big
    have gw : ∀ n, ∀ z ∈ ball cq (2*δ), grad (w n) z =
        grad (coord x (v n)) z + grad (coord x S) z := by
      intro n z hz
      have m := (sub (ball_subset_closedBall hz)).2
      exact grad_add (differentiableAt_of_smooth (chartAt ℂ x).open_target (vs n) m.1)
        (differentiableAt_of_smooth (So x) (Ss x) m)
    obtain ⟨F, hF, hlim⟩ := planar_regularity (c := cq) (δ := δ) δpos (So x)
      (fun z hz => (sub hz).2) w an ws
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hg i ε hε
        refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        have e : ∫ z in ball cq (2*δ), ‖grad (w m) z - grad (w n) z‖ ^ 2 =
            ∫ z in ball cq (2*δ), ‖grad (coord x (v m)) z - grad (coord x (v n)) z‖ ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
          show ‖grad (w m) z - grad (w n) z‖ ^ 2 = _
          rw [gw m z hz, gw n z hz, add_sub_add_right_eq_sub]
        rw [e]
        exact setIntegral_mono_set
          (integrableOn_ball_of_continuousOn (((gv m).sub (gv n)).norm.pow 2))
          (Eventually.of_forall fun z => sq_nonneg _) Bsub.eventuallyLE)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hb i ε hε
        refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        have e : ∫ z in ball cq (2*δ), ((w m z - an m) - (w n z - an n)) ^ 2 =
            ∫ z in ball cq (2*δ),
              ((coord x (v m) z - an m) - (coord x (v n) z - an n)) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
          simp only [hw]
          ring
        rw [e]
        exact setIntegral_mono_set
          (integrableOn_ball_of_continuousOn
            ((((vc m).sub continuousOn_const).sub ((vc n).sub continuousOn_const)).pow 2))
          (Eventually.of_forall fun z => sq_nonneg _) Bsub.eventuallyLE)
      (fun φ hφ hc hs => by
        have hs' : tsupport φ ⊆ ball (A.z i) (A.r i) := hs.trans Bsub
        have t := heq i φ hφ hc hs'
        set Λ := ∫ z, f z * ext (A.x i) φ ((chartAt ℂ p).symm z) with hΛ
        have gr := green p x c a ha χ β χβ hsubβ (cq := cq) (r := 2*δ)
          (fun z hz => (sub hz).2.1) (fun z hz => (sub hz).2.2) φ hφ hc hs
        have gφ : Continuous (grad φ) :=
          continuous_iff_continuousOn_univ.2 (continuousOn_grad isOpen_univ hφ.contDiffOn)
        have gS : ContinuousOn (grad (coord x S)) (closedBall cq (2*δ)) :=
          (continuousOn_grad (So x) (Ss x)).mono fun z hz => (sub hz).2
        have e : ∀ n, ∫ z in ball cq (2*δ), ⟪grad (w n) z, grad φ z⟫_ℝ =
            (∫ z in ball (A.z i) (A.r i), ⟪grad (coord x (v n)) z, grad φ z⟫_ℝ) - Λ := by
          intro n
          have i1 : IntegrableOn (fun z => ⟪grad (coord x (v n)) z, grad φ z⟫_ℝ)
              (ball cq (2*δ)) :=
            integrableOn_ball_of_continuousOn (((gv n).mono fun z hz =>
              ball_subset_closedBall (sub hz).1).inner gφ.continuousOn)
          have i2 : IntegrableOn (fun z => ⟪grad (coord x S) z, grad φ z⟫_ℝ)
              (ball cq (2*δ)) :=
            integrableOn_ball_of_continuousOn (gS.inner gφ.continuousOn)
          have e1 : ∫ z in ball cq (2*δ), ⟪grad (w n) z, grad φ z⟫_ℝ =
              ∫ z in ball cq (2*δ),
                (⟪grad (coord x (v n)) z, grad φ z⟫_ℝ + ⟪grad (coord x S) z, grad φ z⟫_ℝ) := by
            refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
            show ⟪grad (w n) z, grad φ z⟫_ℝ = _
            rw [gw n z hz, inner_add_left]
          have e2 : ∫ z in ball (A.z i) (A.r i), ⟪grad (coord x (v n)) z, grad φ z⟫_ℝ =
              ∫ z in ball cq (2*δ), ⟪grad (coord x (v n)) z, grad φ z⟫_ℝ := by
            refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_ball Bsub
              fun z hz => ?_
            rw [grad_zero_of_eventually (not_mem_tsupport_iff_eventuallyEq.1
              fun h => hz.2 (hs h)), inner_zero_right]
          rw [e1, integral_add i1 i2, gr, e2, sub_eq_add_neg]
        have t' := t.sub_const Λ
        rw [sub_self] at t'
        exact t'.congr fun n => (e n).symm)
    have Fsub : closedBall cq δ ⊆ ball cq (3*δ/2) := closedBall_subset_ball (by linarith)
    have reF : ContinuousOn (fun z => (F z).re) (closedBall cq δ) :=
      Complex.continuous_re.comp_continuousOn (hF.continuousOn.mono Fsub)
    refine ⟨i, δ, F, qs, δpos, fun z hz => (sub (sδ hz)).2.2,
      hF.mono (ball_subset_ball (by linarith)), fun z hz => (sub (sδ hz)).2.1, fun n => ?_, hlim,
      fun z hz _ => reF.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
        ball_subset_closedBall)⟩
    refine integrableOn_ball_of_continuousOn (ContinuousOn.pow ?_ 2)
    exact (((ws n).continuousOn.mono fun z hz => (sub (sδ hz)).2).sub continuousOn_const).sub reF
  -- the good disc at `p`
  have atp : ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧ ball a δ ⊆ ball a (r0/4) ∧
      DifferentiableOn ℂ F (ball a δ) ∧
      Good p a δ fun z => (F z).re + sing a c χ z := by
    set δ : ℝ := r0/16 with hδ
    have δpos : 0 < δ := by positivity
    have s2 : closedBall a (2*δ) ⊆ (chartAt ℂ p).target :=
      (closedBall_subset_closedBall (by rw [hδ]; linarith)).trans hsub0
    have Bsub : ball a (2*δ) ⊆ ball (A.z A.i0) (A.r A.i0) := by
      rw [haz]
      exact ball_subset_ball (by rw [hδ, ← hr0]; linarith)
    have big : closedBall a r0 ⊆ (chartAt ℂ p).target :=
      (closedBall_subset_closedBall (by linarith)).trans hsub0
    have vs : ∀ n, ContDiffOn ℝ ∞ (coord p (v n)) (chartAt ℂ p).target := fun n => hv n p
    have gv : ∀ n, ContinuousOn (grad (coord p (v n))) (closedBall a r0) := fun n =>
      (continuousOn_grad (chartAt ℂ p).open_target (vs n)).mono big
    have vc : ∀ n, ContinuousOn (coord p (v n)) (closedBall a r0) := fun n =>
      (vs n).continuousOn.mono big
    have hg0 := hg A.i0
    have hb0 := hb A.i0
    have heq0 := heq A.i0
    rw [haz, A.hx0, ← hr0] at hg0 hb0 heq0
    have Bsub' : ball a (2*δ) ⊆ ball a r0 := ball_subset_ball (by rw [hδ]; linarith)
    obtain ⟨F, hF, hlim⟩ := planar_regularity (c := a) (δ := δ) δpos (chartAt ℂ p).open_target
      s2 (fun n => coord p (v n)) an vs
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hg0 ε hε
        refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        exact setIntegral_mono_set
          (integrableOn_ball_of_continuousOn (((gv m).sub (gv n)).norm.pow 2))
          (Eventually.of_forall fun z => sq_nonneg _) Bsub'.eventuallyLE)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hb0 ε hε
        refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        exact setIntegral_mono_set
          (integrableOn_ball_of_continuousOn
            ((((vc m).sub continuousOn_const).sub ((vc n).sub continuousOn_const)).pow 2))
          (Eventually.of_forall fun z => sq_nonneg _) Bsub'.eventuallyLE)
      (fun φ hφ hc hs => by
        have t := heq0 φ hφ hc (hs.trans Bsub')
        have Λ0 : ∫ z, f z * ext p φ ((chartAt ℂ p).symm z) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
          show f z * ext p φ ((chartAt ℂ p).symm z) = 0
          by_cases h1 : z ∈ ball a (r0/4)
          · rw [hf, dens_zero_near a c χ h1, zero_mul]
          by_cases h2 : z ∈ closedBall a χ.rOut
          · have zt := hsubχ h2
            have e : ext p φ ((chartAt ℂ p).symm z) = φ z := coord_ext p φ zt
            have z0 : φ z = 0 := image_eq_zero_of_nmem_tsupport fun h =>
              h1 (ball_subset_ball (by rw [hδ]; linarith) (hs h))
            rw [e, z0, mul_zero]
          · rw [hf, dens_zero_far a c χ h2, zero_mul]
        rw [Λ0] at t
        refine t.congr fun n => ?_
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_ball Bsub'
          fun z hz => ?_
        rw [grad_zero_of_eventually (not_mem_tsupport_iff_eventuallyEq.1
          fun h => hz.2 (hs h)), inner_zero_right])
    have sδ : closedBall a δ ⊆ closedBall a (2*δ) := closedBall_subset_closedBall (by linarith)
    have Fsub : closedBall a δ ⊆ ball a (3*δ/2) := closedBall_subset_ball (by linarith)
    have reF : ContinuousOn (fun z => (F z).re) (closedBall a δ) :=
      Complex.continuous_re.comp_continuousOn (hF.continuousOn.mono Fsub)
    have eqE : ∀ n, EqOn (fun z => (coord p (v n) z - an n - (F z).re) ^ 2)
        (fun z => E p (fun z => (F z).re + sing a c χ z) n z ^ 2) (ball a δ) := by
      intro n z hz
      have zt : z ∈ (chartAt ℂ p).target := s2 (sδ (ball_subset_closedBall hz))
      have e : coord p S z = sing a c χ z := coord_ext p _ zt
      simp only [E]
      rw [e]
      ring
    refine ⟨δ, F, δpos, ball_subset_ball (by rw [hδ]; linarith),
      hF.mono (ball_subset_ball (by linarith)), sδ.trans s2, fun n => ?_, ?_, fun z hz hne => ?_⟩
    · refine IntegrableOn.congr_fun ?_ (eqE n) measurableSet_ball
      exact integrableOn_ball_of_continuousOn
        (((((vs n).continuousOn.mono (sδ.trans s2)).sub continuousOn_const).sub reF).pow 2)
    · exact hlim.congr fun n => setIntegral_congr_fun measurableSet_ball (eqE n)
    · have za : z ≠ a := by
        intro e
        apply hne
        rw [e, ha, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
      exact (reF.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
        ball_subset_closedBall)).add
        ((sing_smooth a c χ).continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds za))
  choose i δ F hqs δpos hne hF hgood using away
  obtain ⟨δp, Fp, δppos, δpsub, hFp, hgp⟩ := atp
  classical
  let u : M → ℝ := fun q => if h : q = p then 0 else (F q h (chartAt ℂ (A.x (i q h)) q)).re
  have key : ∀ y : M, y ≠ p → ∀ (x : M) (cq : ℂ) (r : ℝ) (G : ℂ → ℝ), Good x cq r G →
      y ∈ (chartAt ℂ x).source → chartAt ℂ x y ∈ ball cq r → u y = G (chartAt ℂ x y) := by
    intro y hy x cq r G hG ys yb
    have e : u y = (F y hy (chartAt ℂ (A.x (i y hy)) y)).re := dif_neg hy
    rw [e]
    exact cons _ _ _ _ (hgood y hy) x cq r G hG y hy (hqs y hy) (mem_ball_self (δpos y hy)) ys yb
  refine ⟨u, fun q hq => ?_, ?_⟩
  · set e := chartAt ℂ (A.x (i q hq)) with he
    refine ⟨e.source ∩ e ⁻¹' ball (e q) (δ q hq), e.isOpen_inter_preimage isOpen_ball,
      ⟨hqs q hq, mem_ball_self (δpos q hq)⟩, ?_, fun y => F q hq (e y),
      holomorphic_chart _ (hF q hq), fun y hy => ?_⟩
    · rintro ⟨h1, h2⟩
      exact hne q hq (e p) (ball_subset_closedBall h2) (e.left_inv h1)
    · have yp : y ≠ p := by
        intro h
        subst h
        exact hne q hq (e y) (ball_subset_closedBall hy.2) (e.left_inv hy.1)
      exact key y yp _ _ _ _ (hgood q hq) hy.1 hy.2
  · set e := chartAt ℂ p with he
    refine ⟨e.source ∩ e ⁻¹' ball a δp, e.isOpen_inter_preimage isOpen_ball,
      ⟨mem_chart_source ℂ p, mem_ball_self δppos⟩, inter_subset_left, fun y => Fp (e y),
      holomorphic_chart _ hFp, fun y hy yp => ?_⟩
    have h := key y yp p a δp _ hgp hy.1 hy.2
    rw [h]
    show (Fp (e y)).re + sing a c χ (e y) = (c / (e y - a)).re + (Fp (e y)).re
    rw [sing_of_mem_inner a c χ (ball_subset_closedBall (δpsub hy.2)), add_comm]

end ImplicitAtlas.Full.DM.Impl.RiemannDipole
end
