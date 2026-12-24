import ImplicitAtlas.Specs.Full.DM.MittagLefflerData

/-!
# The Dolbeault pairing vanishes when every dual differential vanishes at the pole

Knöppel, *Riemann surfaces*, Lemma 9.2.14 (the direction `⇐`) and Theorem 9.2.2: if every dual
meromorphic differential is divisible by the required power of the coordinate at `p`, then on the
wide chart disk the coefficient `(z - c)^{-E p} * g` extends to a holomorphic function.  The
integrand `dbar radial * coefficient` is then `dbar` of a compactly supported `C¹` function, so its
integral is zero.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

/-- If every dual differential vanishes in the local `[D]` frame at `p`, then the integral of
`dbar` of the radial cut-off against the principal coefficient and the dual differential is zero. -/
theorem pairing_zero (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (_hD : (Function.support D).Finite)
    (_hp : E p = D p + 1) (_hne : ∀ x, x ≠ p → E x = D x) (A : PoleChart D p)
    (hV : DualVanishing D E p) :
    ∀ g ∈ diffSpace M 1 (fun x => -D x), A.pairing D E p g = 0 := by
  intro g hg
  obtain ⟨c, hc⟩ : ∃ c, c = chartAt ℂ p p := ⟨_, rfl⟩
  have hct : c ∈ (chartAt ℂ p).target := by rw [hc]; exact mem_chart_target ℂ p
  -- the meromorphic factor of the `E`-frame, so that `xi f g p` is the raw coefficient
  obtain ⟨f, hf⟩ : ∃ f : M → ℂ, f = fun y => (chartAt ℂ p y - c) ^ (-E p) := ⟨_, rfl⟩
  have hxi : ∀ z ∈ (chartAt ℂ p).target, xi f g p z
      = (z - c) ^ (-E p) * (g ((chartAt ℂ p).symm z) * chartFactor M p z) := by
    intro z hz
    unfold xi
    rw [hf]
    dsimp only
    rw [(chartAt ℂ p).right_inv hz, mul_assoc]
  have htarget : ball c (2 * A.r) ⊆ (chartAt ℂ p).target := by
    rw [hc]; exact ball_subset_closedBall.trans A.chart_sub
  -- every point of the wide disk is a removable singularity of the raw coefficient
  have hrem : ∀ z ∈ ball c (2 * A.r), ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧
      xi f g p =ᶠ[𝓝[≠] z] H ∧ (z ≠ c → xi f g p =ᶠ[𝓝 z] H) := by
    intro z hz
    by_cases hzc : z = c
    · obtain ⟨h, hh, e⟩ := hV g hg
      rw [← hc] at hh e
      refine ⟨h, hzc ▸ hh, ?_, fun h' => absurd hzc h'⟩
      rw [hzc]
      have ht : ∀ᶠ w in 𝓝[≠] c, w ∈ (chartAt ℂ p).target :=
        nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds hct)
      filter_upwards [e, ht, self_mem_nhdsWithin] with w hw hwt hwc
      have hw0 : w - c ≠ 0 := sub_ne_zero.2 hwc
      rw [pow_one] at hw
      rw [hxi w hwt, hw, ← mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, one_mul]
    · have ht : z ∈ (chartAt ℂ p).target := htarget hz
      obtain ⟨x, hx⟩ : ∃ x, x = (chartAt ℂ p).symm z := ⟨_, rfl⟩
      have hxp : x ≠ p := by
        intro h
        apply hzc
        have h1 := congrArg (chartAt ℂ p) (hx.symm.trans h)
        rwa [(chartAt ℂ p).right_inv ht, ← hc] at h1
      have hDx : D x = 0 := by
        rw [hx]
        refine A.avoids z ?_ (hx ▸ hxp)
        rw [← hc]
        exact ball_subset_closedBall hz
      obtain ⟨h, hh, e⟩ := hg x
      have hzx : z ∈ dom x p := ⟨ht, by rw [mem_preimage, ← hx]; exact mem_chart_source ℂ x⟩
      have hτ := tr_analytic x p hzx
      have hτz : tr x p z = chartAt ℂ x x := by unfold tr; rw [← hx]
      have e' : ∀ᶠ s in 𝓝 (chartAt ℂ x x),
          g ((chartAt ℂ x).symm s) * chartFactor M x s = h s := by
        filter_upwards [e] with s hs
        simp only [pow_one, neg_neg, hDx, zpow_zero, one_mul] at hs
        exact hs
      have h0 : z - c ≠ 0 := sub_ne_zero.2 hzc
      have hfull : xi f g p =ᶠ[𝓝 z]
          fun w => (w - c) ^ (-E p) * (h (tr x p w) * deriv (tr x p) w) := by
        have htend : Tendsto (tr x p) (𝓝 z) (𝓝 (chartAt ℂ x x)) :=
          hτz ▸ hτ.continuousAt.tendsto
        filter_upwards [(isOpen_dom x p).mem_nhds hzx, htend.eventually e'] with w hw hs
        have e1 := tr_symm x p hw
        rw [hxi w hw.1, factor_comp x p hw, ← hs, e1]
        ring
      refine ⟨_, ?_, hfull.filter_mono nhdsWithin_le_nhds, fun _ => hfull⟩
      have hpow : AnalyticAt ℂ (fun w : ℂ => (w - c) ^ (-E p)) z := by
        have hz' : AnalyticAt ℂ (fun w : ℂ => w ^ (-E p)) (z - c) :=
          (differentiableOn_zpow (-E p) ({0}ᶜ : Set ℂ) (Or.inl (by simp))).analyticAt
            (isOpen_compl_singleton.mem_nhds h0)
        exact hz'.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
      exact hpow.mul ((hh.comp_of_eq hτ hτz).mul (analyticAt_deriv hτ))
  have hF : ∀ z ∈ ball c (2 * A.r), AnalyticAt ℂ (zeta f g p) z := by
    intro z hz
    obtain ⟨H, hH, h1, _⟩ := hrem z hz
    exact hH.congr (zeta_eq f g hH h1).symm
  have hFx : ∀ z ∈ ball c (2 * A.r), z ≠ c → zeta f g p z = xi f g p z := by
    intro z hz hzc
    obtain ⟨H, hH, h1, h2⟩ := hrem z hz
    exact (zeta_eq f g hH h1).eq_of_nhds.trans (h2 hzc).eq_of_nhds.symm
  -- the compactly supported function `radial * F`
  have hβ : ContDiff ℝ 1 (fun w => (beta A.r (Complex.normSq (w - c)) : ℂ)) := radial_contDiff A.r c
  have hβd : Differentiable ℝ (beta A.r) := (beta_contDiff A.r).differentiable le_rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ,
      Φ = fun z => (beta A.r (Complex.normSq (z - c)) : ℂ) * zeta f g p z := ⟨_, rfl⟩
  have hbig : ∀ z ∉ closedBall c A.r, A.r ^ 2 < Complex.normSq (z - c) := by
    intro z hz
    rw [mem_closedBall_iff_norm, not_le] at hz
    rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    exact pow_lt_pow_left₀ hz A.pos.le two_ne_zero
  have hsmall : ∀ z ∈ closedBall c A.r, z ∈ ball c (2 * A.r) := fun z hz =>
    closedBall_subset_ball (by linarith [A.pos]) hz
  have hout : ∀ z ∉ closedBall c A.r, Φ =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [(isCompact_closedBall c A.r).isClosed.isOpen_compl.mem_nhds hz] with w hw
    rw [hΦ]
    dsimp only
    rw [beta_zero A.pos (hbig w hw).le, Complex.ofReal_zero, zero_mul]
  have hΦ1 : ContDiff ℝ 1 Φ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ closedBall c A.r
    · have h2 : ContDiffAt ℝ 1 (zeta f g p) z :=
        ((hF z (hsmall z hz)).contDiffAt (n := 1)).restrict_scalars ℝ
      rw [hΦ]
      exact hβ.contDiffAt.mul h2
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  have hsupp : HasCompactSupport Φ :=
    HasCompactSupport.intro (isCompact_closedBall c A.r) fun z hz => (hout z hz).eq_of_nhds
  have hpt : ∀ z, dbar (A.radial D p) z * ((z - chartAt ℂ p p) ^ (-E p) *
      (g ((chartAt ℂ p).symm z) * chartFactor M p z)) = dbar Φ z := by
    intro z
    have hR : A.radial D p = fun z => (beta A.r (Complex.normSq (z - c)) : ℂ) := by
      rw [hc]; rfl
    rw [← hc, hR]
    by_cases hz : z ∈ closedBall c A.r
    · have hzb := hsmall z hz
      have hFd : DifferentiableAt ℂ (zeta f g p) z := (hF z hzb).differentiableAt
      have hmul : dbar Φ z
          = dbar (fun w => (beta A.r (Complex.normSq (w - c)) : ℂ)) z * zeta f g p z := by
        rw [hΦ, dbar_mul (hβ.differentiable le_rfl z) (hFd.restrictScalars ℝ), dbar_holo hFd,
          mul_zero, add_zero]
      rw [hmul]
      by_cases hzc : z = c
      · have h0 : dbar (fun w => (beta A.r (Complex.normSq (w - c)) : ℂ)) z = 0 := by
          rw [dbar_radial hβd, hzc, sub_self, mul_zero]
        rw [h0, zero_mul, zero_mul]
      · rw [hFx z hzb hzc, hxi z (htarget hzb)]
    · have h0 : dbar (fun w => (beta A.r (Complex.normSq (w - c)) : ℂ)) z = 0 := by
        rw [dbar_radial hβd, beta_deriv_big A.pos (hbig z hz), Complex.ofReal_zero, mul_zero,
          zero_mul]
      rw [h0, zero_mul, dbar_of_zero (hout z hz)]
  unfold PoleChart.pairing
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  exact (integral_dbar hΦ1 hsupp).2

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
end
