import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.VectorCohomology.Divisor

/-!
# Duality for `(0,1)`-forms with values in a divisor bundle

Forster, *Lectures on Riemann Surfaces*, §15 and §17.  A form whose pairing with every holomorphic
section of the dual bundle vanishes is `∂̄`-exact.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler.SolveAux

namespace ImplicitAtlas.Full.DM.Impl.Universality.VectorH1

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
variable {D : M → ℤ} {R : M → ℝ} {n : ℕ} {z : Fin n → M}

/-- The coefficient of the dual section `g` on the disc at `x`. -/
def dualCoeff (D : M → ℤ) (g : M → ℂ) (x : M) (ζ : ℂ) : ℂ :=
  g ((chartAt ℂ x).symm ζ) * chartFactor M x ζ * (ζ - chartAt ℂ x x) ^ (-D x)

/-- The pairing of a `(0,1)`-form with a section of the dual bundle. -/
def pair (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (g : M → ℂ) (η : M → ℂ → ℂ) : ℂ :=
  ∑ k, ∫ ζ in disc R (z k), dualCoeff D g (z k) ζ
    * (rho R z k ((chartAt ℂ (z k)).symm ζ) * η (z k) ζ)

omit [CompactSpace M] [ConnectedSpace M] in
theorem dual_ext (hR : Radii D R) {g : M → ℂ} (hg : g ∈ diffSpace M 1 (fun x => -D x)) (x : M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (disc R x) ∧
      ∀ ζ ∈ disc R x, ζ ≠ chartAt ℂ x x → G ζ = dualCoeff D g x ζ := by
  classical
  obtain ⟨h, hh, e⟩ := hg x
  refine ⟨fun ζ => if ζ = chartAt ℂ x x then h (chartAt ℂ x x) else dualCoeff D g x ζ,
    fun ζ hζ => ?_, fun ζ _ hne => if_neg hne⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hc : ζ = chartAt ℂ x x
  · subst hc
    refine hh.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [e] with w hw
    split_ifs with h0
    · rw [h0]
    · have h1 : w - chartAt ℂ x x ≠ 0 := sub_ne_zero.2 h0
      unfold dualCoeff
      rw [pow_one, neg_neg] at hw
      rw [hw, mul_comm ((w - chartAt ℂ x x) ^ D x), mul_assoc, ← zpow_add₀ h1, add_neg_cancel,
        zpow_zero, mul_one]
  have ht := disc_target hR hζ
  obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
  have hyx : y ≠ x := fun h' => hc (by
    rw [← (chartAt ℂ x).right_inv ht, ← hy, h'])
  have hDy : D y = 0 := hR.avoid x y (hy ▸ disc_symm hR hζ) hyx
  have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hdom : ζ ∈ dom y x := ⟨ht, by rw [mem_preimage, ← hy]; exact mem_chart_source ℂ y⟩
  have htr : tr y x ζ = chartAt ℂ y y := by
    show chartAt ℂ y ((chartAt ℂ x).symm ζ) = _
    rw [← hy]
  obtain ⟨h', hh', e'⟩ := hg y
  have han := tr_analytic y x hdom
  have hA : AnalyticAt ℂ (fun ξ => h' (tr y x ξ) * deriv (tr y x) ξ
      * (ξ - chartAt ℂ x x) ^ (-D x)) ζ := by
    refine (AnalyticAt.mul ?_ (analyticAt_deriv han)).mul ?_
    · exact (show AnalyticAt ℂ h' (tr y x ζ) by rwa [htr]).comp han
    · exact analyticAt_zpow' (analyticAt_id.sub analyticAt_const)
        (zpow_ne_zero _ (sub_ne_zero.2 hc))
  refine hA.differentiableAt.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ ξ in 𝓝 ζ, rep 1 g y (tr y x ξ) = h' (tr y x ξ) := by
    have h3 : ∀ᶠ v in 𝓝 (chartAt ℂ y y), rep 1 g y v = h' v := by
      filter_upwards [e'] with v hv
      unfold rep
      rw [hv, neg_neg, hDy, zpow_zero, one_mul]
    exact han.continuousAt.tendsto.eventually (p := fun v => rep 1 g y v = h' v) (htr.symm ▸ h3)
  filter_upwards [(isOpen_dom y x).mem_nhds hdom, h2, eventually_ne_nhds hc] with ξ h4 h5 h6
  rw [if_neg h6, ← h5]
  have h7 := rep_trans 1 g (p := y) (y := x) h4
  rw [pow_one] at h7
  unfold dualCoeff
  rw [← h7]
  unfold rep
  rw [pow_one]

omit [CompactSpace M] [ConnectedSpace M] in
theorem ae_ne_center (x : M) (s : Set ℂ) : ∀ᵐ ζ ∂(volume.restrict s), ζ ≠ chartAt ℂ x x := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  simp

/-- The integrand of the pairing is integrable. -/
theorem pair_integrable (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {g : M → ℂ} (hg : g ∈ diffSpace M 1 (fun x => -D x)) {η : M → ℂ → ℂ} (hη : IsForm D R η)
    (k : Fin n) : IntegrableOn (fun ζ => dualCoeff D g (z k) ζ
      * (rho R z k ((chartAt ℂ (z k)).symm ζ) * η (z k) ζ)) (disc R (z k)) := by
  obtain ⟨G, hG, he⟩ := dual_ext hR hg (z k)
  have hC : Qd R z k ⊆ disc R (z k) := Qd_disc hR k
  have hCc : IsCompact (Qd R z k) := isCompact_closedBall _ _
  have h1 : IntegrableOn (fun ζ => G ζ
      * (rho R z k ((chartAt ℂ (z k)).symm ζ) * η (z k) ζ)) (Qd R z k) := by
    refine ContinuousOn.integrableOn_compact hCc ?_
    refine (hG.continuousOn.mono hC).mul (ContinuousOn.mul ?_ ((hη.1 (z k)).continuousOn.mono hC))
    exact (rho_smooth hR hcov k (z k)).continuousOn.mono (hC.trans fun _ h => disc_target hR h)
  have h2 : IntegrableOn (fun ζ => G ζ
      * (rho R z k ((chartAt ℂ (z k)).symm ζ) * η (z k) ζ)) (disc R (z k)) := by
    refine h1.of_forall_diff_eq_zero isOpen_ball.measurableSet fun ζ hζ => ?_
    have h0 : rho R z k ((chartAt ℂ (z k)).symm ζ) = 0 := by
      by_contra h
      obtain ⟨-, h3⟩ := rho_supp hR h
      rw [(chartAt ℂ (z k)).right_inv (disc_target hR hζ.1)] at h3
      exact hζ.2 (mem_closedBall_iff_norm.2 h3.le)
    rw [h0, zero_mul, mul_zero]
  refine h2.congr ?_
  filter_upwards [ae_ne_center (z k) (disc R (z k)),
    ae_restrict_mem (show MeasurableSet (disc R (z k)) from isOpen_ball.measurableSet)]
    with ζ hζ hm
  rw [he ζ hm hζ]

theorem pair_add (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {g : M → ℂ} (hg : g ∈ diffSpace M 1 (fun x => -D x)) {η η' η'' : M → ℂ → ℂ}
    (hη : IsForm D R η) (hη' : IsForm D R η')
    (h : ∀ x, ∀ ζ ∈ disc R x, η'' x ζ = η x ζ + η' x ζ) :
    pair D R z g η'' = pair D R z g η + pair D R z g η' := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (pair_integrable hR hcov hg hη k) (pair_integrable hR hcov hg hη' k)]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ => ?_
  dsimp only
  rw [h (z k) ζ hζ]
  ring

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pair_smul (a : ℂ) {g : M → ℂ} {η η' : M → ℂ → ℂ}
    (h : ∀ x, ∀ ζ ∈ disc R x, η' x ζ = a * η x ζ) :
    pair D R z g η' = a * pair D R z g η := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_mul_left]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ => ?_
  dsimp only
  rw [h (z k) ζ hζ]
  ring

theorem pair_add_left (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {g g' : M → ℂ} (hg : g ∈ diffSpace M 1 (fun x => -D x))
    (hg' : g' ∈ diffSpace M 1 (fun x => -D x)) {η : M → ℂ → ℂ} (hη : IsForm D R η) :
    pair D R z (g + g') η = pair D R z g η + pair D R z g' η := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (pair_integrable hR hcov hg hη k) (pair_integrable hR hcov hg' hη k)]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ _ => ?_
  show dualCoeff D (g + g') (z k) ζ * _ = dualCoeff D g (z k) ζ * _ + dualCoeff D g' (z k) ζ * _
  unfold dualCoeff
  rw [Pi.add_apply]
  ring

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pair_smul_left (a : ℂ) (g : M → ℂ) (η : M → ℂ → ℂ) :
    pair D R z (a • g) η = a * pair D R z g η := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_mul_left]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ _ => ?_
  show dualCoeff D (a • g) (z k) ζ * _ = a * (dualCoeff D g (z k) ζ * _)
  unfold dualCoeff
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing with a form as a linear functional on the sections of the dual bundle. -/
def pairDual (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {η : M → ℂ → ℂ} (hη : IsForm D R η) : Module.Dual ℂ (diffSpace M 1 (fun x => -D x)) where
  toFun g := pair D R z g.1 η
  map_add' g g' := pair_add_left hR hcov g.2 g'.2 hη
  map_smul' a g := pair_smul_left a g.1 η

/-- **Duality**: a form orthogonal to all holomorphic sections of the dual bundle is exact. -/
theorem exact_of_pair (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {η : M → ℂ → ℂ} (hηf : IsForm D R η)
    (horth : ∀ g ∈ diffSpace M 1 (fun x => -D x), pair D R z g η = 0) :
    ∃ J, IsSec D R J ∧ ∀ x, ∀ ζ ∈ disc R x, dbar (J x) ζ = η x ζ := by
  classical
  obtain ⟨N, hN, F, hsolve⟩ := solve_of_orth (z := z) hR hcov
  have hmem : ∀ J, IsSec D R J → Memℒp (Phi R z (fun x ζ => dbar (J x) ζ)) 2 (mu R z) :=
    fun J hJ => Phi_memℒp hR (isForm_dbar hR hJ)
  let secs : Submodule ℂ (M → ℂ → ℂ) :=
    { carrier := {J | IsSec D R J}
      zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ _ _ => by simp⟩
      add_mem' := fun {J J'} hJ hJ' =>
        ⟨fun x => (hJ.1 x).add (hJ'.1 x), fun x x' ζ h => by
          show J x ζ + J' x ζ = _
          rw [hJ.2 x x' ζ h, hJ'.2 x x' ζ h]
          exact (mul_add _ _ _).symm⟩
      smul_mem' := fun a J hJ =>
        ⟨fun x => (hJ.1 x).const_smul a, fun x x' ζ h => by
          show a * J x ζ = _
          rw [hJ.2 x x' ζ h]
          show a * (_ * J x' _) = _ * (a * J x' _)
          ring⟩ }
  have hdiff : ∀ J ∈ secs, ∀ k, ∀ v ∈ Qd R z k, DifferentiableAt ℝ (J (z k)) v :=
    fun J hJ k v hv => diffAt_of_disc isOpen_ball (hJ.1 (z k)) (Qd_disc hR k hv)
  let ex : secs →ₗ[ℂ] Lp ℂ 2 (mu R z) :=
    { toFun := fun J => (hmem J.1 J.2).toLp _
      map_add' := fun J J' => by
        rw [← Memℒp.toLp_add (hmem J.1 J.2) (hmem J'.1 J'.2)]
        refine Memℒp.toLp_congr (hmem (J + J').1 (J + J').2)
          ((hmem J.1 J.2).add (hmem J'.1 J'.2)) (Eventually.of_forall fun q => ?_)
        rw [Pi.add_apply]
        unfold Phi
        by_cases hq : q.2 ∈ Qd R z q.1
        swap
        · simp only [indicator_of_not_mem hq, add_zero]
        rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
        have h1 := hdiff J.1 J.2 q.1 q.2 hq
        have h2 := hdiff J'.1 J'.2 q.1 q.2 hq
        show dbar (fun v => J.1 (z q.1) v + J'.1 (z q.1) v) q.2 = _
        unfold dbar
        rw [fderiv_add h1 h2]
        simp only [ContinuousLinearMap.add_apply]
        ring
      map_smul' := fun a J => by
        rw [RingHom.id_apply, ← Memℒp.toLp_const_smul a (hmem J.1 J.2)]
        refine Memℒp.toLp_congr (hmem (a • J).1 (a • J).2)
          ((hmem J.1 J.2).const_smul a) (Eventually.of_forall fun q => ?_)
        rw [Pi.smul_apply, smul_eq_mul]
        unfold Phi
        by_cases hq : q.2 ∈ Qd R z q.1
        swap
        · simp only [indicator_of_not_mem hq, mul_zero]
        rw [indicator_of_mem hq, indicator_of_mem hq]
        have h1 := hdiff J.1 J.2 q.1 q.2 hq
        show dbar (fun v => a * J.1 (z q.1) v) q.2 = _
        unfold dbar
        rw [fderiv_const_mul h1]
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring }
  set b : Lp ℂ 2 (mu R z) := (Phi_memℒp hR hηf).toLp _ with hb
  have hbae : b =ᵐ[mu R z] Phi R z η := (Phi_memℒp hR hηf).coeFn_toLp
  let Λ : Lp ℂ 2 (mu R z) →ₗ[ℂ] (N → ℂ) :=
    LinearMap.pi fun m => (innerSL ℂ (F m) : Lp ℂ 2 (mu R z) →ₗ[ℂ] ℂ)
  have hΛ : ∀ f m, Λ f m = ⟪F m, f⟫_ℂ := fun _ _ => rfl
  have hrange : Λ b ∈ LinearMap.range (Λ.comp ex) := by
    by_contra hnot
    obtain ⟨μ, hμ, hμ0⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hnot inferInstance
    set cm : N → ℂ := fun m => μ (Pi.single m 1) with hcm
    have hμe : ∀ v : N → ℂ, μ v = ∑ m, v m * cm m := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      have e : (fun j => if m = j then (1:ℂ) else 0) = Pi.single m 1 := by
        funext j
        by_cases h : m = j
        · subst h; simp
        · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
      rw [e]
    obtain ⟨Fs, hFs⟩ : ∃ Fs : Lp ℂ 2 (mu R z), ∀ f, ⟪Fs, f⟫_ℂ = μ (Λ f) := by
      refine ⟨∑ m, (starRingEnd ℂ) (cm m) • F m, fun f => ?_⟩
      rw [sum_inner, hμe]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left, Complex.conj_conj, hΛ, mul_comm]
    obtain ⟨Fr, hFr⟩ : ∃ Fr : Fin n × ℂ → ℂ, Fr = ⇑Fs := ⟨_, rfl⟩
    have hFi : Integrable Fr (mu R z) := by rw [hFr]; exact (Lp.memℒp Fs).integrable (by norm_num)
    have hpair : ∀ (θ : M → ℂ → ℂ), IsForm D R θ → ∀ ψ : Lp ℂ 2 (mu R z),
        ψ =ᵐ[mu R z] Phi R z θ →
        ⟪Fs, ψ⟫_ℂ = ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * θ (z k) v := by
      intro θ hθ ψ hψ
      have h1 : ⟪Fs, ψ⟫_ℂ = ∫ q, (starRingEnd ℂ) (Fr q) * Phi R z θ q ∂(mu R z) := by
        rw [L2.inner_def, hFr]
        refine integral_congr_ae ?_
        filter_upwards [hψ] with q hq
        rw [hq, RCLike.inner_apply]
      have h2 : Integrable (fun q => (starRingEnd ℂ) (Fr q) * Phi R z θ q) (mu R z) := by
        have h3 : Integrable (fun q => ⟪Fs q, ψ q⟫_ℂ) (mu R z) := L2.integrable_inner Fs ψ
        refine h3.congr ?_
        filter_upwards [hψ] with q hq
        rw [hq, RCLike.inner_apply, hFr]
      rw [h1, int_mu h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
      show _ * Phi R z θ (k, v) = _
      have e : Phi R z θ (k, v) = θ (z k) v := indicator_of_mem hv _
      rw [e]
    have hex : ∀ J, IsSec D R J →
        ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * dbar (J (z k)) v = 0 := by
      intro J hJ
      have h1 := hpair (fun x ζ => dbar (J x) ζ) (isForm_dbar hR hJ) (ex ⟨J, hJ⟩)
        (hmem J hJ).coeFn_toLp
      rw [← h1, hFs]
      have h3 : μ (Λ (ex ⟨J, hJ⟩)) ∈ (LinearMap.range (Λ.comp ex)).map μ :=
        Submodule.mem_map_of_mem ⟨⟨J, hJ⟩, rfl⟩
      rw [hμ0] at h3
      exact (Submodule.mem_bot ℂ).1 h3
    -- holomorphic representatives
    have hG := gg_holomorphic (D := D) hR hFi hex
    choose G hGd hGae using hG
    have hglue : ∀ x x' : M, ∀ ζ ∈ ovl R x x', G x ζ = deriv (tr x' x) ζ
        * tf D x' x ((chartAt ℂ x).symm ζ) * G x' (tr x' x ζ) := by
      intro x x'
      have hW := isOpen_ovl (R := R) x x'
      have hGx' : ContinuousOn (G x') (disc R x') := (hGd x').continuousOn
      have hcont : ContinuousOn (fun ζ => deriv (tr x' x) ζ * tf D x' x ((chartAt ℂ x).symm ζ)
          * G x' (tr x' x ζ)) (ovl R x x') := by
        intro ζ hζ
        obtain ⟨hζx, hd⟩ := of_ovl hζ
        have h1 : ContinuousAt (deriv (tr x' x)) ζ :=
          (analyticAt_deriv (tr_analytic x' x hζ.2.1)).continuousAt
        have h2 : ContinuousAt (fun ξ => tf D x' x ((chartAt ℂ x).symm ξ)) ζ := by
          have hm : tr x' x ζ ∈ ovl R x' x := by
            refine mem_ovl hR hζ.2.2 ?_
            rw [ovl_symm x x' hζ]; exact disc_symm hR hζx
          have h3 := (tf_analytic (D := D) hR hm).continuousAt.comp
            (tr_analytic x' x hζ.2.1).continuousAt
          refine h3.congr ?_
          filter_upwards [hW.mem_nhds hζ] with ξ hξ
          show tf D x' x ((chartAt ℂ x').symm (tr x' x ξ)) = _
          rw [ovl_symm x x' hξ]
        have h4 : ContinuousAt (fun ξ => G x' (tr x' x ξ)) ζ :=
          (hGx'.continuousAt (isOpen_ball.mem_nhds hζ.2.2)).comp
            (tr_analytic x' x hζ.2.1).continuousAt
        exact ((h1.mul h2).mul h4).continuousWithinAt
      have hnull : ∀ᵐ ζ ∂(volume.restrict (ovl R x x')),
          gg D R z Fr x' (tr x' x ζ) = G x' (tr x' x ζ) := by
        set Nb : Set ℂ := {w | w ∈ disc R x' ∧ gg D R z Fr x' w ≠ G x' w} with hNb
        have hNb0 : volume Nb = 0 := by
          have h1 := (ae_restrict_iff' isOpen_ball.measurableSet).1 (hGae x')
          rw [ae_iff] at h1
          refine measure_mono_null (fun w hw => ?_) h1
          show ¬ (w ∈ disc R x' → gg D R z Fr x' w = G x' w)
          exact fun h => hw.2 (h hw.1)
        have himg : volume (tr x x' '' (Nb ∩ ovl R x' x)) = 0 :=
          addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
            (fun w hw => ((tr_analytic x x' hw.2.2.1).differentiableAt.restrictScalars
              ℝ).differentiableWithinAt)
            (measure_mono_null inter_subset_left hNb0)
        rw [ae_restrict_iff' hW.measurableSet, ae_iff]
        refine measure_mono_null (fun ζ hζ => ?_) himg
        have hζ' : ¬ (ζ ∈ ovl R x x' → gg D R z Fr x' (tr x' x ζ) = G x' (tr x' x ζ)) := hζ
        rw [Classical.not_imp] at hζ'
        obtain ⟨ho, hn⟩ := hζ'
        obtain ⟨hζx, hd⟩ := of_ovl ho
        have hm : tr x' x ζ ∈ ovl R x' x := by
          refine mem_ovl hR ho.2.2 ?_
          rw [ovl_symm x x' ho]; exact disc_symm hR hζx
        refine ⟨tr x' x ζ, ⟨⟨ho.2.2, hn⟩, hm⟩, ?_⟩
        show chartAt ℂ x ((chartAt ℂ x').symm (tr x' x ζ)) = ζ
        rw [ovl_symm x x' ho]
        exact (chartAt ℂ x).right_inv (disc_target hR hζx)
      have hae : G x =ᵐ[volume.restrict (ovl R x x')] fun ζ => deriv (tr x' x) ζ
          * tf D x' x ((chartAt ℂ x).symm ζ) * G x' (tr x' x ζ) := by
        have h1 : ∀ᵐ ζ ∂(volume.restrict (ovl R x x')), gg D R z Fr x ζ = G x ζ :=
          ae_restrict_of_ae_restrict_of_subset
            (show ovl R x x' ⊆ disc R x from inter_subset_left) (hGae x)
        filter_upwards [h1, hnull, ae_restrict_mem hW.measurableSet] with ζ a b hζ
        rw [← a, ← b]
        exact gg_glue hR Fr hζ
      exact Measure.eqOn_open_of_ae_eq hae hW
        ((hGd x).continuousOn.mono inter_subset_left) hcont
    set gl : M → ℂ := fun y => G y (chartAt ℂ y y) * (0:ℂ) ^ (D y) with hgl
    have hident : ∀ x, ∀ ζ ∈ disc R x, gl ((chartAt ℂ x).symm ζ) * chartFactor M x ζ
        = (ζ - chartAt ℂ x x) ^ (D x) * G x ζ := by
      intro x ζ hζ
      have ht := disc_target hR hζ
      have hinv := (chartAt ℂ x).right_inv ht
      have hdy := disc_symm hR hζ
      by_cases hyx : (chartAt ℂ x).symm ζ = x
      · have hζc : ζ = chartAt ℂ x x := by rw [← hinv, hyx]
        rw [hyx, hζc, chartFactor_center, mul_one, sub_self]
        simp only [hgl]
        ring
      have hDy : D ((chartAt ℂ x).symm ζ) = 0 := hR.avoid x _ hdy hyx
      obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
      rw [← hy] at hyx hDy hdy ⊢
      have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
        (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
      have htr : tr x y (chartAt ℂ y y) = ζ := by
        show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y y)) = ζ
        rw [hsy, hy, hinv]
      have hm : chartAt ℂ y y ∈ ovl R y x :=
        mem_ovl hR (center_disc hR y) (by rw [hsy]; exact hdy)
      have h1 := hglue y x _ hm
      rw [htr, hsy] at h1
      have htf : tf D x y y = (ζ - chartAt ℂ x x) ^ (D x) := by
        unfold tf
        rw [if_neg (Ne.symm hyx)]
        have h2 : fr D y y = 1 := by unfold fr; rw [hDy, neg_zero, zpow_zero]
        have h3 : chartAt ℂ x y = ζ := by rw [hy, hinv]
        rw [h2]
        unfold fr
        rw [h3, one_div, zpow_neg, inv_inv]
      have hcf : chartFactor M x ζ = deriv (tr y x) ζ := by
        unfold chartFactor
        rw [← hy]
        rfl
      have hζd : ζ ∈ dom y x := ⟨ht, by rw [mem_preimage, ← hy]; exact mem_chart_source ℂ y⟩
      have hmul := deriv_tr_mul (x := x) (x' := y) hζd
      have hback : tr y x ζ = chartAt ℂ y y := by
        show chartAt ℂ y ((chartAt ℂ x).symm ζ) = _
        rw [← hy]
      rw [hback] at hmul
      have hg : gl y = G y (chartAt ℂ y y) := by
        simp only [hgl]
        rw [hDy, zpow_zero, mul_one]
      rw [hg, h1, htf, hcf]
      linear_combination ((ζ - chartAt ℂ x x) ^ (D x) * G x ζ) * hmul
    have hgl_mem : gl ∈ diffSpace M 1 (fun x => -D x) := by
      intro x
      refine ⟨G x, (hGd x).analyticAt (isOpen_ball.mem_nhds (center_disc hR x)), ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show chartAt ℂ x x ∈ ball _ _ from center_disc hR x)]
        with ζ hζ
      rw [pow_one, neg_neg]
      exact hident x ζ hζ
    -- the linear form is the pairing with `gl`
    set θ : Fin n → M → ℂ → ℂ := fun j x ζ => rho R z j ((chartAt ℂ x).symm ζ) * η x ζ with hθ
    have hθf : ∀ j, IsForm D R (θ j) := by
      intro j
      refine ⟨fun x => ?_, fun x x' ζ hζ => ?_⟩
      · exact ((rho_smooth hR hcov j x).mono fun _ h => disc_target hR h).mul (hηf.1 x)
      · show rho R z j ((chartAt ℂ x).symm ζ) * η x ζ = _ * _
          * (rho R z j ((chartAt ℂ x').symm (tr x' x ζ)) * η x' (tr x' x ζ))
        rw [ovl_symm x x' hζ, hηf.2 x x' ζ hζ]
        ring
    have hsplit : ⟪Fs, b⟫_ℂ
        = ∑ j, ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * θ j (z k) v := by
      rw [hpair η hηf b hbae, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : ∀ j, IntegrableOn (fun v => (starRingEnd ℂ) (Fr (k, v)) * θ j (z k) v)
          (Qd R z k) := by
        intro j
        have h1 : IntegrableOn (fun v => (starRingEnd ℂ) (Fr (k, v))) (Qd R z k) :=
          Complex.conjCLE.toContinuousLinearMap.integrable_comp (piece_integrable hFi k)
        exact IntegrableOn.mul_continuousOn h1
          ((hθf j).1 (z k) |>.continuousOn.mono (Qd_disc hR k)) (isCompact_closedBall _ _)
      rw [← integral_finset_sum _ fun j _ => hi j]
      refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
      show _ = ∑ j, (starRingEnd ℂ) (Fr (k, v))
        * (rho R z j ((chartAt ℂ (z k)).symm v) * η (z k) v)
      rw [← Finset.mul_sum, ← Finset.sum_mul, rho_sum hR hcov, one_mul]
    have hpiece : ∀ j, ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * θ j (z k) v
        = ∫ ζ in disc R (z j), dualCoeff D gl (z j) ζ
          * (rho R z j ((chartAt ℂ (z j)).symm ζ) * η (z j) ζ) := by
      intro j
      have hsupp : ∀ x', ∀ ζ ∈ disc R x',
          (chartAt ℂ x').symm ζ ∉ (chartAt ℂ (z j)).symm '' Qd R z j → θ j x' ζ = 0 := by
        intro x' ζ _ hn
        have h0 : rho R z j ((chartAt ℂ x').symm ζ) = 0 := by
          by_contra h
          obtain ⟨h1, h2⟩ := rho_supp hR h
          exact hn ⟨_, mem_closedBall_iff_norm.2 h2.le, (chartAt ℂ (z j)).left_inv h1⟩
        show rho R z j ((chartAt ℂ x').symm ζ) * η x' ζ = 0
        rw [h0, zero_mul]
      rw [pairing_eq (D := D) hR hFi (hθf j) (Qd_disc hR j) (isCompact_closedBall _ _) hsupp]
      refine integral_congr_ae ?_
      filter_upwards [hGae (z j), ae_ne_center (z j) (disc R (z j)),
        ae_restrict_mem (show MeasurableSet (disc R (z j)) from isOpen_ball.measurableSet)]
        with ζ h1 h2 h3
      have h4 : dualCoeff D gl (z j) ζ = G (z j) ζ := by
        unfold dualCoeff
        rw [hident (z j) ζ h3, mul_comm ((ζ - chartAt ℂ (z j) (z j)) ^ D (z j)), mul_assoc,
          ← zpow_add₀ (sub_ne_zero.2 h2), add_neg_cancel, zpow_zero, mul_one]
      rw [h1, h4]
    have hfinal : ⟪Fs, b⟫_ℂ = pair D R z gl η := by
      rw [hsplit]
      exact Finset.sum_congr rfl fun j _ => hpiece j
    have h0 : μ (Λ b) = 0 := by rw [← hFs, hfinal]; exact horth gl hgl_mem
    exact hμ h0
  obtain ⟨J0, hJ0⟩ := hrange
  set η' : M → ℂ → ℂ := fun x ζ => η x ζ - dbar (J0.1 x) ζ with hη'
  have hη'f : IsForm D R η' := hηf.sub (isForm_dbar hR J0.2)
  have hψ : (b - ex J0 : Lp ℂ 2 (mu R z)) =ᵐ[mu R z] Phi R z η' := by
    filter_upwards [Lp.coeFn_sub b (ex J0), hbae, (hmem J0.1 J0.2).coeFn_toLp] with q h1 h2 h3
    have h3' : (ex J0 : Fin n × ℂ → ℂ) q = Phi R z (fun x ζ => dbar (J0.1 x) ζ) q := h3
    rw [h1, Pi.sub_apply, h2, h3']
    unfold Phi
    by_cases hq : q.2 ∈ Qd R z q.1
    · rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
    · rw [indicator_of_not_mem hq, indicator_of_not_mem hq, indicator_of_not_mem hq, sub_zero]
  obtain ⟨J1, hJ1, hJ1e⟩ := hsolve η' hη'f (b - ex J0) hψ fun m => by
    have h1 := congrFun hJ0 m
    rw [LinearMap.comp_apply, hΛ, hΛ] at h1
    rw [inner_sub_right, h1, sub_self]
  refine ⟨fun x ζ => J1 x ζ + J0.1 x ζ, secs.add_mem hJ1 J0.2, fun x ζ hζ => ?_⟩
  have h1 := diffAt_of_disc isOpen_ball (hJ1.1 x) hζ
  have h2 := diffAt_of_disc isOpen_ball (J0.2.1 x) hζ
  have e : dbar (fun v => J1 x v + J0.1 x v) ζ = dbar (J1 x) ζ + dbar (J0.1 x) ζ := by
    unfold dbar
    rw [fderiv_add h1 h2]
    simp only [ContinuousLinearMap.add_apply]
    ring
  rw [e, hJ1e x ζ hζ]
  simp only [hη']
  ring

end ImplicitAtlas.Full.DM.Impl.Universality.VectorH1
