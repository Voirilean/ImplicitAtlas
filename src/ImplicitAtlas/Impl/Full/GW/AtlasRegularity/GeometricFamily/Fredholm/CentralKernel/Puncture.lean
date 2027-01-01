/- DRAFT, not yet type-checked. Regularity of a kernel field at a nodal preimage. -/
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Lift

noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `u` is smooth across the puncture, `w` only continuous with the neck decay. -/
theorem smooth_puncture {U : Set E} (hU : IsOpen U)
    {J : E → E →L[ℝ] E} (hJ : ContDiffOn ℝ ∞ J U) (h2 : ∀ u ∈ U, ∀ y, J u (J u y) = -y)
    {u w : ℂ → E} (hu : ContDiffOn ℝ ∞ u (ball 0 1)) (hm : MapsTo u (ball 0 1) U)
    (hwc : ContinuousOn w (ball 0 1)) (hw : ContDiffOn ℝ ∞ w (ball 0 1 \ {0}))
    (eu : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    (ew : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ w z Complex.I =
      J (u z) (fderiv ℝ w z 1) + fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1))
    {C β : ℝ} (hβ : 0 < β)
    (hb : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ w z‖ ≤ C * ‖z‖ ^ (β - 1)) :
    ContDiffAt ℝ ∞ w 0 := by
  let m : ℂ → ℂ := fun ζ => (1 / 2 : ℝ) • ζ
  have cm : ContDiff ℝ ∞ m := contDiff_id.const_smul _
  have hnm : ∀ ζ, ‖m ζ‖ = ‖ζ‖ / 2 := by
    intro ζ
    simp only [m, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hmm : MapsTo m (ball 0 1) (ball 0 1) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [hnm]; linarith [norm_nonneg ζ]
  have hmp : MapsTo m (ball 0 1 \ {0}) (ball 0 1 \ {0}) := by
    intro ζ hζ
    refine ⟨hmm hζ.1, ?_⟩
    simpa [m] using hζ.2
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖fderiv ℝ u z‖ ≤ M := by
    refine (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn ?_
    exact (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono
      (closedBall_subset_ball (by norm_num))
  let v : ℂ → ℂ × E × E := fun ζ => (m ζ, u (m ζ), w (m ζ))
  have hd : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, HasFDerivAt v
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).prod
        (((fderiv ℝ u (m ζ)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)).prod
          ((fderiv ℝ w (m ζ)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)))) ζ := by
    intro ζ hζ
    have hm' : HasFDerivAt m ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ :=
      (hasFDerivAt_id ζ).const_smul _
    have du : DifferentiableAt ℝ u (m ζ) :=
      (hu.contDiffAt (isOpen_ball.mem_nhds (hmp hζ).1)).differentiableAt (by simp)
    have dw : DifferentiableAt ℝ w (m ζ) :=
      (hw.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (hmp hζ))).differentiableAt (by simp)
    exact hm'.prod ((du.hasFDerivAt.comp ζ hm').prod (dw.hasFDerivAt.comp ζ hm'))
  have hF : ContDiffOn ℝ ∞ (fun _ : ℂ × E => (0 : E)) (univ ×ˢ U) := contDiffOn_const
  have hh : ContDiffOn ℝ ∞ (fun _ : ℂ × E × E => (0 : E)) (univ ×ˢ (U ×ˢ univ)) :=
    contDiffOn_const
  have hvc : ContinuousOn v (ball 0 1) :=
    cm.continuous.continuousOn.prod
      ((hu.continuousOn.comp cm.continuous.continuousOn hmm).prod
        (hwc.comp cm.continuous.continuousOn hmm))
  have hvs : ContDiffOn ℝ ∞ v (ball 0 1 \ {0}) :=
    cm.contDiffOn.prod (((hu.mono diff_subset).comp cm.contDiffOn hmp).prod
      (hw.comp cm.contDiffOn hmp))
  have heq : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ v ζ Complex.I =
      liftJ J (fun _ => 0) (fun _ => 0) (v ζ) (fderiv ℝ v ζ 1) := by
    intro ζ hζ
    rw [(hd ζ hζ).fderiv]
    have e1 : ((1 / 2 : ℝ) • (1 : ℂ)).re = 1 / 2 := by simp
    have e2 : ((1 / 2 : ℝ) • (1 : ℂ)).im = 0 := by simp
    simp only [liftJ_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_id',
      id_eq, v]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [mul_comm]
    · simp only [map_smul, map_zero, neg_zero, smul_zero, add_zero]
      rw [eu _ (hmp hζ).1]
    · simp only [map_smul, map_zero, neg_zero, smul_zero, add_zero]
      rw [ew _ (hmp hζ), smul_add]
  let β' := min β 1
  have hβ' : 0 < β' := lt_min hβ one_pos
  have hbound : ∃ C' β'' : ℝ, 0 < β'' ∧ ∀ ζ ∈ ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ v ζ‖ ≤ C' * ‖ζ‖ ^ (β'' - 1) := by
    refine ⟨(1 + max M 0 + max C 0) * (1 / 2) ^ (β' - 1), β', hβ', fun ζ hζ => ?_⟩
    have hz0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ.2
    have hz1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
    have hx0 : 0 < ‖m ζ‖ := by rw [hnm]; positivity
    have hx1 : ‖m ζ‖ ≤ 1 := by rw [hnm]; linarith
    set P := ‖m ζ‖ ^ (β' - 1) with hP
    have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1
      (by have := min_le_right β 1; simp only [β']; linarith)
    have hPβ : ‖m ζ‖ ^ (β - 1) ≤ P := Real.rpow_le_rpow_of_exponent_ge hx0 hx1
      (by have := min_le_left β 1; simp only [β']; linarith)
    have hsplit : P = (1 / 2 : ℝ) ^ (β' - 1) * ‖ζ‖ ^ (β' - 1) := by
      rw [hP, hnm, show ‖ζ‖ / 2 = (1 / 2) * ‖ζ‖ by ring,
        Real.mul_rpow (by norm_num) hz0.le]
    have hu' : ‖fderiv ℝ u (m ζ)‖ ≤ max M 0 := (hM _ (by
      rw [mem_closedBall_zero_iff, hnm]; linarith)).trans (le_max_left _ _)
    have hw' : ‖fderiv ℝ w (m ζ)‖ ≤ max C 0 * P :=
      (hb _ (hmp hζ)).trans (mul_le_mul (le_max_left _ _) hPβ
        (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
    have hR : (1 + max M 0 + max C 0) * (1 / 2) ^ (β' - 1) * ‖ζ‖ ^ (β' - 1) =
        (1 + max M 0 + max C 0) * P := by rw [hsplit]; ring
    rw [hR, (hd ζ hζ).fderiv]
    have hM0 : (0 : ℝ) ≤ max M 0 := le_max_right _ _
    have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have hy : ‖(1 / 2 : ℝ) • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_nonneg y]
    have hK : ∀ t : ℝ, t ≤ (1 + max M 0 + max C 0) * P →
        t * ‖y‖ ≤ (1 + max M 0 + max C 0) * P * ‖y‖ :=
      fun t ht => mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_id', id_eq,
      Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · refine hy.trans ?_
      have hpos : (1 : ℝ) ≤ (1 + max M 0 + max C 0) * P := by
        nlinarith [mul_nonneg hM0 (zero_le_one.trans hP1), mul_nonneg hC0 (zero_le_one.trans hP1)]
      simpa using hK 1 hpos
    · refine ((fderiv ℝ u (m ζ)).le_opNorm _).trans
        ((mul_le_mul hu' hy (norm_nonneg _) hM0).trans (hK _ ?_))
      nlinarith [mul_le_mul_of_nonneg_left hP1 hM0, mul_nonneg hC0 (zero_le_one.trans hP1)]
    · refine ((fderiv ℝ w (m ζ)).le_opNorm _).trans
        ((mul_le_mul hw' hy (norm_nonneg _) (by positivity)).trans (hK _ ?_))
      nlinarith [mul_nonneg hM0 (zero_le_one.trans hP1)]
  obtain ⟨r, hr, hC1⟩ := ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic.proved
    (ℂ × E × E) (liftJ J (fun _ => 0) (fun _ => 0)) (univ ×ˢ (U ×ˢ univ))
    (isOpen_univ.prod (hU.prod isOpen_univ)) (liftJ_contDiffOn hU hJ hF hh)
    (fun x hx y => liftJ_sq hU hJ h2 _ _ x hx.2.1 y) v hvc
    (fun ζ hζ => ⟨mem_univ _, hm (hmm hζ), mem_univ _⟩) hvs heq hbound
  let Ω := ball (0 : ℂ) (min r 1)
  have hΩr : Ω ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hΩ1 : Ω ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have h0Ω : (0 : ℂ) ∈ Ω := mem_ball_self (lt_min hr one_pos)
  have hu1 : ContDiffOn ℝ 1 (fun ζ => u (m ζ)) Ω := ((hC1.mono hΩr).snd.fst)
  have hw1 : ContDiffOn ℝ 1 (fun ζ => w (m ζ)) Ω := ((hC1.mono hΩr).snd.snd)
  have huA : ∀ ζ ∈ Ω, HasFDerivAt (fun ζ => u (m ζ))
      ((fderiv ℝ u (m ζ)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) ζ := by
    intro ζ hζ
    have hm' : HasFDerivAt m ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ :=
      (hasFDerivAt_id ζ).const_smul _
    exact ((hu.contDiffAt (isOpen_ball.mem_nhds (hmm (hΩ1 hζ)))).differentiableAt
      (by simp)).hasFDerivAt.comp ζ hm'
  have eu' : ∀ ζ ∈ Ω, fderiv ℝ (fun ζ => u (m ζ)) ζ Complex.I =
      J (u (m ζ)) (fderiv ℝ (fun ζ => u (m ζ)) ζ 1) + 0 := by
    intro ζ hζ
    rw [(huA ζ hζ).fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, add_zero]
    rw [eu _ (hmm (hΩ1 hζ))]
  have ew' : ∀ ζ ∈ Ω, fderiv ℝ (fun ζ => w (m ζ)) ζ Complex.I =
      J (u (m ζ)) (fderiv ℝ (fun ζ => w (m ζ)) ζ 1) +
        fderiv ℝ J (u (m ζ)) (w (m ζ)) (fderiv ℝ (fun ζ => u (m ζ)) ζ 1) + 0 := by
    have cw := hw1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have cu := hu1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hmU : MapsTo (fun ζ => u (m ζ)) Ω U := fun ζ hζ => hm (hmm (hΩ1 hζ))
    have cJ : ContinuousOn (fun ζ => J (u (m ζ))) Ω :=
      hJ.continuousOn.comp hu1.continuousOn hmU
    have cDJ : ContinuousOn (fun ζ => fderiv ℝ J (u (m ζ))) Ω :=
      (hJ.continuousOn_fderiv_of_isOpen hU (by simp)).comp hu1.continuousOn hmU
    have key : EqOn (fun ζ => fderiv ℝ (fun ζ => w (m ζ)) ζ Complex.I)
        (fun ζ => J (u (m ζ)) (fderiv ℝ (fun ζ => w (m ζ)) ζ 1) +
          fderiv ℝ J (u (m ζ)) (w (m ζ)) (fderiv ℝ (fun ζ => u (m ζ)) ζ 1) + 0) (Ω \ {0}) := by
      intro ζ hζ
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 \ {0} := ⟨hΩ1 hζ.1, hζ.2⟩
      have h1 := (hd ζ hζ1).snd.snd.fderiv
      have h2' := (huA ζ hζ.1).fderiv
      simp only [v] at h1
      simp only [h1, h2', ContinuousLinearMap.coe_comp', Function.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, add_zero]
      rw [ew _ (hmp hζ1), smul_add]
    refine key.of_subset_closure (cw.clm_apply continuousOn_const)
      (((cJ.clm_apply (cw.clm_apply continuousOn_const)).add
        ((cDJ.clm_apply hw1.continuousOn).clm_apply (cu.clm_apply continuousOn_const))).add
        continuousOn_const) diff_subset ?_
    rw [diff_eq]
    exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball
  have hat := (smooth_pair isOpen_ball hU hJ h2
    (F := fun _ => 0) (h := fun _ => 0) contDiffOn_const contDiffOn_const hu1 hw1
    (fun ζ hζ => hm (hmm (hΩ1 hζ))) eu' ew' h0Ω).2
  let n : ℂ → ℂ := fun z => (2 : ℝ) • z
  have cn : ContDiff ℝ ∞ n := contDiff_id.const_smul _
  have hmn : ∀ z, m (n z) = z := by
    intro z; simp [m, n, smul_smul]
  have hn0 : n 0 = 0 := by simp [n]
  have hat' : ContDiffAt ℝ ∞ (fun ζ => w (m ζ)) (n 0) := by rwa [hn0]
  exact (hat'.comp 0 cn.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => by simp [Function.comp, hmn])

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
