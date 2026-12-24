import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-! Pardon, arXiv:1309.2370, Appendix B.4 (with Remark C.4.2 and B.1.6): the first order product
rule for weak derivatives, `∂_v (a f) = a ∂_v f + f ∂_v a`, for `a` smooth on the open set. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory
open scoped ENNReal

/-- A locally integrable function times a continuous compactly supported function inside `U` is
integrable on `U`. -/
private theorem integrableOn_mul_compact {U : Set PlaneCoord} {h w : PlaneCoord → ℝ}
    (hh : LocallyIntegrableOn h U volume) (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) : IntegrableOn (fun x => h x * w x) U volume := by
  have hK : IntegrableOn h (tsupport w) volume := hh.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => h x * w x) (tsupport w) volume :=
    hK.mul_continuousOn hw.continuousOn hc
  have hsupp : Function.support (fun x => h x * w x) ⊆ tsupport w := fun x hx =>
    subset_tsupport w (right_ne_zero_of_mul hx)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp h2).integrableOn

/-- Multiplication by a function continuous on an open set preserves local integrability. -/
private theorem locallyIntegrableOn_continuousOn_mul {U : Set PlaneCoord} (hU : IsOpen U)
    {a f : PlaneCoord → ℝ} (ha : ContinuousOn a U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => a x * f x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (hf.integrableOn_compact_subset hK hKc).continuousOn_mul (ha.mono hK) hKc

/-- The distributional product rule with a smooth scalar multiplier. -/
theorem weakMultiplier : ∀ U : Set PlaneCoord, IsOpen U → ∀ v : PlaneCoord,
    ∀ a f g : PlaneCoord → ℝ,
    (∀ r : ℕ, ContDiffOn ℝ r a U) → chartWeakDeriv U v f g →
    chartWeakDeriv U v (fun x => a x * f x)
      (fun x => a x * g x + f x * (fderiv ℝ a x) v) := by
  intro U hU v a f g ha ⟨hf, hg, hid⟩
  have hac : ContinuousOn a U := (ha 0).continuousOn
  have h2 : ContDiffOn ℝ (2 : ℕ) a U := ha 2
  have hda : ContinuousOn (fun x => (fderiv ℝ a x) v) U :=
    (h2.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have haf := locallyIntegrableOn_continuousOn_mul hU hac hf
  have hag := locallyIntegrableOn_continuousOn_mul hU hac hg
  have hfa : LocallyIntegrableOn (fun x => f x * (fderiv ℝ a x) v) U volume := by
    have h := locallyIntegrableOn_continuousOn_mul hU hda hf
    have e : (fun x => f x * (fderiv ℝ a x) v) = fun x => (fderiv ℝ a x) v * f x :=
      funext fun x => mul_comm _ _
    rw [e]
    exact h
  refine ⟨haf, hag.add hfa, fun φ ⟨hφ, hφc, hφs⟩ => ?_⟩
  have hψ : IsChartTestFunction U (fun x => a x * φ x) := by
    refine ⟨fun m => ?_, hφc.mul_left, (tsupport_mul_subset_right).trans hφs⟩
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact ((ha m).contDiffAt (hU.mem_nhds hx)).mul (hφ m).contDiffAt
    · have h0 : φ =ᶠ[nhds x] 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h => hx (hφs h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  have hφ1 : ContDiff ℝ (1 : ℕ) φ := hφ 1
  have hφcont : Continuous φ := hφ1.continuous
  have hdφ : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφc : HasCompactSupport (fun x => (fderiv ℝ φ x) v) := hφc.fderiv_apply ℝ v
  have hdφs : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ U := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hφs
    by_contra h
    apply hx
    have h0 : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp h
    show (fderiv ℝ φ x) v = 0
    rw [h0.fderiv_eq, fderiv_const_apply]
    rfl
  have I1 : IntegrableOn (fun x => (a x * f x) * (fderiv ℝ φ x) v) U volume :=
    integrableOn_mul_compact haf hdφ hdφc hdφs
  have I2 : IntegrableOn (fun x => (f x * (fderiv ℝ a x) v) * φ x) U volume :=
    integrableOn_mul_compact hfa hφcont hφc hφs
  have I3 : IntegrableOn (fun x => (a x * g x) * φ x) U volume :=
    integrableOn_mul_compact hag hφcont hφc hφs
  have key := hid _ hψ
  have eL : ∫ x in U, f x * (fderiv ℝ (fun y => a y * φ y) x) v =
      (∫ x in U, (a x * f x) * (fderiv ℝ φ x) v) +
        ∫ x in U, (f x * (fderiv ℝ a x) v) * φ x := by
    rw [← integral_add I1 I2]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have h1 : DifferentiableAt ℝ a x :=
      (h2.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have h3 : DifferentiableAt ℝ φ x := hφ1.differentiable (by norm_num) x
    have hm : fderiv ℝ (fun y => a y * φ y) x = a x • fderiv ℝ φ x + φ x • fderiv ℝ a x :=
      fderiv_mul h1 h3
    simp only [hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have eR : ∫ x in U, g x * (a x * φ x) = ∫ x in U, (a x * g x) * φ x :=
    setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  have eG : ∫ x in U, (a x * g x + f x * (fderiv ℝ a x) v) * φ x =
      (∫ x in U, (a x * g x) * φ x) + ∫ x in U, (f x * (fderiv ℝ a x) v) * φ x := by
    rw [← integral_add I3 I2]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  rw [eL, eR] at key
  rw [eG]
  linarith

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
