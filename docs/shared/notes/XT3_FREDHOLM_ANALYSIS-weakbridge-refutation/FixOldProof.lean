import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.FixCheck

/-! The old continuity proof against the repaired definition. This file is expected to FAIL. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : FloerCylinderInput}
  {D : CylindricalEllipticData ι}

/-- The old continuity proof, verbatim except for the test section. -/
theorem lift_continuousAt_underFix (dict : FloerEL04Dictionary X D) (C : FloerConnectionData X)
    (hC : ∀ a, FloerLocalCoefficientsFix C (D.puncturedTarget a) (dict.lift a) (dict.liftDeriv a)
      (dict.srcFrame a) (dict.tgtFrame a) (D.op a)) [Nontrivial X.target.E]
    (a : D.A) (z : PlaneCoord) (hz : z ∈ D.puncturedTarget a) :
    ContinuousAt (dict.lift a) z := by
  haveI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  obtain ⟨e0, he0⟩ := exists_ne (0 : X.target.E)
  obtain ⟨V, f, ⟨hVo, hzV, hf, hbr⟩, hVU, -⟩ := dict.smooth_lift a z hz
  obtain ⟨x0, hx0⟩ : ∃ x0 : X.target.M, x0 = X.liftMap (dict.lift a z) := ⟨_, rfl⟩
  have hper : ∀ b ∈ V, X.liftMap (dict.lift a b) = X.liftMap (f b) := by
    intro b hb
    obtain ⟨m, hm⟩ := hbr b hb
    rw [hm, liftMap_zsmul']
  have hfz : X.liftMap (f z) = x0 := by rw [hx0, hper z hzV]
  have hsrc : X.liftMap ⁻¹' (extChartAt X.target.I x0).source ∈ 𝓝 (dict.lift a z) := by
    refine continuous_liftMap'.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x0).mem_nhds ?_)
    rw [← hx0]
    exact mem_extChartAt_source x0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hsrc
  have hcl : closure (Metric.ball (dict.lift a z) (r / 2)) ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I x0).source := by
    refine Metric.closure_ball_subset_closedBall.trans (Set.Subset.trans ?_ hball)
    exact Metric.closedBall_subset_ball (by linarith)
  let P : FloerPatch X :=
    { base := x0
      dim := Module.finrank ℝ X.target.E
      frame := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
      region := Metric.ball (dict.lift a z) (r / 2)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall (dict.lift a z) (r / 2)).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
      inPatch := fun y hy => hcl hy }
  have hP : dict.lift a z ∈ P.region := Metric.mem_ball_self (by linarith)
  let L : ℝ → ((ℝ × ℝ) →L[ℝ] X.target.E) := fun α =>
    α • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0
  let test : ℝ → PlaneCoord → ι → ℝ := fun α b =>
    (dict.srcFrame a b).symm (X.fromCoords x0 (P.uCoord (dict.lift a b))
      (0 + L α (floerTS (dict.liftDeriv a z (b - z)))))
  obtain ⟨w, hw'⟩ : ∃ w, w = floerTS (dict.liftDeriv a z (planeDir 0)) := ⟨_, rfl⟩
  have key : ∀ α : ℝ, X.toCoords x0 (X.liftMap (dict.lift a z))
      (dict.tgtFrame a z ((D.op a).applySmooth (test α) z)) =
      floerPrincipalValue C .trajectory x0 (floerTS (dict.lift a z)) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L α) w := by
    intro α
    rw [hw']
    exact hC a z hz P hP 0 (L α)
  have htz : ∀ α, test α z = 0 := by
    intro α
    show (dict.srcFrame a z).symm (X.fromCoords x0 (P.uCoord (dict.lift a z))
      (0 + L α (floerTS (dict.liftDeriv a z (z - z))))) = 0
    have h00 : floerTS 0 = 0 := rfl
    simp only [sub_self, map_zero, add_zero, h00]
  have hy' : X.localMap x0 (floerTS (dict.lift a z)) ∈ (X.localChart x0).target := by
    show (extChartAt X.target.I x0) (X.liftMap (dict.lift a z)) ∈
      (extChartAt X.target.I x0).target
    refine (extChartAt X.target.I x0).map_source ?_
    rw [← hx0]
    exact mem_extChartAt_source x0
  obtain ⟨J, hJdef⟩ : ∃ J, J = X.complexAt (floerTS (dict.lift a z)).2 x0
      (X.localMap x0 (floerTS (dict.lift a z))) := ⟨_, rfl⟩
  have hJ : ∀ v, J (J v) = -v := by
    intro v
    rw [hJdef]
    exact complexAt_complexAt _ _ hy' v
  have hval : ∀ α : ℝ, floerPrincipalValue C .trajectory x0 (floerTS (dict.lift a z)) 0
      (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L α) w =
      (α / 2) • (w.1 • e0 + w.2 • J e0) := by
    intro α
    have ht : floerPrincipalTensor C .trajectory x0 (floerTS (dict.lift a z))
        (X.localMap x0 (floerTS (dict.lift a z))) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L α) = L α := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [floerPrincipalTensor]
    show cylinderProject (X.complexAt (floerTS (dict.lift a z)).2 x0
        (X.localMap x0 (floerTS (dict.lift a z))))
      (floerPrincipalTensor C .trajectory x0 (floerTS (dict.lift a z))
        (X.localMap x0 (floerTS (dict.lift a z))) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L α)) w = _
    rw [ht, ← hJdef]
    simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply]
    have e1 : L α w = α • (w.1 • e0) := rfl
    have e2 : L α (cylinderRotation w) = α • (w.2 • e0) := rfl
    rw [e1, e2, map_smul, map_smul]
    module
  have hw : w ≠ 0 := by
    intro h
    have h0 : dict.liftDeriv a z (planeDir 0) = 0 := by
      rw [hw'] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      ext i
      fin_cases i
      · simpa [floerTS] using h1
      · simpa [floerTS] using h2
    have hp : (planeDir 0 : PlaneCoord) = 0 := (dict.lift_diffeo a z hz).1 (by rw [h0, map_zero])
    have := congrArg (fun y : PlaneCoord => y 0) hp
    simp [planeDir] at this
  have hne : w.1 • e0 + w.2 • J e0 ≠ 0 := by
    intro h
    have hJe : w.1 • J e0 - w.2 • e0 = 0 := by
      have := congrArg J h
      rw [map_add, map_smul, map_smul, hJ, map_zero, smul_neg, ← sub_eq_add_neg] at this
      exact this
    have hsq : (w.1 * w.1 + w.2 * w.2) • e0 = 0 := by
      have h3 : w.1 • (w.1 • e0 + w.2 • J e0) - w.2 • (w.1 • J e0 - w.2 • e0) = 0 := by
        rw [h, hJe, smul_zero, smul_zero, sub_zero]
      rw [← h3]
      module
    rcases smul_eq_zero.1 hsq with h4 | h4
    · have ha : w.1 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
      have hb : w.2 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
      exact hw (Prod.ext ha hb)
    · exact he0 h4
  have hdiff : ∃ α : ℝ, α ≠ 0 ∧ DifferentiableAt ℝ (test α) z := by
    by_contra hcon
    push_neg at hcon
    have hf1 : fderiv ℝ (test 1) z = 0 := fderiv_zero_of_not_differentiableAt (hcon 1 one_ne_zero)
    have hf2 : fderiv ℝ (test 2) z = 0 := fderiv_zero_of_not_differentiableAt (hcon 2 two_ne_zero)
    have happ : (D.op a).applySmooth (test 1) z = (D.op a).applySmooth (test 2) z := by
      unfold ChartFirstOrder.applySmooth
      rw [htz, htz, hf1, hf2]
    have h12 : floerPrincipalValue C .trajectory x0 (floerTS (dict.lift a z)) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L 1) w =
        floerPrincipalValue C .trajectory x0 (floerTS (dict.lift a z)) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L 2) w := by
      rw [← key 1, ← key 2, happ]
    rw [hval, hval] at h12
    have := smul_left_injective ℝ hne h12
    norm_num at this
  obtain ⟨α, hα, hd⟩ := hdiff
  have hcont : ContinuousAt (test α) z := hd.continuousAt
  have hS : {y | y ∈ D.puncturedTarget a ∧ X.liftMap (dict.lift a y) ∈
      (extChartAt X.target.I x0).source} ∈ 𝓝 z := by
    have hfc : ContinuousAt (fun b => X.liftMap (f b)) z :=
      continuous_liftMap'.continuousAt.comp (hf.continuousOn.continuousAt (hVo.mem_nhds hzV))
    have h1 : ∀ᶠ b in 𝓝 z, X.liftMap (f b) ∈ (extChartAt X.target.I x0).source := by
      refine hfc.preimage_mem_nhds ((isOpen_extChartAt_source x0).mem_nhds ?_)
      rw [hfz]
      exact mem_extChartAt_source x0
    filter_upwards [h1, hVo.mem_nhds hzV] with b hb hbV
    exact ⟨hVU hbV, by rwa [hper b hbV]⟩
  have hframe : ∀ v : ι → ℝ, ContinuousAt (fun b => X.toCoords x0 (X.liftMap (dict.lift a b))
      (dict.srcFrame a b v)) z := by
    intro v
    have h := (dict.smooth_srcFrame a P v).continuousOn.continuousAt hS
    have h' := (P.frame.symm.continuous.continuousAt).comp h
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h'
    exact h'
  have hg : ContinuousAt (fun b => ∑ i, test α b i •
      X.toCoords x0 (X.liftMap (dict.lift a b)) (dict.srcFrame a b (Pi.single i 1))) z := by
    refine tendsto_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).continuousAt.comp hcont).smul (hframe (Pi.single i 1))
  have heq : (fun b => ∑ i, test α b i •
      X.toCoords x0 (X.liftMap (dict.lift a b)) (dict.srcFrame a b (Pi.single i 1)))
      =ᶠ[𝓝 z] fun b => α • (((dict.lift a b) 0 - (dict.lift a z) 0) • e0) := by
    filter_upwards [hS] with b hb
    have hsum : (∑ i, test α b i • X.toCoords x0 (X.liftMap (dict.lift a b))
        (dict.srcFrame a b (Pi.single i 1))) =
        X.toCoords x0 (X.liftMap (dict.lift a b)) (dict.srcFrame a b (test α b)) := by
      have hx : test α b = ∑ i, test α b i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        conv_lhs => rw [← Finset.univ_sum_single (test α b)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]
    rw [hsum]
    show X.toCoords x0 (X.liftMap (dict.lift a b)) (dict.srcFrame a b
      ((dict.srcFrame a b).symm (X.fromCoords x0 (P.uCoord (dict.lift a b))
        (0 + L α (floerTS (dict.liftDeriv a z (b - z))))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, zero_add]
    have huc : P.uCoord (dict.lift a b) = X.localChart x0 (X.liftMap (dict.lift a b)) := rfl
    have hsymm : (X.localChart x0).symm (P.uCoord (dict.lift a b)) =
        X.liftMap (dict.lift a b) := by
      rw [huc]
      exact (X.localChart x0).left_inv hb.2
    have htg : P.uCoord (dict.lift a b) ∈ (X.localChart x0).target := by
      rw [huc]
      exact (X.localChart x0).map_source hb.2
    have h := toCoords_fromCoords X x0 htg
      (L α (floerTS (dict.lift a b) - floerTS (dict.lift a z)))
    rw [hsymm] at h
    exact h
  have htime : ContinuousAt (fun b => (dict.lift a b) 0) z := by
    have h1 : ContinuousAt (fun b => α • (((dict.lift a b) 0 - (dict.lift a z) 0) • e0)) z :=
      hg.congr heq
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector'' ℝ e0
    have h2 := φ.continuous.continuousAt.comp h1
    have hn : α * ‖e0‖ ≠ 0 := mul_ne_zero hα (norm_ne_zero_iff.2 he0)
    have h3 : (fun b => (dict.lift a b) 0) = fun b =>
        (φ (α • (((dict.lift a b) 0 - (dict.lift a z) 0) • e0))) / (α * ‖e0‖)
          + (dict.lift a z) 0 := by
      funext b
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [show α * (((dict.lift a b) 0 - (dict.lift a z) 0) * ‖e0‖) =
        ((dict.lift a b) 0 - (dict.lift a z) 0) * (α * ‖e0‖) by ring,
        mul_div_cancel_right₀ _ hn, sub_add_cancel]
    rw [h3]
    exact (h2.div_const _).add continuousAt_const
  have haxis : ContinuousAt (fun b => (dict.lift a b) 1) z := by
    have h1 : ContinuousAt (fun b => (f b) 1) z :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.comp
        (hf.continuousOn.continuousAt (hVo.mem_nhds hzV))
    refine h1.congr ?_
    filter_upwards [hVo.mem_nhds hzV] with b hb
    obtain ⟨m, hm⟩ := hbr b hb
    rw [hm]
    simp [planeDir, EuclideanSpace.single_apply]
  have hvec : dict.lift a = fun b =>
      (dict.lift a b) 0 • planeDir 0 + (dict.lift a b) 1 • planeDir 1 := by
    funext b
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  rw [hvec]
  exact (htime.smul continuousAt_const).add (haxis.smul continuousAt_const)


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end
