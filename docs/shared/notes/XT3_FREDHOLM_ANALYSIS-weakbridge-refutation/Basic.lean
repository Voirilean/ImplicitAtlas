import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.FloerDictionaryRegression
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
Obstruction evidence for card `XT3_FREDHOLM_ANALYSIS` (checked only, not submitted).
`FloerEL04Dictionary.MatchesDerivative` differentiates test sections built from the
single-valued representative `lift`, so it forces `lift` to be continuous on the punctured
targets.  With `collar_lift` this is again contradictory, hence `FloerDerivativeWeakBridge`
is vacuous on every input whose target has positive dimension.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : FloerCylinderInput}
  {D : CylindricalEllipticData ι}

theorem liftMap_zsmul' (y : PlaneCoord) (m : ℤ) :
    X.liftMap (y + (m : ℝ) • planeDir 0) = X.liftMap y := by
  have h : Function.Periodic X.liftMap (planeDir 0) := fun y => liftMap_add_period X y
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact h.zsmul m y

theorem continuous_liftMap' : Continuous X.liftMap := by
  have c0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have e : X.liftMap = fun y : PlaneCoord => X.map.u ((y 0 : FloerTime), y 1) := by
    funext y
    rfl
  rw [e]
  exact X.map.u.continuous.comp ((continuous_quot_mk.comp c0).prod_mk c1)

theorem complexAt_complexAt (s : ℝ) (a : X.target.M) {y : X.target.E}
    (hy : y ∈ (X.localChart a).target) (w : X.target.E) :
    X.complexAt s a y (X.complexAt s a y w) = -w := by
  have hx := mem_chart_source X a hy
  have hyx : X.localChart a ((X.localChart a).symm y) = y := (X.localChart a).right_inv hy
  have h1 : ∀ u, X.fromCoords a y (X.toCoords a ((X.localChart a).symm y) u) = u := by
    intro u
    have h := fromCoords_toCoords X a hx u
    rw [hyx] at h
    exact h
  have h2 : ∀ v, X.toCoords a ((X.localChart a).symm y) (X.fromCoords a y v) = v :=
    toCoords_fromCoords X a hy
  show X.toCoords a ((X.localChart a).symm y) (((X.path.J s).endo ((X.localChart a).symm y))
      (X.fromCoords a y (X.toCoords a ((X.localChart a).symm y)
        (((X.path.J s).endo ((X.localChart a).symm y)) (X.fromCoords a y w))))) = -w
  rw [h1, (X.path.J s).sq, map_neg, h2]

/-- `MatchesDerivative` forces every punctured lift to be continuous. -/
theorem lift_continuousAt (dict : FloerEL04Dictionary X D) (C : FloerConnectionData X)
    (hC : dict.MatchesDerivative C) [Nontrivial X.target.E]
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
      (0 + L α (floerTS (dict.lift a b) - floerTS (dict.lift a z))))
  obtain ⟨w, hw'⟩ : ∃ w, w = floerTS (dict.liftDeriv a z (planeDir 0)) := ⟨_, rfl⟩
  have key : ∀ α : ℝ, X.toCoords x0 (X.liftMap (dict.lift a z))
      (dict.tgtFrame a z ((D.op a).applySmooth (test α) z)) =
      floerPrincipalValue C .trajectory x0 (floerTS (dict.lift a z)) 0
        (fderiv ℝ (X.localMap x0) (floerTS (dict.lift a z))) (L α) w := by
    intro α
    rw [hw']
    exact hC.2.1 a z hz P hP 0 (L α)
  have htz : ∀ α, test α z = 0 := by
    intro α
    show (dict.srcFrame a z).symm (X.fromCoords x0 (P.uCoord (dict.lift a z))
      (0 + L α (floerTS (dict.lift a z) - floerTS (dict.lift a z)))) = 0
    simp only [sub_self, map_zero, add_zero]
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
        (0 + L α (floerTS (dict.lift a b) - floerTS (dict.lift a z)))))) = _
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

/-- No admissible EL04 datum carries a dictionary matching the derivative: the continuity
forced above contradicts `collar_lift` on the period-one collar. -/
theorem matches_false (dict : FloerEL04Dictionary X D) [Nontrivial X.target.E] {k : ℕ}
    {δb δm : ℝ} (hD : D.Admissible k δb δm) (C : FloerConnectionData X)
    (hC : dict.MatchesDerivative C) : False := by
  obtain ⟨w, ε, hw, hε, -, h⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  dsimp only at h
  obtain ⟨hcollar, htarget, hsmooth, -, hinj, -, -, -, -, -, -, hexc, -⟩ := h
  have hdir := dict.positive_end
  set e := D.endData (dict.endIdx true) with he
  have hreg : e.region = CylinderRegion.positive e.start := by
    unfold CylindricalEnd.region
    rw [hdir]
    rfl
  set a := e.chartIdx with ha
  let y : ℝ → PlaneCoord := fun t =>
    (e.start + w / 2) • planeDir 1 + t • planeDir 0
  have hy0 : ∀ t, y t 0 = t := by
    intro t
    simp [y, planeDir]
  have hy1 : ∀ t, y t 1 = e.start + w / 2 := by
    intro t
    simp [y, planeDir]
  have hdist : ∀ t, e.region.distance (y t) = w / 2 := by
    intro t
    rw [hreg]
    simp [CylinderRegion.distance, hy1]
  have hcol : ∀ t, y t ∈ e.collar := by
    intro t
    rw [hcollar]
    refine ⟨?_, ?_⟩ <;> rw [hdist] <;> linarith
  have hext : ∀ t, y t ∈ e.region.extCollarStrip w ε := by
    intro t
    refine ⟨?_, ?_⟩ <;> rw [hdist] <;> linarith
  have hpunct : ∀ t, e.change (y t) ∈ D.puncturedTarget a := by
    intro t
    refine ⟨htarget _ (hext t), ?_⟩
    intro hmem
    obtain ⟨e', he'⟩ := Set.mem_iUnion.1 hmem
    have hfill : (D.S.chart a).symm (e.change (y t)) ∈ e.filledDiscSurf :=
      ⟨e.change (y t), Or.inr ⟨y t, hcol t, rfl⟩, rfl⟩
    by_cases hee : e' = dict.endIdx true
    · subst hee
      obtain ⟨z, hz, hzeq⟩ := he'
      have hz' : z = e.change (y t) :=
        (D.S.chart a).symm.injOn (e.excised_sub hz) (htarget _ (hext t)) hzeq
      rw [hz'] at hz
      have := (hexc _ (hext t)).1 hz
      rw [hdist] at this
      linarith
    · have h1 : (D.S.chart a).symm (e.change (y t)) ∈ (D.endData e').filledDiscSurf := by
        obtain ⟨z, hz, hzeq⟩ := he'
        exact ⟨z, Or.inl hz, hzeq⟩
      exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm hee)) hfill h1
  have hycont : Continuous y := by
    fun_prop
  have hchange : Continuous fun t => e.change (y t) :=
    ((hsmooth 0).continuousOn).comp_continuous hycont hext
  have hg : Continuous fun t => dict.lift a (e.change (y t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (lift_continuousAt dict C hC a _ (hpunct t)).comp (f := fun t => e.change (y t))
      hchange.continuousAt
  let f : ℝ → ℝ := fun t => dict.lift a (e.change (y t)) 0 - t
  have hf : Continuous f :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hg)).sub continuous_id
  have hint : ∀ t, ∃ m : ℤ, f t = m := by
    intro t
    obtain ⟨m, hm⟩ := dict.collar_lift true (y t) (hcol t)
    refine ⟨m, ?_⟩
    change dict.lift a (e.change (y t)) 0 - t = (m : ℝ)
    change dict.lift a (e.change (y t)) = _ at hm
    rw [hm]
    have : (y t + (m : ℝ) • planeDir 0) 0 = t + m := by
      rw [PiLp.add_apply, hy0]
      simp [planeDir]
    rw [this]
    ring
  have hper : e.change (y 1) = e.change (y 0) := by
    refine (hinj _ (hext 1) _ (hext 0)).2 ⟨1, ?_⟩
    simp [y]
  have h10 : f 1 = f 0 - 1 := by
    change dict.lift a (e.change (y 1)) 0 - 1 = dict.lift a (e.change (y 0)) 0 - 0 - 1
    rw [hper]
    ring
  have hmid : f 0 - 1 / 2 ∈ Set.Icc (f 1) (f 0) := by
    rw [h10]
    constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one) hf.continuousOn hmid
  obtain ⟨m, hm⟩ := hint t
  obtain ⟨n, hn⟩ := hint 0
  rw [hm, hn] at ht
  have h2 : ((2 * m : ℤ) : ℝ) = ((2 * n - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : (2 * m : ℤ) = 2 * n - 1 := by exact_mod_cast h2
  omega

/-- Consequently the weak derivative bridge asserts nothing on inputs whose target has
positive dimension: its two hypotheses on `D` and `d` are contradictory there. -/
theorem weakBridge_vacuous (x : FloerOperatorDatum) [Nontrivial x.raw.target.E]
    (C : FloerConnectionData x.raw) (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (d : FloerEL04Dictionary x.raw D) (δb : ℝ)
    (hD : D.Admissible x.raw.k δb x.raw.δ) (hm : d.MatchesDerivative C) : False :=
  matches_false d hD C hm

/-! ### The bridge `FloerEL04Bridge` omits the carrier hypotheses -/

/-- `TgtCorr` only reads the `∂₀`-component of the form, and nothing at all off the lifted
punctured cores and strips.  It therefore holds for forms that are not anti-linear, which no
`FloerTargetModel` can represent.  So `FloerEL04Bridge` is **false** as soon as a single
dictionary with its realization and models exists on a target of positive dimension. -/
theorem bridge_false (h : FloerEL04Bridge) (x : FloerOperatorDatum)
    [Nontrivial x.raw.target.E] (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (dict : FloerEL04Dictionary x.raw D) (δb : ℝ)
    (hD : D.Admissible x.raw.k δb x.raw.δ)
    (r : CylindricalFredholmRealization D x.raw.k δb x.raw.δ)
    (Ws Wt : Type) [NormedAddCommGroup Ws] [NormedSpace ℝ Ws] [NormedAddCommGroup Wt]
    [NormedSpace ℝ Wt] (ms : FloerSourceModel x Ws) (mt : FloerTargetModel x Wt) : False := by
  letI := r.normedS
  letI := r.spaceS
  letI := r.normedT
  letI := r.spaceT
  obtain ⟨-, e, he, -⟩ := h x ι D dict δb hD r Ws Wt ms mt
  obtain ⟨v, hv⟩ := exists_ne (0 : x.raw.target.E)
  obtain ⟨w, ε, hw, -, -, hg⟩ := (hD.ends (dict.endIdx true)).collar_gluing
  dsimp only at hg
  obtain ⟨hcollar, -⟩ := hg
  have hdir := dict.positive_end
  set eP := D.endData (dict.endIdx true) with heP
  have hreg : eP.region = CylinderRegion.positive eP.start := by
    unfold CylindricalEnd.region
    rw [hdir]
    rfl
  have hdeep : ∀ a, ∀ y ∈ D.puncturedTarget a, ¬ eP.start + w < (dict.lift a y) 1 := by
    intro a y hy hlt
    have hmem : dict.lift a y ∈ eP.region.strip := by
      rw [hreg]
      show eP.start < (dict.lift a y) 1
      linarith
    obtain ⟨p, ⟨y', hy', rfl⟩, hp⟩ := dict.collar_exact a true y hy hmem
    have hct : eP.change y' ∈ (D.S.chart eP.chartIdx).target := eP.change_mem y' hy'
    have hov : y ∈ D.puncturedOverlap a eP.chartIdx := by
      refine ⟨?_, hy.2⟩
      show y ∈ ((D.S.chart a).symm.trans (D.S.chart eP.chartIdx)).source
      rw [PartialEquiv.trans_source]
      refine ⟨hy.1, ?_⟩
      show (D.S.chart a).symm y ∈ (D.S.chart eP.chartIdx).source
      rw [← hp]
      exact (D.S.chart eP.chartIdx).map_target hct
    have hch : D.S.change a eP.chartIdx y = eP.change y' := by
      show D.S.chart eP.chartIdx ((D.S.chart a).symm y) = eP.change y'
      rw [← hp]
      exact (D.S.chart eP.chartIdx).right_inv hct
    obtain ⟨m, hm⟩ := dict.lift_compat a eP.chartIdx y hov
    obtain ⟨m', hm'⟩ := dict.collar_lift true y' hy'
    change dict.lift eP.chartIdx (eP.change y') = y' + (m' : ℝ) • planeDir 0 at hm'
    rw [hch, hm'] at hm
    have h1 := congrArg (fun z : PlaneCoord => z 1) hm
    simp [planeDir] at h1
    have h2 : eP.region.distance y' < w := by
      rw [hcollar] at hy'
      exact hy'.2
    rw [hreg] at h2
    simp [CylinderRegion.distance] at h2
    linarith
  let ζ : FloerForms x.raw := fun y =>
    if eP.start + w < y 1 then
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight v else 0
  have hz0 : ∀ y, ζ y (planeDir 0) = 0 := by
    intro y
    dsimp only [ζ]
    split_ifs <;> simp [planeDir]
  have h0 : r.relT 0 0 := by
    obtain ⟨t, ht⟩ := r.isRealizationT.exists_rep 0
    have := r.isRealizationT.rel_smul 0 0 t ht
    simpa only [zero_smul] using this
  have hT : dict.TgtCorr ζ 0 := by
    refine ⟨fun a => ?_, fun b => Filter.Eventually.of_forall fun y => ?_⟩
    · refine MeasureTheory.ae_restrict_of_forall_mem
        (hD.isOpen_puncturedTarget a).measurableSet fun y hy => ?_
      have : ζ (dict.lift a y) = 0 := if_neg (hdeep a y hy)
      rw [this]
      simp
    · rw [hz0]
      simp
  have hrel := he 0 0 ζ h0 hT
  obtain ⟨-, hanti, -⟩ := mt.isRealization.rep_mem _ _ hrel
  have hopen : IsOpen {y : PlaneCoord | eP.start + w < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hne : {y : PlaneCoord | eP.start + w < y 1}.Nonempty := by
    refine ⟨(eP.start + w + 1) • planeDir 1, ?_⟩
    show eP.start + w < ((eP.start + w + 1) • planeDir 1 : PlaneCoord) 1
    simp [planeDir]
  have hex : ∃ y ∈ {y : PlaneCoord | eP.start + w < y 1}, ∀ u : PlaneCoord,
      ζ y (planeRot u) = -((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ζ y u)) := by
    by_contra hcon
    have hnull := MeasureTheory.ae_iff.1 hanti
    refine (hopen.measure_pos MeasureTheory.volume hne).ne'
      (MeasureTheory.measure_mono_null (fun y hy => ?_) hnull)
    intro hall
    exact hcon ⟨y, hy, hall⟩
  obtain ⟨y, hy, hall⟩ := hex
  have h1 := hall (planeDir 0)
  have hrot : planeRot (planeDir 0) = -planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeRot, planeDir]
  have hz1 : ζ y (planeRot (planeDir 0)) = -v := by
    rw [hrot, map_neg]
    dsimp only [ζ]
    rw [if_pos (show eP.start + w < y 1 from hy)]
    simp [planeDir]
  rw [hz0, hz1, map_zero, neg_zero, neg_eq_zero] at h1
  exact hv h1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.lift_continuousAt
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.matches_false
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.weakBridge_vacuous
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.bridge_false
