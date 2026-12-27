import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Probes
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Estimate.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof

/-!
# Local estimates

A *local estimate* for a component `f` of the source on a set `V` bounds its `W^{k,2}` norm on `V`
by the target norm of the weak image and a probe.  Interior estimates hold on balls of the chart
cores and of the end strips; the constants are removed on the ends.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (isOpen_punctured isOpen_puncturedCore order_pos sobVec_add)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (chartSobolevNorm_mono_order isChartSobolev_mono_order)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
  (chartInteriorEstimate)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

/-- A local estimate of the component `f` of the source on `V`. -/
def Loc (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (f : SrcTuple D → PlaneCoord → ι → ℝ) (V : Set PlaneCoord) : Prop :=
  ∃ q : SrcTuple D → ℝ, IsProbe D k δb δm q ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ srcSections D k δb δm, ∀ η ∈ tgtSections D k δb δm, IsWeakImage D δb δm s η →
      IsChartSobolevVec V k 2 (f s) ∧
        chartSobolevNormVec V k 2 (f s) ≤ C * (tgtNorm D k δb δm η + q s)

/-! ### Target norm -/

theorem tgtNorm_nonneg (η : TgtTuple D) : 0 ≤ tgtNorm D k δb δm η :=
  add_nonneg (punctured_nonneg _) (Finset.sum_nonneg fun _ _ => endVec_nonneg _ _ _)

theorem core_le_tgtNorm (η : TgtTuple D) (b : D.A) :
    chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (η.1 b) ≤ tgtNorm D k δb δm η := by
  have h1 : chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (η.1 b) ≤
      D.puncturedSobolevNorm (k - 1) 2 η.1 :=
    Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (η.1 a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
  have h2 : 0 ≤ ∑ e, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm η e) := Finset.sum_nonneg fun _ _ => endVec_nonneg _ _ _
  unfold tgtNorm
  linarith

theorem end_le_tgtNorm (η : TgtTuple D) (e : D.E) :
    endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) ≤
      tgtNorm D k δb δm η := by
  have h1 : endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) ≤
      ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) :=
    Finset.single_le_sum
      (f := fun e => endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e))
      (fun _ _ => endVec_nonneg _ _ _) (Finset.mem_univ e)
  have h2 := punctured_nonneg (D := D) (k := k - 1) η.1
  unfold tgtNorm
  linarith

/-! ### Restriction of the weak equation and constant functions -/

theorem weakEquation_mono (P : ChartFirstOrder ι) {U W : Set PlaneCoord} (hU : IsOpen U)
    (hWU : W ⊆ U) {u η : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η) :
    P.WeakEquation W u η := by
  refine ⟨h.1.mono_set hWU, h.2.1.mono_set hWU, fun b φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hWU⟩
  have h0 := h.2.2 b φ hφU
  unfold ChartFirstOrder.defect nodeDefectPairing at h0 ⊢
  have z : ∀ x, x ∉ W → φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have zadj : ∀ x, x ∉ W → ∀ a, P.adjointTest b φ x a = 0 := by
    intro x hx a
    rw [adjointTest_apply, z x hx, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hx' : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
    have e : (fun y => P.A y d b a * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_nmem_tsupport hy, mul_zero]
    rw [e.fderiv_eq]
    simp
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU
      (fun x hx => Finset.sum_eq_zero fun a _ => by rw [zadj x hx.2 a, mul_zero]),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hWU
      (fun x hx => by rw [z x hx.2, mul_zero])] at h0
  exact h0

theorem weakDeriv_const (V : Set PlaneCoord) (v : PlaneCoord) (hf : IsOpen V)
    (hVc : IsCompact (closure V)) : chartWeakDeriv V v (fun _ => (1 : ℝ)) (fun _ => 0) := by
  have hfin : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top⟩
  refine ⟨(locallyIntegrable_const 1).locallyIntegrableOn V,
    (locallyIntegrable_const 0).locallyIntegrableOn V, fun φ hφ => ?_⟩
  have hsub : Function.support (fun x => fderiv ℝ φ x v) ⊆ V := by
    intro x hx
    by_contra hh
    refine hx ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hh (hφ.2.2 (support_fderiv_subset ℝ h))
    simp [this]
  have hφd : Differentiable ℝ φ := (hφ.1 1).differentiable le_rfl
  have hcont : Continuous fun x => fderiv ℝ φ x v :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ φ x v := by
    refine hφ.2.1.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    refine support_fderiv_subset ℝ (f := φ) ?_
    intro h
    exact hx (by simp [h])
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : PlaneCoord => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hcont.integrable_of_hasCompactSupport hcs)
    (by simpa using (hφ.1 0).continuous.integrable_of_hasCompactSupport hφ.2.1)
    (differentiable_const 1) hφd
  simp only [one_mul, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul,
    integral_zero, neg_zero] at key
  rw [show (∫ x in V, (1 : ℝ) * fderiv ℝ φ x v) = 0 by
    simp only [one_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, key]
    by_contra h
    exact hx (hsub h)]
  simp

theorem const_sob {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V)) (k : ℕ) :
    IsChartSobolev V k 2 (fun _ => (1 : ℝ)) := by
  have hfin : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top⟩
  have hw : ∀ w : List PlaneCoord, w ≠ [] →
      chartWeakDerivWord V w (fun _ => (1 : ℝ)) (fun _ => 0) := by
    intro w
    induction w with
    | nil => exact fun h => absurd rfl h
    | cons v w ih =>
      intro _
      cases w with
      | nil =>
        exact ⟨fun _ => 1, show (fun _ => (1 : ℝ)) =ᵐ[volume.restrict V] fun _ => 1 from
          EventuallyEq.rfl, weakDeriv_const V v hV hVc⟩
      | cons v' w' =>
        refine ⟨fun _ => 0, ih (by simp), ?_⟩
        have h := weakDeriv_const V v hV hVc
        refine ⟨(locallyIntegrable_const 0).locallyIntegrableOn V,
          (locallyIntegrable_const 0).locallyIntegrableOn V, fun φ _ => by simp⟩
  refine ⟨fun ab => if ab = (0, 0) then fun _ => 1 else fun _ => 0, fun ab _ => ?_⟩
  by_cases hab : ab = (0, 0)
  · subst hab
    simp only [if_true]
    exact ⟨show (fun _ => (1 : ℝ)) =ᵐ[volume.restrict V] fun _ => 1 from EventuallyEq.rfl,
      memℒp_const 1⟩
  · simp only [if_neg hab]
    refine ⟨hw _ fun h => hab ?_, memℒp_const 0⟩
    unfold chartDirectionWord at h
    rw [List.append_eq_nil_iff, List.replicate_eq_nil_iff, List.replicate_eq_nil_iff] at h
    exact Prod.ext h.1 h.2

/-- A constant vector is in `W^{k,2}` of a bounded open set, with norm bounded by its
coordinates. -/
theorem constVec_sob {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V)) (k : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ c : ι → ℝ, IsChartSobolevVec V k 2 (fun _ => c) ∧
      chartSobolevNormVec V k 2 (fun _ => c) ≤ N * ∑ i, |c i| := by
  refine ⟨chartSobolevNorm V k 2 (fun _ => 1), ENNReal.toReal_nonneg, fun c => ?_⟩
  have h1 := const_sob hV hVc k
  have e : ∀ i, (fun _ : PlaneCoord => c i) = fun x => c i * (fun _ => (1 : ℝ)) x := fun i => by
    simp
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := h1
    rw [e i]
    exact ⟨_, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet V k 2 (c i) _ F hF⟩
  · rw [Finset.mul_sum]
    unfold chartSobolevNormVec
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    rw [e i, chartNorm_smul V hV k 2 exponentTwo (c i) _ h1, mul_comm]

/-! ### Core balls -/

theorem core_interior (hD : D.Admissible k δb δm) (b : D.A) {x : PlaneCoord} {R : ℝ}
    (hR : 0 < R) (hsub : closedBall x R ⊆ D.puncturedCore b) :
    Loc D k δb δm (fun s => s.1 b) (ball x (R / 3)) := by
  have hk : 1 ≤ k := order_pos hD
  have hUo : IsOpen (D.puncturedTarget b) := isOpen_punctured hD b
  have hCo : IsOpen (D.puncturedCore b) := isOpen_puncturedCore hD b
  have hCU : D.puncturedCore b ⊆ D.puncturedTarget b := fun y hy =>
    ⟨(D.S.relCompact_core b).2 (subset_closure hy.1), hy.2⟩
  set V := ball x (R / 3) with hVdef
  set W := ball x (2 * R / 3) with hWdef
  have hVW : IsChartRelCompact V W := by
    refine ⟨?_, ?_⟩ <;> rw [closure_ball x (by positivity : R / 3 ≠ 0)]
    · exact isCompact_closedBall _ _
    · exact closedBall_subset_ball (by linarith)
  have hWC : closedBall x (2 * R / 3) ⊆ D.puncturedCore b :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hWU : IsChartRelCompact W (D.puncturedTarget b) := by
    refine ⟨?_, ?_⟩ <;> rw [closure_ball x (by positivity : 2 * R / 3 ≠ 0)]
    · exact isCompact_closedBall _ _
    · exact hWC.trans hCU
  have hWcore : W ⊆ D.puncturedCore b := ball_subset_closedBall.trans hWC
  obtain ⟨C, hC, hest⟩ := chartInteriorEstimate (D.op b) (D.puncturedTarget b) hUo
    (core_smooth hD b) k hk V W isOpen_ball isOpen_ball hVW hWU
  set q : SrcTuple D → ℝ := fun s =>
    ∑ i, (eLpNorm (fun y => s.1 b y i) 2 (volume.restrict W)).toReal with hq
  have hprobe : IsProbe D k δb δm q := by
    refine isProbe_sum Finset.univ fun i _ => ?_
    refine isProbe_l2 (fun s y => s.1 b y i) (fun s t => rfl) hCo (by positivity)
      (by linarith : 2 * R / 3 < R) hsub ⟨1, zero_le_one, fun s hs => ?_⟩
    have h := chartSobolevNorm_mono_order hCo hk exponentTwo (hs.1.2 b i)
    exact ⟨h.1, by rw [one_mul]; exact h.2.trans (core_le_srcNorm s b i)⟩
  refine ⟨q, hprobe, C, hC.le, fun s hs η hη h => ?_⟩
  have hu : ∀ i, Memℒp (fun y => s.1 b y i) 2 (volume.restrict W) := by
    intro i
    obtain ⟨G, hG⟩ := hs.1.2 b i
    have h00 := zero_mem_multiIndices k
    have h0 : (fun y => s.1 b y i) =ᵐ[volume.restrict (D.puncturedCore b)] G (0, 0) :=
      (hG _ h00).1
    exact ((hG _ h00).2.ae_eq h0.symm).mono_measure (Measure.restrict_mono hWcore le_rfl)
  have hu0 : IsChartSobolevVec W 0 2 (s.1 b) := fun i => (norm_zero_eq isOpen_ball (hu i)).1
  have hn0 : chartSobolevNormVec W 0 2 (s.1 b) = q s :=
    Finset.sum_congr rfl fun i _ => (norm_zero_eq isOpen_ball (hu i)).2
  have hη1 := hη.1.2 b
  have hηW := isChartSobolevVec_restrict _ W isOpen_ball hWcore (k - 1) 2 hη1
  have hηn := (chartSobolevNormVec_restrict _ W isOpen_ball hWcore (k - 1) 2 hη1).trans
    (core_le_tgtNorm (δb := δb) (δm := δm) (k := k) η b)
  have hwe := weakEquation_mono (D.op b) hUo (hWcore.trans hCU) (h.1 b)
  obtain ⟨h1, h2⟩ := hest (s.1 b) (η.1 b) hwe hu0 hηW
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rw [hn0]
  linarith

/-! ### Balls of the end strips -/

/-- The weight as a smooth function. -/
theorem contDiff_weight (e : D.E) (c : ℝ) :
    ContDiff ℝ ∞ fun y => Real.exp (c * (D.endData e).region.distance y) := by
  have h : (fun y => Real.exp (c * (D.endData e).region.distance y)) = fun y =>
      Real.exp (c * (sg (D.endData e).direction * (y 1 - (D.endData e).start))) := by
    funext y
    rw [show (D.endData e).region.distance y =
      sg (D.endData e).direction * (y 1 - (D.endData e).start) from
      end_distance (D.endData e).direction (D.endData e).start y]
  rw [h]
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_dist _ _))

theorem scalar_mult {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) {a : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec W m 2 f →
      IsChartSobolevVec W m 2 (fun y => a y • f y) ∧
        chartSobolevNormVec W m 2 (fun y => a y • f y) ≤ C * chartSobolevNormVec W m 2 f := by
  have hM : ∀ r : ℕ, ContDiffOn ℝ r
      (fun y i j => (a y • (1 : Matrix ι ι ℝ)) i j) U := by
    intro r
    have har : ContDiffOn ℝ r a U := (ha.of_le (by exact_mod_cast le_top)).contDiffOn
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact har.mul contDiffOn_const
  obtain ⟨C, hC, h⟩ := matrixMultiplier ι U hU (fun y => a y • (1 : Matrix ι ι ℝ)) hM m 2
    exponentTwo W hW hWU
  have e : ∀ f : PlaneCoord → ι → ℝ, (fun y => (a y • (1 : Matrix ι ι ℝ)) *ᵥ f y) =
      fun y => a y • f y := fun f => by
    funext y
    rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  refine ⟨C, hC.le, fun f hf => ?_⟩
  have := h f hf
  rwa [e f] at this

theorem order_sub (hD : D.Admissible k δb δm) : 1 ≤ k - 1 := by
  have h : 6 ≤ k := hD.order
  omega

theorem end_interior (hD : D.Admissible k δb δm) (e : D.E) {y : PlaneCoord} {R : ℝ}
    (hR : 0 < R) (hsub : closedBall y R ⊆ (D.endData e).region.strip) :
    Loc D k δb δm (fun s => srcEndExpr D δb δm s e) (ball y (R / 3)) := by
  have hk : 1 ≤ k := order_pos hD
  have hk1 := order_sub hD
  have hSo : IsOpen (D.endData e).region.strip := (D.endData e).region.isOpen_strip
  set w : PlaneCoord → ℝ := fun z =>
    Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) with hwdef
  have hws : ContDiff ℝ ∞ w := contDiff_weight e _
  set V := ball y (R / 3) with hVdef
  set W := ball y (2 * R / 3) with hWdef
  set U₁ := ball y (3 * R / 4) with hU₁def
  set U₂ := ball y R with hU₂def
  have hcl : ∀ r : ℝ, 0 < r → closure (ball y r) = closedBall y r :=
    fun r hr => closure_ball y hr.ne'
  have hrel : ∀ r r' : ℝ, 0 < r → r < r' → IsChartRelCompact (ball y r) (ball y r') := by
    intro r r' hr hrr
    refine ⟨?_, ?_⟩ <;> rw [hcl r hr]
    · exact isCompact_closedBall _ _
    · exact closedBall_subset_ball hrr
  have hVW : IsChartRelCompact V W := hrel _ _ (by positivity) (by linarith)
  have hWU₁ : IsChartRelCompact W U₁ := hrel _ _ (by positivity) (by linarith)
  have hU₁S : U₁ ⊆ (D.endData e).region.strip :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
  have hU₂S : U₂ ⊆ (D.endData e).region.strip := ball_subset_closedBall.trans hsub
  have hWS : IsChartRelCompact W (D.endData e).region.strip := by
    refine ⟨hWU₁.1, hWU₁.2.trans hU₁S⟩
  have hWS' : W ⊆ (D.endData e).region.strip := hWU₁.2.trans' subset_closure |>.trans hU₁S
  obtain ⟨C, hC, hest⟩ := chartInteriorEstimate (D.endData e).op (D.endData e).region.strip hSo
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e) k hk V W isOpen_ball isOpen_ball hVW hWS
  -- end norms on the balls
  have hU₂loc := end_local (D.endData e).direction (D.endData e).start hk
    (isCompact_closedBall y R) hsub (isOpen_ball (x := y) (ε := R)) ball_subset_closedBall
  obtain ⟨M, hM0, hM⟩ := hU₂loc
  obtain ⟨M', hM'0, hM'⟩ := end_local (D.endData e).direction (D.endData e).start hk1
    (isCompact_closedBall y R) hsub (isOpen_ball (x := y) (ε := 3 * R / 4))
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨CM, hCM0, hCM⟩ := scalar_mult (ι := ι) isOpen_ball (isOpen_ball (x := y)
    (ε := 2 * R / 3)) hWU₁ hws (k - 1)
  -- bounds for the weight and the volume
  obtain ⟨Cw, hCw⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn
    hws.continuous.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hWU₁.1.measure_lt_top⟩
  set K0 : ℝ := chartSobolevNorm W 0 2 (fun _ => 1) with hK0
  have hK00 : 0 ≤ K0 := ENNReal.toReal_nonneg
  set q : SrcTuple D → ℝ := fun s =>
    (∑ i, (eLpNorm (fun z => s.2.2 e z i) 2 (volume.restrict W)).toReal) + ∑ i, |s.2.1 e i|
    with hq
  have hprobe : IsProbe D k δb δm q := by
    refine (isProbe_sum Finset.univ fun i _ => ?_).add
      (isProbe_sum Finset.univ fun i _ => isProbe_const e i)
    refine isProbe_l2 (fun s z => s.2.2 e z i) (fun s t => rfl) (isOpen_ball (x := y) (ε := R))
      (by positivity) (by linarith : 2 * R / 3 < 3 * R / 4)
      (closedBall_subset_ball (by linarith)) ⟨M, hM0, fun s hs => ?_⟩
    have h1 := hM _ (hs.2.2.1 e i)
    have h2 := chartSobolevNorm_mono_order isOpen_ball hk exponentTwo h1.1
    exact ⟨h2.1, h2.2.trans (h1.2.trans
      (mul_le_mul_of_nonneg_left (end_le_srcNorm s e i) hM0))⟩
  refine ⟨q, hprobe, C * (K0 + |Cw| + CM * M' * Fintype.card ι + 1), by positivity,
    fun s hs η hη h => ?_⟩
  have hρ : ∀ i, Memℒp (fun z => s.2.2 e z i) 2 (volume.restrict W) := by
    intro i
    obtain ⟨G, hG⟩ := (hM _ (hs.2.2.1 e i)).1
    have h00 := zero_mem_multiIndices k
    have h0 : (fun z => s.2.2 e z i) =ᵐ[volume.restrict U₂] G (0, 0) := (hG _ h00).1
    exact ((hG _ h00).2.ae_eq h0.symm).mono_measure
      (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  have hwρ : ∀ i, Memℒp (fun z => w z * s.2.2 e z i) 2 (volume.restrict W) ∧
      eLpNorm (fun z => w z * s.2.2 e z i) 2 (volume.restrict W) ≤
        ENNReal.ofReal |Cw| * eLpNorm (fun z => s.2.2 e z i) 2 (volume.restrict W) := by
    intro i
    have hb : ∀ᵐ z ∂volume.restrict W, ‖w z * s.2.2 e z i‖ ≤ |Cw| * ‖s.2.2 e z i‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (hCw z (ball_subset_closedBall
        (ball_subset_ball (by linarith : 2 * R / 3 ≤ R) hz))).trans (le_abs_self _)
    have hm : AEStronglyMeasurable (fun z => w z * s.2.2 e z i) (volume.restrict W) :=
      hws.continuous.aestronglyMeasurable.mul (hρ i).aestronglyMeasurable
    exact ⟨(hρ i).of_le_mul hm hb, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2⟩
  have hu : ∀ i, Memℒp (fun z => srcEndExpr D δb δm s e z i) 2 (volume.restrict W) ∧
      (eLpNorm (fun z => srcEndExpr D δb δm s e z i) 2 (volume.restrict W)).toReal ≤
        K0 * |s.2.1 e i| +
          |Cw| * (eLpNorm (fun z => s.2.2 e z i) 2 (volume.restrict W)).toReal := by
    intro i
    have e1 : (fun z => srcEndExpr D δb δm s e z i) =
        (fun _ => s.2.1 e i) + fun z => w z * s.2.2 e z i := by
      funext z
      simp [srcEndExpr, hwdef]
    have hc : Memℒp (fun _ : PlaneCoord => s.2.1 e i) 2 (volume.restrict W) := memℒp_const _
    rw [e1]
    refine ⟨hc.add (hwρ i).1, ?_⟩
    have h1 := eLpNorm_add_le (p := 2) hc.aestronglyMeasurable
      (hwρ i).1.aestronglyMeasurable (by norm_num)
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hc.eLpNorm_ne_top, (hwρ i).1.eLpNorm_ne_top⟩) h1
    rw [ENNReal.toReal_add hc.eLpNorm_ne_top (hwρ i).1.eLpNorm_ne_top] at h2
    refine h2.trans (add_le_add (le_of_eq ?_) ?_)
    · have h3 := (norm_zero_eq isOpen_ball hc).2
      have h4 := chartNorm_smul W isOpen_ball 0 2 exponentTwo (s.2.1 e i) (fun _ => 1)
        (const_sob isOpen_ball hWU₁.1 0)
      simp only [mul_one] at h4
      rw [← h3, h4, mul_comm]
    · have h3 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hρ i).eLpNorm_ne_top) (hwρ i).2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg Cw)] at h3
  have hu0 : IsChartSobolevVec W 0 2 (srcEndExpr D δb δm s e) :=
    fun i => (norm_zero_eq isOpen_ball (hu i).1).1
  have hn0 : chartSobolevNormVec W 0 2 (srcEndExpr D δb δm s e) ≤ (K0 + |Cw|) * q s := by
    have h1 : chartSobolevNormVec W 0 2 (srcEndExpr D δb δm s e) ≤
        ∑ i, (K0 * |s.2.1 e i| +
          |Cw| * (eLpNorm (fun z => s.2.2 e z i) 2 (volume.restrict W)).toReal) :=
      Finset.sum_le_sum fun i _ => by
        rw [(norm_zero_eq isOpen_ball (hu i).1).2]
        exact (hu i).2
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have a : 0 ≤ ∑ i, |s.2.1 e i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have b : 0 ≤ ∑ i, (eLpNorm (fun z => s.2.2 e z i) 2 (volume.restrict W)).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    simp only [hq]
    nlinarith [abs_nonneg Cw]
  -- the right hand side
  have hθ : ∀ i, IsEndSobolev (D.endData e).region (k - 1)
      (fun z => tgtWeighted D δb δm η e z i) := fun i => hη.2.1 e i
  have hθU : IsChartSobolevVec U₁ (k - 1) 2 (tgtWeighted D δb δm η e) :=
    fun i => (hM' _ (hθ i)).1
  have hθn : chartSobolevNormVec U₁ (k - 1) 2 (tgtWeighted D δb δm η e) ≤
      M' * Fintype.card ι * tgtNorm D k δb δm η := by
    have h1 : chartSobolevNormVec U₁ (k - 1) 2 (tgtWeighted D δb δm η e) ≤
        ∑ _i : ι, M' * tgtNorm D k δb δm η := by
      refine Finset.sum_le_sum fun i _ => (hM' _ (hθ i)).2.trans
        (mul_le_mul_of_nonneg_left ?_ hM'0)
      have h2 : endSobolevNorm (D.endData e).region (k - 1)
          (fun z => tgtWeighted D δb δm η e z i) ≤
          endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) :=
        Finset.single_le_sum (f := fun i => endSobolevNorm (D.endData e).region (k - 1)
          (fun z => tgtWeighted D δb δm η e z i)) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ i)
      exact h2.trans (end_le_tgtNorm η e)
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hWU₁' : W ⊆ U₁ := subset_closure.trans hWU₁.2
  have hθW := isChartSobolevVec_restrict U₁ W isOpen_ball hWU₁' (k - 1) 2 hθU
  have hθWn := (chartSobolevNormVec_restrict U₁ W isOpen_ball hWU₁' (k - 1) 2 hθU).trans hθn
  obtain ⟨hηW, hηn⟩ := hCM _ hθW
  have eη : (fun z => w z • tgtWeighted D δb δm η e z) = η.2 e := by
    funext z
    unfold tgtWeighted
    rw [smul_smul]
    simp only [hwdef]
    rw [← Real.exp_add, show -D.endWeight δb δm e * (D.endData e).region.distance z +
      D.endWeight δb δm e * (D.endData e).region.distance z = 0 by ring, Real.exp_zero, one_smul]
  rw [eη] at hηW hηn
  have hwe := weakEquation_mono (D.endData e).op hSo hWS' (h.2 e)
  obtain ⟨h1, h2⟩ := hest (srcEndExpr D δb δm s e) (η.2 e) hwe hu0 hηW
  refine ⟨h1, h2.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have ht := tgtNorm_nonneg (D := D) (k := k) (δb := δb) (δm := δm) η
  have hq0 := hprobe.nonneg s
  have h3 := hηn.trans (mul_le_mul_of_nonneg_left hθWn hCM0)
  have a : 0 ≤ CM * M' * (Fintype.card ι : ℝ) := by positivity
  nlinarith [abs_nonneg Cw, mul_nonneg (add_nonneg hK00 (abs_nonneg Cw)) ht,
    mul_nonneg a hq0]

/-- The remainder is controlled by the end expression on every bounded open set. -/
theorem rho_of_expr (e : D.E) {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (h : Loc D k δb δm (fun s => srcEndExpr D δb δm s e) V) :
    Loc D k δb δm (fun s => s.2.2 e) V := by
  obtain ⟨q, hq, C, hC, h⟩ := h
  obtain ⟨N, hN0, hN⟩ := constVec_sob (ι := ι) hV hVc k
  have hws : ContDiff ℝ ∞ fun y =>
      Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) := contDiff_weight e _
  obtain ⟨CM, hCM0, hCM⟩ := scalar_mult (ι := ι) (U := univ) isOpen_univ hV
    ⟨hVc, subset_univ _⟩ hws k
  set q' : SrcTuple D → ℝ := fun s => q s + ∑ i, |s.2.1 e i| with hq'
  have hprobe : IsProbe D k δb δm q' :=
    hq.add (isProbe_sum Finset.univ fun i _ => isProbe_const e i)
  refine ⟨q', hprobe, CM * (C + N), by positivity, fun s hs η hη hw => ?_⟩
  obtain ⟨hu, hun⟩ := h s hs η hη hw
  obtain ⟨hc, hcn⟩ := hN (fun i => -(s.2.1 e i))
  have hadd := sobVec_add hV hu hc
  obtain ⟨h1, h2⟩ := hCM _ hadd.1
  have eρ : (fun y => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
      (srcEndExpr D δb δm s e y + fun i => -(s.2.1 e i))) = s.2.2 e := by
    funext y
    have : srcEndExpr D δb δm s e y + (fun i => -(s.2.1 e i)) =
        Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) • s.2.2 e y := by
      funext i
      simp [srcEndExpr]
    rw [this, smul_smul, ← Real.exp_add,
      show D.endWeight δb δm e * (D.endData e).region.distance y +
        -D.endWeight δb δm e * (D.endData e).region.distance y = 0 by ring, Real.exp_zero,
      one_smul]
  rw [eρ] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCM0
  have hcn' : chartSobolevNormVec V k 2 (fun _ i => -(s.2.1 e i)) ≤
      N * ∑ i, |s.2.1 e i| := by
    refine hcn.trans (le_of_eq ?_)
    simp only [abs_neg]
  have ht := tgtNorm_nonneg (D := D) (k := k) (δb := δb) (δm := δm) η
  have hq0 := hq.nonneg s
  have hs0 : 0 ≤ ∑ i, |s.2.1 e i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := hadd.2.trans (add_le_add hun hcn')
  simp only [hq']
  nlinarith [mul_nonneg hC hs0, mul_nonneg hN0 ht, mul_nonneg hN0 hq0]

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
