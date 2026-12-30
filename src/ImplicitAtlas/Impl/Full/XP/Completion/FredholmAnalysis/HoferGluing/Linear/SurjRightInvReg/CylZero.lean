import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Cylinder

/-!
# Solvability of the unweighted translation-invariant limit operator `Dinf L 0` on main ends

Specializes `CylindricalFredholm.Cokernel.cylinder_solve` to `κ = 0` on a main end `e` of an
admissible `CylindricalEllipticData`, where `0 ∉ endEigenvalues` follows directly from the
positive spectral gap `0 < δm < m.gap`.
-/
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (word_translate)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity (norm_eq_jet)
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Circle estimate for the unweighted limit operator (`κ = 0`) of a main end. -/
theorem end_circle_zero (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (m : MainOrbitData ι)
    (hm : (D.endData e).spectral = .main m) :
    (∀ t, ((D.endData e).limit.a₁ t).det ≠ 0) ∧ (∀ t, ((D.endData e).limit.a₀ t).det ≠ 0) ∧
    IsSymmetricFor (D.endData e).limit 1 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ → ι → ℝ, ContDiff ℝ ∞ v → Function.Periodic v 1 →
      ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 ≤
        C * ∫ t in (0 : ℝ)..1, ‖opVal (D.endData e).limit v (_root_.deriv v) t - (0 : ℝ) • v t‖ ^ 2 := by
  have hE := hD.ends e
  have h1 : ∀ t, ((D.endData e).limit.a₁ t).det ≠ 0 := by
    intro t
    refine det_ne_zero_of_bijective ?_
    have := hE.limit_elliptic t (planeDir 1) (by
      intro h
      have := congrArg (fun y : PlaneCoord => y 1) h
      simp [planeDir, EuclideanSpace.single_apply] at this)
    simpa [planeDir, EuclideanSpace.single_apply] using this
  have h0 : ∀ t, ((D.endData e).limit.a₀ t).det ≠ 0 := by
    intro t
    refine det_ne_zero_of_bijective ?_
    have := hE.limit_elliptic t (planeDir 0) (by
      intro h
      have := congrArg (fun y : PlaneCoord => y 0) h
      simp [planeDir, EuclideanSpace.single_apply] at this)
    simpa [planeDir, EuclideanSpace.single_apply] using this
  have hsp : IsLimitAsymptoticOperator (D.endData e).limit m.A := by
    have h := hE.spectral
    rw [hm] at h
    exact h
  have hmain : (D.endData e).spectral.isMain := by rw [hm]; trivial
  have hgap : δm < m.gap := by
    have h := hD.weights.2.2 ⟨e, hmain⟩
    simpa [hm, EndSpectralData.gap] using h
  have hgap_pos : 0 < m.gap := lt_trans hD.weights.2.1.1 hgap
  have h0_not_eig : (0 : ℝ) ∉ endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) m.A :=
    isEndGap.excludes _ _ m.isGap (by simpa using hgap_pos)
  refine ⟨h1, h0, symm_main _ h1 hsp m.selfAdjoint, circle_bound _ h1 h0 hsp 0 h0_not_eig⟩

/-- Smooth `L²` cylinder estimate for `Pop L 0` on a main end. -/
theorem end_smooth_zero (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (m : MainOrbitData ι)
    (hm : (D.endData e).spectral = .main m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ, IsCyl f →
      (∫ y in strip01, ‖f y‖ ^ 2) ≤
        K * (∫ y in strip01, ‖Pop (D.endData e).limit 0 f y‖ ^ 2) ∧
      (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤
        K * (∫ y in strip01, ‖Pop (D.endData e).limit 0 f y‖ ^ 2) := by
  obtain ⟨h1, -, hsym, C, hC0, hC⟩ := end_circle_zero D k δb δm hD e m hm
  exact smooth_cylinder _ 0 h1 transpose_one (fun x => by rw [one_mulVec]) hsym hC0 hC

/-- Formal adjoint `L²` estimate for `Dinf L 0` on a main end. -/
theorem adjoint_estimate_zero (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (m : MainOrbitData ι)
    (hm : (D.endData e).spectral = .main m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : PlaneCoord → ι → ℝ, IsCyl v →
      (∫ y in strip01, ‖v y‖ ^ 2) ≤ K * ∫ y in strip01,
        ‖(adj (Dinf (D.endData e).limit 0)).applySmooth v y‖ ^ 2 := by
  obtain ⟨h₁, -, hsym, -⟩ := end_circle_zero D k δb δm hD e m hm
  obtain ⟨K, hK0, hK⟩ := end_smooth_zero D k δb δm hD e m hm
  set L := (D.endData e).limit with hL
  refine ⟨K, hK0, fun v hv => ?_⟩
  set P : PlaneCoord → ι → ℝ := (adj (Dinf L 0)).applySmooth v with hP
  have hPw : ∀ y, P y = -D1 v y + (M0 L (y 0) *ᵥ D0 v y + N0 L 0 (y 0) *ᵥ v y) := by
    intro y
    have h := adjoint_factor L 0 h₁ transpose_one hsym hv y
    simpa only [one_mulVec] using h
  have hpop : ∀ y, Pop L 0 (fun y => v (refl y)) y = P (refl y) := by
    intro y
    obtain ⟨d0, d1⟩ := D_refl hv.smooth y
    have e0 : (refl y) 0 = y 0 := pt_zero _ _
    unfold Pop
    rw [d1, Bop_eq, d0, hPw, e0]
  have vR : IsCyl fun y => v (refl y) := IsCyl.refl hv
  have Pc : Continuous P := by
    have e : P = fun y => -D1 v y + (M0 L (y 0) *ᵥ D0 v y + N0 L 0 (y 0) *ᵥ v y) := funext hPw
    rw [e]
    have c0 : Continuous (D0 v) := (contDiff_D v hv.smooth _).continuous
    have c1 : Continuous (D1 v) := (contDiff_D v hv.smooth _).continuous
    exact c1.neg.add ((cont_mulVec (fun i j => (continuous_M0 L h₁ i j).comp (continuous_coord 0))
      c0).add (cont_mulVec (fun i j => (continuous_N0 L 0 h₁ i j).comp (continuous_coord 0))
      hv.smooth.continuous))
  obtain ⟨R, hR⟩ := hv.support
  have Psupp : ∀ y : PlaneCoord, R + 1 ≤ |y 1| → P y = 0 := by
    intro y hy
    rw [hPw, D0, D1, fderiv_support hR y _ hy, fderiv_support hR y _ hy, hR y (by linarith)]
    simp
  have iP : IntegrableOn (fun y => ‖P y‖ ^ 2) strip01 :=
    integrableOn_strip_of_support (Pc.norm.pow 2) (R := R + 1) fun y hy => by
      simp [Psupp y hy]
  have iPR : IntegrableOn (fun y => ‖P (refl y)‖ ^ 2) strip01 := by
    refine integrableOn_strip_of_support ((Pc.comp contDiff_refl.continuous).norm.pow 2)
      (R := R + 1) fun y hy => ?_
    have : R + 1 ≤ |(refl y) 1| := by
      rw [show (refl y) 1 = -y 1 from pt_one _ _, abs_neg]
      exact hy
    simp [Psupp _ this]
  have h2 : (∫ y in strip01, ‖v y‖ ^ 2) = ∫ y in strip01, ‖v (refl y)‖ ^ 2 :=
    (integral_strip_refl (g := fun y => ‖v y‖ ^ 2) (IsCyl.integrable_sq hv)
      (IsCyl.integrable_sq vR)).symm
  have h3 : (∫ y in strip01, ‖Pop L 0 (fun y => v (refl y)) y‖ ^ 2) =
      ∫ y in strip01, ‖P y‖ ^ 2 := by
    rw [← integral_strip_refl (g := fun y => ‖P y‖ ^ 2) iP iPR]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hpop])
  rw [h2, ← h3]
  exact (hK _ vR).1

set_option maxHeartbeats 2000000 in
/-- **Solvability of the unweighted limit operator `Dinf L 0` on the whole cylinder** with
`W^{k,2}` estimates, for any main end of an admissible `CylindricalEllipticData`. -/
theorem cylinder_solve_zero (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (m : MainOrbitData ι)
    (hm : (D.endData e).spectral = .main m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : PlaneCoord → ι → ℝ, (∀ y, g (y + planeDir 0) = g y) →
      (∀ i, AEStronglyMeasurable (fun y => g y i) volume) →
      ∀ G : ι → ℕ × ℕ → PlaneCoord → ℝ,
      (∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G i ab) ∧
          Memℒp (G i ab) 2 (volume.restrict strip01)) →
      ∃ (u : PlaneCoord → ι → ℝ) (H : ι → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ y, u (y + planeDir 0) = u y) ∧
        (Dinf (D.endData e).limit 0).WeakEquation univ u g ∧
        (∀ i, ∀ ab ∈ chartMultiIndices k,
          chartWeakDerivWord univ (chartDirectionWord ab) (fun y => u y i) (H i ab)) ∧
        ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ) ≤
          C * ∑ i, ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) := by
  classical
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨h₁, -, -, -⟩ := end_circle_zero D k δb δm hD e m hm
  have hell := (hD.ends e).limit_elliptic
  obtain ⟨K, hK0, hK⟩ := adjoint_estimate_zero D k δb δm hD e m hm
  set L := (D.endData e).limit with hL
  have hP : (Dinf L 0).SmoothEllipticOn univ :=
    smoothElliptic_Dinf L 0 h₁ fun t ξ h => by
      rw [add_comm]
      exact hell t ξ h
  have rc : ∀ (p : PlaneCoord) (r R : ℝ), 0 < r → r < R → IsChartRelCompact (ball p r) (ball p R) := by
    intro p r R hr hrR
    refine ⟨?_, ?_⟩ <;> rw [closure_ball p hr.ne']
    · exact isCompact_closedBall _ _
    · exact closedBall_subset_ball hrR
  have rcu : ∀ (p : PlaneCoord) (R : ℝ), 0 < R → IsChartRelCompact (ball p R) univ := by
    intro p R hR
    refine ⟨?_, subset_univ _⟩
    rw [closure_ball p hR.ne']
    exact isCompact_closedBall _ _
  have interior := fun p : PlaneCoord =>
    XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.chartInteriorEstimate (Dinf L 0) univ
      isOpen_univ hP k (by omega) (ball p 2) (ball p 3) isOpen_ball isOpen_ball
      (rc p 2 3 two_pos (by norm_num)) (rcu p 3 three_pos)
  obtain ⟨C₂, hC₂, est⟩ := interior 0
  set C₁ : ℝ := Real.sqrt (Fintype.card ι * K) with hC₁
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  set M : ℝ := 2 * C₂ ^ 2 * Fintype.card ι with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨ENNReal.ofReal M * 42 * (ENNReal.ofReal (C₁ ^ 2) + 1), ?_, fun g gp gm G hG => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)
  set μs := volume.restrict strip01 with hμs
  have h00 : ∀ n : ℕ, (0, 0) ∈ chartMultiIndices n := fun n => by
    simp [chartMultiIndices]
  have g00 : ∀ i, (fun y => g y i) =ᵐ[volume] G i (0, 0) := by
    intro i
    have h : (fun y => g y i) =ᵐ[volume.restrict univ] G i (0, 0) := (hG i (0, 0) (h00 _)).1
    rwa [Measure.restrict_univ] at h
  have g2 : ∀ i, Memℒp (fun y => g y i) 2 μs := fun i =>
    (hG i (0, 0) (h00 _)).2.ae_eq (ae_restrict_of_ae (g00 i).symm)
  set G' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => G i ab (fold y) with hG'
  have G'e : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), G' i ab =ᵐ[volume] G i ab := by
    intro i ab hab
    exact fold_ae (word_periodic (hG i ab hab).1 fun y => congrFun (gp y) i)
  have G'p : ∀ i ab y, G' i ab (y + planeDir 0) = G' i ab y := fun i ab y => by
    simp only [hG', fold_add_period]
  have G'm : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), AEStronglyMeasurable (G' i ab) volume :=
    fun i ab hab => (word_aesm (hG i ab hab).1 (gm i)).congr (G'e i ab hab).symm
  have G'2 : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), Memℒp (G' i ab) 2 μs := fun i ab hab =>
    (hG i ab hab).2.ae_eq (ae_restrict_of_ae (G'e i ab hab).symm)
  set F : VecL2 ι μs := vecLp g g2 with hF
  have vm : ∀ v : cylFields ι, ∀ i, Memℒp (fun y => (v.1) y i) 2 μs := by
    intro v i
    have vc : IsCyl v.1 := v.2
    have c : Continuous fun y => v.1 y i := (continuous_apply i).comp vc.smooth.continuous
    obtain ⟨R, hR⟩ := vc.support
    refine (memℒp_two_iff_integrable_sq c.aestronglyMeasurable).2 ?_
    refine integrableOn_strip_of_support (c.pow 2) (R := R) fun y hy => ?_
    simp [hR y hy]
  have Am : ∀ v : cylFields ι, ∀ i, Memℒp (fun y => (adj (Dinf L 0)).applySmooth v.1 y i) 2 μs := by
    intro v i
    have vc : IsCyl v.1 := v.2
    have c : Continuous fun y => (adj (Dinf L 0)).applySmooth v.1 y i :=
      (continuous_apply i).comp (continuous_applySmooth_of_support isOpen_univ
        (smoothElliptic_adj isOpen_univ hP) (fun m => contDiff_infty.1 vc.smooth m)
        (subset_univ _))
    obtain ⟨R, hR⟩ := vc.support
    refine (memℒp_two_iff_integrable_sq c.aestronglyMeasurable).2 ?_
    refine integrableOn_strip_of_support (c.pow 2) (R := R + 1) fun y hy => ?_
    have o : IsOpen {z : PlaneCoord | R < |z 1|} :=
      isOpen_lt continuous_const (continuous_coord 1).abs
    have h0 : v.1 =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [o.mem_nhds (show R < |y 1| by linarith)] with z hz
      exact hR z (le_of_lt hz)
    have z : (adj (Dinf L 0)).applySmooth v.1 y = 0 := by
      rw [applySmooth_congr _ h0]
      simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet]
    simp [z]
  have dif : ∀ v : cylFields ι, Differentiable ℝ v.1 := fun v =>
    (IsCyl.smooth v.2).differentiable (by simp)
  let Φ : cylFields ι →ₗ[ℝ] VecL2 ι μs :=
    { toFun := fun v => vecLp _ (Am v)
      map_add' := fun v w => by
        change (memℒp_toE (Am (v + w))).toLp _ =
          (memℒp_toE (Am v)).toLp _ + (memℒp_toE (Am w)).toLp _
        rw [← Memℒp.toLp_add]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj (Dinf L 0)).applySmooth (v.1 + w.1)) y =
          toE ((adj (Dinf L 0)).applySmooth v.1) y + toE ((adj (Dinf L 0)).applySmooth w.1) y
        unfold toE
        rw [applySmooth_add _ (dif v) (dif w), Pi.add_apply, map_add]
      map_smul' := fun c v => by
        change (memℒp_toE (Am (c • v))).toLp _ = c • (memℒp_toE (Am v)).toLp _
        rw [← Memℒp.toLp_const_smul]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj (Dinf L 0)).applySmooth (c • v.1)) y =
          c • toE ((adj (Dinf L 0)).applySmooth v.1) y
        unfold toE
        rw [applySmooth_smul _ _ (dif v), Pi.smul_apply, _root_.map_smul] }
  let Λ : cylFields ι →ₗ[ℝ] ℝ :=
    { toFun := fun v => ⟪F, vecLp v.1 (vm v)⟫
      map_add' := fun v w => by
        have e : vecLp (v + w).1 (vm (v + w)) = vecLp v.1 (vm v) + vecLp w.1 (vm w) := by
          unfold vecLp
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (v.1 + w.1) y = toE v.1 y + toE w.1 y
          unfold toE
          rw [Pi.add_apply, map_add]
        change ⟪F, vecLp (v + w).1 (vm (v + w))⟫ =
          ⟪F, vecLp v.1 (vm v)⟫ + ⟪F, vecLp w.1 (vm w)⟫
        rw [e, inner_add_right]
      map_smul' := fun c v => by
        have e : vecLp (c • v).1 (vm (c • v)) = c • vecLp v.1 (vm v) := by
          unfold vecLp
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (c • v.1) y = c • toE v.1 y
          unfold toE
          rw [Pi.smul_apply, _root_.map_smul]
        change ⟪F, vecLp (c • v).1 (vm (c • v))⟫ = c * ⟪F, vecLp v.1 (vm v)⟫
        rw [e, inner_smul_right] }
  have est1 : ∀ v : cylFields ι, ‖vecLp v.1 (vm v)‖ ≤ C₁ * ‖Φ v‖ := by
    intro v
    have vc : IsCyl v.1 := v.2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₁0 (norm_nonneg _))).1 ?_
    rw [mul_pow, hC₁, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hK0)]
    change _ ≤ _ * ‖vecLp _ (Am v)‖ ^ 2
    rw [norm_vecLp_sq, norm_vecLp_sq]
    set P : PlaneCoord → ι → ℝ := (adj (Dinf L 0)).applySmooth v.1 with hPd
    have iv : ∀ i, Integrable (fun y => v.1 y i ^ 2) μs := fun i => (vm v i).integrable_sq
    have iP : ∀ i, Integrable (fun y => P y i ^ 2) μs := fun i => (Am v i).integrable_sq
    have inorm : Integrable (fun y => ‖v.1 y‖ ^ 2) μs := IsCyl.integrable_sq vc
    have h1 : ∑ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ Fintype.card ι * ∫ y, ‖v.1 y‖ ^ 2 ∂μs := by
      have : ∀ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ ∫ y, ‖v.1 y‖ ^ 2 ∂μs := by
        intro i
        refine integral_mono (iv i) inorm fun y => ?_
        have h := norm_le_pi_norm (v.1 y) i
        rw [Real.norm_eq_abs] at h
        calc v.1 y i ^ 2 = |v.1 y i| ^ 2 := (sq_abs _).symm
          _ ≤ ‖v.1 y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : ∫ y, ‖P y‖ ^ 2 ∂μs ≤ ∑ i, ∫ y, P y i ^ 2 ∂μs := by
      rw [← integral_finset_sum _ fun i _ => iP i]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        (integrable_finset_sum _ fun i _ => iP i) (Eventually.of_forall fun y => ?_)
      have h := sq_norm_le_dot (P y)
      simpa only [dotProduct, ← sq] using h
    calc ∑ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ Fintype.card ι * ∫ y, ‖v.1 y‖ ^ 2 ∂μs := h1
      _ ≤ Fintype.card ι * (K * ∑ i, ∫ y, P y i ^ 2 ∂μs) :=
          mul_le_mul_of_nonneg_left ((hK _ vc).trans (mul_le_mul_of_nonneg_left h2 hK0))
            (Nat.cast_nonneg _)
      _ = Fintype.card ι * K * ∑ i, ∫ y, P y i ^ 2 ∂μs := by ring
  have hΛ : ∀ v, |Λ v| ≤ ‖F‖ * C₁ * ‖Φ v‖ := fun v => by
    refine (abs_real_inner_le_norm F (vecLp v.1 (vm v))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (est1 v) (norm_nonneg _)
  obtain ⟨us, hus, hrep⟩ := exists_riesz Φ Λ (mul_nonneg (norm_nonneg F) hC₁0) hΛ
  set u : PlaneCoord → ι → ℝ := fun y i => comp' us (fold y) i with hu
  have up : ∀ y, u (y + planeDir 0) = u y := fun y => by
    simp only [hu, fold_add_period]
  have compm : ∀ i, Measurable fun y => comp' us y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.measurable.comp
      (Lp.stronglyMeasurable us).measurable
  have um : ∀ i, Measurable fun y => u y i := fun i => (compm i).comp measurable_fold
  have uev : ∀ i, (fun y => u y i) =ᵐ[μs] fun y => comp' us y i := by
    intro i
    refine (ae_restrict_iff' measurableSet_strip01).2 (Eventually.of_forall fun y hy => ?_)
    simp only [hu, fold_of_mem_strip hy]
  have u2 : ∀ i, Memℒp (fun y => u y i) 2 μs := fun i =>
    (memℒp_comp' us i).ae_eq (uev i).symm
  have weak : (Dinf L 0).WeakEquation univ u g := by
    refine weak_of_periodic_tests L 0 h₁ hP (fun i => (um i).aestronglyMeasurable) up u2 gm gp g2
      fun v hv => ?_
    have h := hrep ⟨v, hv⟩
    change ⟪us, vecLp _ (Am ⟨v, hv⟩)⟫ = ⟪F, vecLp v (vm ⟨v, hv⟩)⟫ at h
    rw [inner_vecLp, inner_vecLp] at h
    have l : ∀ i, ∫ y in strip01, u y i * (adj (Dinf L 0)).applySmooth v y i =
        ∫ y, comp' us y i * (adj (Dinf L 0)).applySmooth v y i ∂μs := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [uev i] with y hy
      rw [hy]
    have r : ∀ i, ∫ y in strip01, g y i * v y i = ∫ y, comp' F y i * v y i ∂μs := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [(memℒp_toE g2).coeFn_toLp] with y hy
      have e : comp' F y i = g y i := by
        have := congrArg (fun z : EuclideanSpace ℝ ι => z i) hy
        exact this
      rw [e]
    simp only [l, r]
    exact h
  have gtr : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), ∀ (c : PlaneCoord), c 0 = 0 →
      ∀ p : PlaneCoord,
      chartWeakDerivWord (ball p 3) (chartDirectionWord ab) (fun y => g (y + c) i)
        (fun y => G' i ab (y + c)) ∧ Memℒp (fun y => G' i ab (y + c)) 2
          (volume.restrict (ball p 3)) := by
    intro i ab hab c hc p
    have w0 := word_translate isOpen_univ c (fun _ => by simp) _ (hG i ab hab).1
    have w1 := word_restrict isOpen_univ isOpen_ball (subset_univ (ball p 3)) _ _ _ w0
    have eq : (fun y => G i ab (y + c)) =ᵐ[volume.restrict (ball p 3)] fun y => G' i ab (y + c) :=
      ae_restrict_of_ae (ae_comp_add (G'e i ab hab).symm c)
    have per : ∀ y, G' i ab (y + planeDir 0 + c) = G' i ab (y + c) := fun y => by
      rw [add_right_comm, G'p]
    refine ⟨?_, memℒp_bounded ((G'm i ab hab).comp_quasiMeasurePreserving
      (mp_add c).quasiMeasurePreserving) per (memℒp_shift (G'2 i ab hab) hc) isBounded_ball⟩
    exact word_target w1 eq
  have utr : ∀ i, ∀ c : PlaneCoord, c 0 = 0 → ∀ p : PlaneCoord,
      Memℒp (fun y => u (y + c) i) 2 (volume.restrict (ball p 3)) := by
    intro i c hc p
    have per : ∀ y, u (y + planeDir 0 + c) i = u (y + c) i := fun y => by
      rw [add_right_comm, up]
    exact memℒp_bounded ((um i).comp (measurable_id.add_const c)).aestronglyMeasurable per
      (memℒp_shift (u2 i) hc) isBounded_ball
  have hyps : ∀ c : PlaneCoord, c 0 = 0 → ∀ p : PlaneCoord,
      IsChartSobolevVec (ball p 3) 0 2 (fun y => u (y + c)) ∧
      IsChartSobolevVec (ball p 3) (k - 1) 2 (fun y => g (y + c)) := by
    intro c hc p
    refine ⟨fun i => ⟨fun _ y => u (y + c) i, fun ab hab => ?_⟩, fun i => ?_⟩
    · have : ab = (0, 0) := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hab
        ext <;> omega
      subst this
      exact ⟨EventuallyEq.rfl, utr i c hc p⟩
    · exact ⟨fun ab y => G' i ab (y + c), fun ab hab => gtr i ab hab c hc p⟩
  have z0 : (0 : PlaneCoord) 0 = 0 := rfl
  have loc : ∀ p : PlaneCoord, IsChartSobolevVec (ball p 2) k 2 u := by
    intro p
    obtain ⟨C, _, h⟩ := interior p
    have h' := hyps 0 z0 p
    simp only [add_zero] at h'
    exact (h u g (weakEquation_mono _ isOpen_univ (subset_univ _) weak) h'.1 h'.2).1
  set V : ℤ × ℤ → Set PlaneCoord := fun a => ball (pt a.1 a.2) 2 with hV
  have cov : ∀ y : PlaneCoord, ∃ a, y ∈ V a := by
    intro y
    refine ⟨(⌊y 0⌋, ⌊y 1⌋), ?_⟩
    simp only [hV, mem_ball, dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have a0 : (y - pt ⌊y 0⌋ ⌊y 1⌋ : PlaneCoord) 0 = Int.fract (y 0) := by
      have : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) : PlaneCoord) 0 =
          y 0 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 0 := rfl
      rw [this, pt_zero]
      rfl
    have a1 : (y - pt ⌊y 0⌋ ⌊y 1⌋ : PlaneCoord) 1 = Int.fract (y 1) := by
      have : (y - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) : PlaneCoord) 1 =
          y 1 - pt (⌊y 0⌋ : ℝ) (⌊y 1⌋ : ℝ) 1 := rfl
      rw [this, pt_one]
      rfl
    rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have b0 := Int.fract_nonneg (y 0)
    have b1 := Int.fract_nonneg (y 1)
    have c0 := Int.fract_lt_one (y 0)
    have c1 := Int.fract_lt_one (y 1)
    nlinarith
  have glue : ∀ i, ∀ ab ∈ chartMultiIndices k, ∃ H,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => u y i) H := by
    intro i ab hab
    have : ∀ a : ℤ × ℤ, ∃ H, chartWeakDerivWord (V a) (chartDirectionWord ab)
        (fun y => u y i) H := by
      intro a
      obtain ⟨J, hJ⟩ := loc (pt a.1 a.2) i
      exact ⟨J ab, (hJ ab hab).1⟩
    choose J hJ using this
    obtain ⟨H, hH, -⟩ := glue_word V (fun _ => isOpen_ball) cov _ _ J hJ
    exact ⟨H, hH⟩
  choose! H hH using glue
  set H' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    if h : AEMeasurable (H i ab) volume then h.mk (H i ab) (fold y) else 0 with hH'
  have Hm : ∀ i, ∀ ab ∈ chartMultiIndices k, AEMeasurable (H i ab) volume := fun i ab hab =>
    (word_aesm (hH i ab hab) (um i).aestronglyMeasurable).aemeasurable
  have H'm : ∀ i ab, Measurable (H' i ab) := by
    intro i ab
    by_cases h : AEMeasurable (H i ab) volume
    · simp only [hH', dif_pos h]
      exact h.measurable_mk.comp measurable_fold
    · simp only [hH', dif_neg h]
      exact measurable_const
  have H'p : ∀ i ab y, H' i ab (y + planeDir 0) = H' i ab y := fun i ab y => by
    simp only [hH', fold_add_period]
  have H'e : ∀ i, ∀ ab ∈ chartMultiIndices k, H' i ab =ᵐ[volume] H i ab := by
    intro i ab hab
    have h := Hm i ab hab
    have per := word_periodic (hH i ab hab) fun y => congrFun (up y) i
    have e : H' i ab = fun y => h.mk (H i ab) (fold y) := by
      funext y
      simp only [hH', dif_pos h]
    rw [e]
    exact (ae_fold h.ae_eq_mk.symm).trans (fold_ae per)
  refine ⟨u, H', up, weak, fun i ab hab => word_target (hH i ab hab) (by
    rw [Measure.restrict_univ]
    exact (H'e i ab hab).symm), ?_⟩
  set c : ℤ → PlaneCoord := fun n => pt 0 n with hc
  have c00 : ∀ n, c n 0 = 0 := fun n => pt_zero _ _
  set NG : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ)
    with hNG
  set fu : ι → PlaneCoord → ℝ≥0∞ := fun i y => ‖u y i‖ₑ ^ (2 : ℝ) with hfu
  set fg : ι → ℕ × ℕ → PlaneCoord → ℝ≥0∞ := fun i ab y => ‖G' i ab y‖ₑ ^ (2 : ℝ) with hfg
  have shiftl : ∀ (f : PlaneCoord → ℝ≥0∞) (n : ℤ) (r : ℝ),
      ∫⁻ y in ball (0 : PlaneCoord) r, f (y + c n) = ∫⁻ y in ball (c n) r, f y := by
    intro f n r
    have emb : MeasurableEmbedding fun y : PlaneCoord => y + c n :=
      (MeasurableEquiv.addRight (c n)).measurableEmbedding
    have pre : (fun y : PlaneCoord => y + c n) ⁻¹' ball (c n) r = ball 0 r := by
      ext y
      simp [mem_ball, dist_eq_norm]
    have := (mp_add (c n)).setLIntegral_comp_preimage_emb emb f (ball (c n) r)
    rwa [pre] at this
  have perV : ∀ n : ℤ, ∑ i, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in ball (0 : PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal M * ∑ i, ((∫⁻ y in ball (c n) 3, fu i y) +
        ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in ball (c n) 3, fg i ab y) := by
    intro n
    have hy := hyps (c n) (c00 n) 0
    have wk : (Dinf L 0).WeakEquation (ball 0 3) (fun y => u (y + c n)) (fun y => g (y + c n)) :=
      weakEquation_mono _ isOpen_univ (subset_univ _) (weak_shift L 0 h₁ hP weak (c00 n))
    obtain ⟨hV2, hnorm⟩ := est _ _ wk hy.1 hy.2
    have jets : ∀ i, HasChartWeakJet (ball (0 : PlaneCoord) 2) k 2 (fun y => u (y + c n) i)
        (fun ab y => H' i ab (y + c n)) := by
      intro i ab hab
      obtain ⟨J, hJ⟩ := hV2 i
      have w0 := word_translate isOpen_univ (c n) (fun _ => by simp) _ (hH i ab hab)
      have w1 := word_restrict isOpen_univ isOpen_ball (subset_univ (ball (0 : PlaneCoord) 2))
        _ _ _ w0
      have eq : (fun y => H i ab (y + c n)) =ᵐ[volume.restrict (ball 0 2)]
          fun y => H' i ab (y + c n) := ae_restrict_of_ae (ae_comp_add (H'e i ab hab).symm (c n))
      have w2 := word_target w1 eq
      refine ⟨w2, ?_⟩
      have u12 := weakWordUnique_ae _ isOpen_ball _ _ _ _ _ EventuallyEq.rfl (hJ ab hab).1 w2
      exact (hJ ab hab).2.ae_eq u12
    set A : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0 : PlaneCoord) 2) k 2
      (fun ab y => H' i ab (y + c n)) with hA
    set B : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0 : PlaneCoord) 3) 0 2
      (fun _ y => u (y + c n) i) with hB
    set E : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0 : PlaneCoord) 3) (k - 1) 2
      (fun ab y => G' i ab (y + c n)) with hE
    have t2 : (2 : ℝ≥0∞).toReal = 2 := rfl
    have mi0 : chartMultiIndices 0 = {(0, 0)} := rfl
    have Bv : ∀ i, B i = ∫⁻ y in ball (c n) 3, fu i y := by
      intro i
      simp only [hB, chartJetNormPow, mi0, Finset.sum_singleton, t2]
      exact shiftl (fu i) n 3
    have Ev : ∀ i, E i = ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in ball (c n) 3, fg i ab y := by
      intro i
      simp only [hE, chartJetNormPow, t2]
      exact Finset.sum_congr rfl fun ab _ => shiftl (fg i ab) n 3
    have Av : ∀ i, A i = ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (0 : PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2 : ℝ) := by
      intro i
      simp only [hA, chartJetNormPow, t2]
      rfl
    have fin : ∀ (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ℝ) (J : ℕ × ℕ → PlaneCoord → ℝ),
        HasChartWeakJet U m 2 f J → chartJetNormPow U m 2 J ≠ ⊤ := by
      intro U m f J hJ
      refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
      exact lintegral_sq_lt_top (hJ ab hab).2
    have Bj : ∀ i, HasChartWeakJet (ball (0 : PlaneCoord) 3) 0 2 (fun y => u (y + c n) i)
        (fun _ y => u (y + c n) i) := by
      intro i ab hab
      have : ab = (0, 0) := by rw [mi0] at hab; exact Finset.mem_singleton.1 hab
      subst this
      exact ⟨EventuallyEq.rfl, utr i (c n) (c00 n) 0⟩
    have Ej : ∀ i, HasChartWeakJet (ball (0 : PlaneCoord) 3) (k - 1) 2 (fun y => g (y + c n) i)
        (fun ab y => G' i ab (y + c n)) := fun i ab hab => gtr i ab hab (c n) (c00 n) 0
    have Af : ∀ i, A i ≠ ⊤ := fun i => fin _ _ _ _ (jets i)
    have Bf : ∀ i, B i ≠ ⊤ := fun i => fin _ _ _ _ (Bj i)
    have Ef : ∀ i, E i ≠ ⊤ := fun i => fin _ _ _ _ (Ej i)
    have nA : ∀ i, chartSobolevNorm (ball (0 : PlaneCoord) 2) k 2 (fun y => u (y + c n) i) =
        (A i ^ (1 / (2 : ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (jets i), t2]
    have nB : ∀ i, chartSobolevNorm (ball (0 : PlaneCoord) 3) 0 2 (fun y => u (y + c n) i) =
        (B i ^ (1 / (2 : ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (Bj i), t2]
    have nE : ∀ i, chartSobolevNorm (ball (0 : PlaneCoord) 3) (k - 1) 2 (fun y => g (y + c n) i) =
        (E i ^ (1 / (2 : ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (Ej i), t2]
    unfold chartSobolevNormVec at hnorm
    simp only [nA, nB, nE] at hnorm
    have sq := sum_sq_bound (ι := ι) hC₂.le (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hnorm
    simp only [toReal_sqrt_sq] at sq
    rw [← ENNReal.toReal_sum fun i _ => Af i, ← ENNReal.toReal_sum fun i _ => Bf i,
      ← ENNReal.toReal_sum fun i _ => Ef i, ← ENNReal.toReal_add
        (ENNReal.sum_lt_top.2 fun i _ => (Bf i).lt_top).ne
        (ENNReal.sum_lt_top.2 fun i _ => (Ef i).lt_top).ne] at sq
    have key : ∑ i, A i ≤ ENNReal.ofReal M * (∑ i, B i + ∑ i, E i) := by
      have f1 : ∑ i, A i ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (Af i).lt_top).ne
      have f2 : ∑ i, B i + ∑ i, E i ≠ ⊤ := ENNReal.add_ne_top.2
        ⟨(ENNReal.sum_lt_top.2 fun i _ => (Bf i).lt_top).ne,
          (ENNReal.sum_lt_top.2 fun i _ => (Ef i).lt_top).ne⟩
      rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_le_ofReal sq
    rw [← Finset.sum_add_distrib] at key
    simpa only [Av, Bv, Ev] using key
  have strip_le : ∀ (f : PlaneCoord → ℝ≥0∞),
      ∫⁻ y in strip01, f y ≤ ∑' n : ℤ, ∫⁻ y in ball (0 : PlaneCoord) 2, f (y + c n) := by
    intro f
    have sub : strip01 ⊆ ⋃ n : ℤ, ball (c n) 2 := by
      intro y hy
      refine mem_iUnion.2 ⟨round (y 1), ?_⟩
      rw [mem_ball, dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have a0 : (y - c (round (y 1)) : PlaneCoord) 0 = y 0 := by
        have : (y - c (round (y 1)) : PlaneCoord) 0 = y 0 - c (round (y 1)) 0 := rfl
        rw [this, c00, sub_zero]
      have a1 : (y - c (round (y 1)) : PlaneCoord) 1 = y 1 - round (y 1) := by
        have : (y - c (round (y 1)) : PlaneCoord) 1 = y 1 - c (round (y 1)) 1 := rfl
        rw [this, hc]
        simp only [pt_one]
      rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have h1 := abs_sub_round (y 1)
      have h2 : |y 1 - round (y 1)| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : y 0 ^ 2 ≤ 1 := by
        have := hy.1
        have := hy.2
        nlinarith
      nlinarith
    refine (lintegral_mono_set sub).trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    exact tsum_congr fun n => (shiftl f n 2).symm
  have mfu : ∀ i, Measurable (fu i) := fun i => (um i).enorm.pow_const _
  have pfu : ∀ i y, fu i (y + planeDir 0) = fu i y := fun i y => by
    simp only [hfu, up]
  have fgm : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), ∑' n : ℤ, ∫⁻ y in ball (c n) 3, fg i ab y ≤
      42 * ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) := by
    intro i ab hab
    have h := (G'm i ab hab).aemeasurable
    set Gm : PlaneCoord → ℝ := fun y => h.mk (G' i ab) (fold y) with hGm
    have e1 : Gm =ᵐ[volume] G' i ab := by
      have a := ae_fold h.ae_eq_mk.symm
      have b : (fun y => G' i ab (fold y)) = G' i ab := by
        funext y
        have : fold (fold y) = fold y := by
          have hm : fold y ∈ strip01 := by
            have : (fold y) 0 = Int.fract (y 0) := by
              unfold fold
              have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
                simp [planeDir, EuclideanSpace.single_apply]
              rw [this]
              rfl
            exact ⟨this ▸ Int.fract_nonneg _, this ▸ Int.fract_lt_one _⟩
          exact fold_of_mem_strip hm
        simp only [hG', this]
      rwa [b] at a
    have mG : Measurable Gm := h.measurable_mk.comp measurable_fold
    have pG : ∀ y, ‖Gm (y + planeDir 0)‖ₑ ^ (2 : ℝ) = ‖Gm y‖ₑ ^ (2 : ℝ) := fun y => by
      simp only [hGm, fold_add_period]
    have b1 : ∀ n : ℤ, ∫⁻ y in ball (c n) 3, fg i ab y =
        ∫⁻ y in ball (c n) 3, ‖Gm y‖ₑ ^ (2 : ℝ) := by
      intro n
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [e1] with y hy
      simp only [hfg, hy]
    have b2 : ∫⁻ y in strip01, ‖Gm y‖ₑ ^ (2 : ℝ) = ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [e1.trans (G'e i ab hab)] with y hy
      rw [hy]
    simp only [b1, ← b2]
    exact tsum_ball_le (mG.enorm.pow_const _) pG
  have ubound : ∑ i, ∫⁻ y in strip01, fu i y ≤ ENNReal.ofReal (C₁ ^ 2) * NG := by
    have F2 : ‖F‖ ^ 2 = ∑ i, ∫ y, g y i ^ 2 ∂μs := norm_vecLp_sq g g2
    have l1 : ∑ i, ∫⁻ y in strip01, fu i y = ENNReal.ofReal (‖us‖ ^ 2) := by
      rw [norm_sq_comp, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← lintegral_sq_eq (memℒp_comp' us i)]
      refine lintegral_congr_ae ?_
      filter_upwards [uev i] with y hy
      simp only [hfu, hy]
    have l2 : ENNReal.ofReal (‖F‖ ^ 2) ≤ NG := by
      rw [F2, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← lintegral_sq_eq (g2 i)]
      refine le_trans (le_of_eq (lintegral_congr_ae (ae_restrict_of_ae ?_)))
        (Finset.single_le_sum (f := fun ab => ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ))
          (fun _ _ => zero_le') (h00 (k - 1)))
      filter_upwards [g00 i] with y hy
      rw [hy]
    rw [l1]
    have : ‖us‖ ^ 2 ≤ C₁ ^ 2 * ‖F‖ ^ 2 := by
      rw [← mul_pow, mul_comm C₁]
      exact pow_le_pow_left₀ (norm_nonneg _) hus 2
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_left' l2 _
  have total : ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H' i ab y‖ₑ ^ (2 : ℝ) ≤
      ∑' n : ℤ, ∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (0 : PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2 : ℝ) := by
    rw [tsum_sum fun _ _ => ENNReal.summable]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tsum_sum fun _ _ => ENNReal.summable]
    exact Finset.sum_le_sum fun ab _ => strip_le fun y => ‖H' i ab y‖ₑ ^ (2 : ℝ)
  refine total.trans ((ENNReal.tsum_le_tsum perV).trans ?_)
  rw [ENNReal.tsum_mul_left, mul_assoc, mul_assoc]
  refine mul_le_mul_left' ?_ _
  rw [tsum_sum fun _ _ => ENNReal.summable]
  have per_i : ∀ i, ∑' n : ℤ, ((∫⁻ y in ball (c n) 3, fu i y) +
      ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in ball (c n) 3, fg i ab y) ≤
      42 * ((∫⁻ y in strip01, fu i y) +
        ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ)) := by
    intro i
    rw [ENNReal.tsum_add, tsum_sum fun _ _ => ENNReal.summable, mul_add, Finset.mul_sum]
    exact add_le_add (tsum_ball_le (mfu i) (pfu i)) (Finset.sum_le_sum fun ab hab => fgm i ab hab)
  refine (Finset.sum_le_sum fun i _ => per_i i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_left' ?_ _
  rw [add_mul, one_mul]
  exact add_le_add_right ubound _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
