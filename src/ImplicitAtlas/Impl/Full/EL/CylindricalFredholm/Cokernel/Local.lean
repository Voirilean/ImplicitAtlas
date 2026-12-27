import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Basic

/-!
# Local solvability of a smooth elliptic first order system

On a small disc every square integrable datum has a square integrable weak solution.  The formal
adjoint satisfies `‖v‖ ≤ ‖D* v‖` for test functions on a small disc (the frozen coefficient
estimate and the Poincaré inequality), and the Riesz representation theorem gives the solution
(Pardon, arXiv:1309.2370v6, B.5.2: localization and `p = 2`).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Representation on the range of a linear map -/

theorem exists_riesz {T H : Type*} [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : T →ₗ[ℝ] H) (Λ : T →ₗ[ℝ] ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, |Λ v| ≤ C * ‖Φ v‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ v, ⟪u, Φ v⟫ = Λ v := by
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Λ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := h v
    rw [hv, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  set l : LinearMap.range Φ →ₗ[ℝ] ℝ :=
    ((LinearMap.ker Φ).liftQ Λ hker).comp Φ.quotKerEquivRange.symm.toLinearMap with hldef
  have hl : ∀ v, l ⟨Φ v, LinearMap.mem_range_self Φ v⟩ = Λ v := by
    intro v
    have e : Φ.quotKerEquivRange.symm ⟨Φ v, LinearMap.mem_range_self Φ v⟩ =
        Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [hldef, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
    rfl
  have hb : ∀ w : LinearMap.range Φ, ‖l w‖ ≤ C * ‖w‖ := by
    rintro ⟨w, v, rfl⟩
    rw [hl, Real.norm_eq_abs]
    exact h v
  obtain ⟨g, hg, hn⟩ := Real.exists_extension_norm_eq (LinearMap.range Φ) (l.mkContinuous C hb)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, fun v => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    have := hg ⟨Φ v, LinearMap.mem_range_self Φ v⟩
    rw [LinearMap.mkContinuous_apply, hl] at this
    exact this

/-! ### Square integrable vector functions as a Hilbert space -/

abbrev VecL2 (ι : Type) [Fintype ι] (μ : Measure PlaneCoord) : Type :=
  Lp (EuclideanSpace ℝ ι) 2 μ

theorem memℒp_pi' {μ : Measure PlaneCoord} {f : PlaneCoord → ι → ℝ}
    (h : ∀ i, Memℒp (fun y => f y i) 2 μ) : Memℒp f 2 μ := by
  have hm : AEStronglyMeasurable f μ :=
    KernelRange.aesm_pi (f := fun i y => f y i) fun i => (h i).1
  refine Memℒp.of_le (g := fun y => ∑ i, ‖f y i‖)
    (memℒp_finset_sum _ fun i _ => (h i).norm) hm (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖f y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem integrable_mul_L2 {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ} (hf : Memℒp f 2 μ)
    (hg : Memℒp g 2 μ) : Integrable (fun y => f y * g y) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

def toE (v : PlaneCoord → ι → ℝ) (y : PlaneCoord) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm (v y)

theorem memℒp_toE {μ : Measure PlaneCoord} {v : PlaneCoord → ι → ℝ}
    (h : ∀ i, Memℒp (fun y => v y i) 2 μ) : Memℒp (toE v) 2 μ :=
  ContinuousLinearMap.comp_memℒp'
    ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
    (memℒp_pi' h)

def vecLp {μ : Measure PlaneCoord} (v : PlaneCoord → ι → ℝ)
    (h : ∀ i, Memℒp (fun y => v y i) 2 μ) : VecL2 ι μ :=
  (memℒp_toE h).toLp _

theorem inner_toE (a b : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    ⟪toE a y, toE b y⟫ = ∑ i, a y i * b y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪a y i, b y i⟫ = _
  simp [RCLike.inner_apply, mul_comm]

/-- The components of a square integrable vector function. -/
def comp' {μ : Measure PlaneCoord} (u : VecL2 ι μ) (y : PlaneCoord) (i : ι) : ℝ :=
  (u : PlaneCoord → EuclideanSpace ℝ ι) y i

theorem memℒp_comp' {μ : Measure PlaneCoord} (u : VecL2 ι μ) (i : ι) :
    Memℒp (fun y => comp' u y i) 2 μ :=
  ContinuousLinearMap.comp_memℒp' (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (Lp.memℒp u)

theorem inner_vecLp {μ : Measure PlaneCoord} (u : VecL2 ι μ) (v : PlaneCoord → ι → ℝ)
    (h : ∀ i, Memℒp (fun y => v y i) 2 μ) :
    ⟪u, vecLp v h⟫ = ∑ i, ∫ y, comp' u y i * v y i ∂μ := by
  rw [L2.inner_def, ← integral_finset_sum]
  · refine integral_congr_ae ?_
    filter_upwards [(memℒp_toE h).coeFn_toLp] with y hy
    rw [show (vecLp v h : PlaneCoord → EuclideanSpace ℝ ι) y = toE v y from hy]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪comp' u y i, v y i⟫ = _
    simp [RCLike.inner_apply, mul_comm]
  · intro i _
    exact integrable_mul_L2 (memℒp_comp' u i) (h i)

theorem norm_vecLp_sq {μ : Measure PlaneCoord} (v : PlaneCoord → ι → ℝ)
    (h : ∀ i, Memℒp (fun y => v y i) 2 μ) :
    ‖vecLp v h‖ ^ 2 = ∑ i, ∫ y, v y i ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_vecLp]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [(memℒp_toE h).coeFn_toLp] with y hy
  have e : comp' (vecLp v h) y i = v y i := by
    have := congrArg (fun z : EuclideanSpace ℝ ι => z i) hy
    exact this
  rw [e, sq]

theorem norm_vecLp_le {μ : Measure PlaneCoord} (v : PlaneCoord → ι → ℝ)
    (h : ∀ i, Memℒp (fun y => v y i) 2 μ) :
    ‖vecLp v h‖ ≤ ∑ i, (eLpNorm (fun y => v y i) 2 μ).toReal := by
  have key : eLpNorm (toE v) 2 μ ≤ ∑ i, eLpNorm (fun y => v y i) 2 μ := by
    have h1 : eLpNorm (toE v) 2 μ ≤ eLpNorm (fun y => ∑ i, ‖v y i‖) 2 μ := by
      refine eLpNorm_mono_real fun y => ?_
      refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine h1.trans ?_
    have e : (fun y => ∑ i, ‖v y i‖) = ∑ i, fun y => ‖v y i‖ := by
      funext y
      rw [Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (fun i _ => (h i).1.norm) one_le_two).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    exact (eLpNorm_norm _).le
  have fin : ∑ i, eLpNorm (fun y => v y i) 2 μ ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => (h i).2).ne
  rw [vecLp, Lp.norm_toLp, ← ENNReal.toReal_sum fun i _ => (h i).2.ne]
  exact ENNReal.toReal_mono fin key

theorem component_norm_le {μ : Measure PlaneCoord} (u : VecL2 ι μ) (i : ι) :
    (eLpNorm (fun y => comp' u y i) 2 μ).toReal ≤ ‖u‖ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono fun y => ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum
    (f := fun j => ‖(u : PlaneCoord → EuclideanSpace ℝ ι) y j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-! ### The formal adjoint as a first order operator -/

def adj (D : ChartFirstOrder ι) : ChartFirstOrder ι where
  A x d := -(D.A x d)ᵀ
  B x := (D.B x)ᵀ - ∑ d : Fin 2, Matrix.of fun i j => fderiv ℝ (fun y => D.A y d j i) x (planeDir d)

theorem bijective_of_det {M : Matrix ι ι ℝ} (h : M.det ≠ 0) : Function.Bijective M.mulVec := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩

theorem smoothElliptic_adj {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) : (adj D).SmoothEllipticOn U := by
  refine ⟨fun d i j m => ?_, fun i j m => ?_, fun x hx ξ hξ => ?_⟩
  · exact (hD.1 d j i m).neg
  · have e : (fun x => (adj D).B x i j) = fun x =>
        D.B x j i - ∑ d : Fin 2, fderiv ℝ (fun y => D.A y d j i) x (planeDir d) := by
      funext x
      simp only [adj, Matrix.sub_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.of_apply]
    rw [e]
    refine (hD.2.1 j i m).sub (ContDiffOn.sum fun d _ => ?_)
    exact ((hD.1 d j i (m + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply
      contDiffOn_const
  · have e : (adj D).symbol x ξ = -(D.symbol x ξ)ᵀ := by
      ext i j
      simp only [ChartFirstOrder.symbol, adj, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, smul_neg, Finset.sum_neg_distrib]
    have h0 : (D.symbol x ξ).det ≠ 0 :=
      KernelRange.det_ne_zero_of_bijective (hD.2.2 x hx ξ hξ)
    rw [e]
    refine bijective_of_det ?_
    rw [Matrix.det_neg, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0

theorem formalAdjoint_eq {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : tsupport v ⊆ U) : D.formalAdjoint v = (adj D).applySmooth v := by
  funext x a
  by_cases hx : x ∈ tsupport v
  · have hxU := hs hx
    have hA : ∀ d b, DifferentiableAt ℝ (fun y => D.A y d b a) x := fun d b =>
      ((hD.1 d b a 1).differentiableOn le_rfl).differentiableAt (hU.mem_nhds hxU)
    have hvd : DifferentiableAt ℝ v x := ((hv 1).differentiable le_rfl) x
    have hvi : ∀ b, DifferentiableAt ℝ (fun y => v y b) x := fun b =>
      differentiableAt_pi.1 hvd b
    have key : ∀ d : Fin 2, fderiv ℝ (fun y => ∑ b, D.A y d b a * v y b) x (planeDir d) =
        ∑ b, (D.A x d b a * fderiv ℝ v x (planeDir d) b +
          fderiv ℝ (fun y => D.A y d b a) x (planeDir d) * v x b) := by
      intro d
      rw [fderiv_sum (A := fun b y => D.A y d b a * v y b) (u := Finset.univ)
        fun b _ => (hA d b).mul (hvi b)]
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fderiv_mul (hA d b) (hvi b)]
      have e : fderiv ℝ (fun y => v y b) x (planeDir d) = fderiv ℝ v x (planeDir d) b := by
        rw [fderiv_pi (φ := fun b y => v y b) (differentiableAt_pi.1 hvd)]
        rfl
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [e]
      ring
    unfold ChartFirstOrder.formalAdjoint ChartFirstOrder.applySmooth ChartFirstOrder.onJet
    simp only [key, adj, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.of_apply, neg_mul, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j d => fderiv ℝ (fun y => D.A y d j a) x (planeDir d) * v x j)]
    ring
  · have h0 : v =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hx
    have hv0 : v x = 0 := h0.eq_of_nhds
    have hf0 : fderiv ℝ v x = 0 := by
      rw [h0.fderiv_eq]
      exact fderiv_const_apply 0
    have e : ∀ d : Fin 2, fderiv ℝ (fun y => ∑ b, D.A y d b a * v y b) x = 0 := by
      intro d
      have : (fun y => ∑ b, D.A y d b a * v y b) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [h0] with y hy
        simp [hy]
      rw [this.fderiv_eq]
      exact fderiv_const_apply 0
    simp [ChartFirstOrder.formalAdjoint, ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, e,
      hv0, hf0]

/-! ### The Poincaré inequality on a disc -/

theorem poincare {x : PlaneCoord} {r : ℝ} (hr : 0 < r) (w : PlaneCoord → ℝ) (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ closedBall x r) :
    ∫ y, w y ^ 2 ≤ 4 * r ^ 2 * ∫ y, (fderiv ℝ w y (planeDir 0)) ^ 2 := by
  set d : PlaneCoord → ℝ := fun y => fderiv ℝ w y (planeDir 0) with hd
  have dc : Continuous d := (hw.continuous_fderiv le_rfl).clm_apply continuous_const
  have dcs : HasCompactSupport d := by
    refine HasCompactSupport.intro (K := tsupport w) hc fun y hy => ?_
    simp [hd, fderiv_of_not_mem_tsupport ℝ hy]
  set c : PlaneCoord → ℝ := fun y => y 0 - x 0 with hcdef
  have cd : ContDiff ℝ 1 c :=
    ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const
  have cder : ∀ y, fderiv ℝ c y (planeDir 0) = 1 := by
    intro y
    have h1 : HasFDerivAt c (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).sub_const (x 0)
    rw [h1.fderiv]
    simp [planeDir]
  set g : PlaneCoord → ℝ := fun y => w y ^ 2 with hg
  have gd : ContDiff ℝ 1 g := hw.pow 2
  have gder : ∀ y, fderiv ℝ g y (planeDir 0) = 2 * w y * d y := by
    intro y
    have h0 := ((hw.differentiable le_rfl) y).hasFDerivAt
    have h1 := h0.mul h0
    have e : g = fun y => w y * w y := by
      funext z
      simp [hg, sq]
    rw [e, show fderiv ℝ (fun y => w y * w y) y = _ from h1.fderiv]
    simp [hd]
    ring
  have w2c : HasCompactSupport g := by
    refine HasCompactSupport.intro (K := tsupport w) hc fun y hy => ?_
    simp [hg, image_eq_zero_of_nmem_tsupport hy]
  have i1 : Integrable fun y => w y ^ 2 := gd.continuous.integrable_of_hasCompactSupport w2c
  have i2 : Integrable fun y => d y ^ 2 := by
    refine (dc.pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := tsupport d) dcs fun y hy => ?_
    simp [image_eq_zero_of_nmem_tsupport hy]
  have i3 : Integrable fun y => c y * (2 * w y * d y) := by
    refine (cd.continuous.mul ((continuous_const.mul hw.continuous).mul dc))
      |>.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := tsupport w) hc fun y hy => ?_
    simp [image_eq_zero_of_nmem_tsupport hy]
  have ibp : ∫ y, c y * (fderiv ℝ g y (planeDir 0)) = -∫ y, (fderiv ℝ c y (planeDir 0)) * g y := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (cd.differentiable le_rfl) (gd.differentiable le_rfl)
    · simp only [cder, one_mul]
      exact i1
    · simp only [gder]
      exact i3
    · refine (cd.continuous.mul gd.continuous).integrable_of_hasCompactSupport ?_
      exact w2c.mul_left
  simp only [cder, one_mul, gder] at ibp
  have e : ∫ y, w y ^ 2 = -∫ y, c y * (2 * w y * d y) := by
    rw [ibp, neg_neg]
  have le : -∫ y, c y * (2 * w y * d y) ≤ ∫ y, (w y ^ 2 / 2 + 2 * r ^ 2 * d y ^ 2) := by
    rw [← integral_neg]
    refine integral_mono i3.neg ((i1.div_const 2).add (i2.const_mul _)) fun y => ?_
    by_cases hy : y ∈ tsupport w
    · have h1 : |c y| ≤ r := by
        have h2 := hs hy
        rw [mem_closedBall, dist_eq_norm] at h2
        have h3 : ‖(y - x) 0‖ ≤ ‖y - x‖ := by
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun j => ‖(y - x) j‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ 0)
        exact (le_of_eq (by simp [hcdef, Real.norm_eq_abs])).trans (h3.trans h2)
      have h4 : (c y) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have key : w y ^ 2 / 2 + 2 * r ^ 2 * d y ^ 2 - -(c y * (2 * w y * d y)) =
          (w y + 2 * c y * d y) ^ 2 / 2 + 2 * ((r ^ 2 - c y ^ 2) * d y ^ 2) := by ring
      show -(c y * (2 * w y * d y)) ≤ w y ^ 2 / 2 + 2 * r ^ 2 * d y ^ 2
      refine sub_nonneg.1 ?_
      rw [key]
      exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
        (mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.2 h4) (sq_nonneg _)))
    · simp only [Pi.neg_apply, image_eq_zero_of_nmem_tsupport hy, mul_zero, zero_mul, neg_zero]
      positivity
  rw [integral_add (i1.div_const 2) (i2.const_mul _), integral_div, integral_mul_left] at le
  have := e.le.trans le
  linarith

/-! ### Local solvability -/

/-- Test fields on a disc. -/
def testFields (ι : Type) [Fintype ι] (V : Set PlaneCoord) :
    Submodule ℝ (PlaneCoord → ι → ℝ) where
  carrier := {v | (∀ m : ℕ, ContDiff ℝ m v) ∧ HasCompactSupport v ∧ tsupport v ⊆ V}
  add_mem' ha hb := ⟨fun m => (ha.1 m).add (hb.1 m), ha.2.1.add hb.2.1,
    tsupport_add.trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := by
    refine ⟨fun m => contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport]
  smul_mem' c v hv := ⟨fun m => (hv.1 m).const_smul c,
    HasCompactSupport.smul_left (f := fun _ : PlaneCoord => c) hv.2.1,
    (tsupport_smul_subset_right (fun _ : PlaneCoord => c) v).trans hv.2.2⟩

theorem applySmooth_add (D : ChartFirstOrder ι) {v w : PlaneCoord → ι → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
    D.applySmooth (v + w) = D.applySmooth v + D.applySmooth w := by
  funext x
  have h : fderiv ℝ (v + w) x = fderiv ℝ v x + fderiv ℝ w x := fderiv_add (hv x) (hw x)
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply, h,
    ContinuousLinearMap.add_apply, mulVec_add, Finset.sum_add_distrib]
  abel

theorem applySmooth_smul (D : ChartFirstOrder ι) (c : ℝ) {v : PlaneCoord → ι → ℝ}
    (hv : Differentiable ℝ v) : D.applySmooth (c • v) = c • D.applySmooth v := by
  funext x
  have h : fderiv ℝ (c • v) x = c • fderiv ℝ v x := fderiv_const_smul (hv x) c
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.smul_apply, h,
    ContinuousLinearMap.smul_apply, mulVec_smul, smul_add, Finset.smul_sum]

theorem continuous_applySmooth_of_support {D : ChartFirstOrder ι} {U : Set PlaneCoord}
    (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {v : PlaneCoord → ι → ℝ}
    (hv : ∀ m : ℕ, ContDiff ℝ m v) (hs : tsupport v ⊆ U) : Continuous (D.applySmooth v) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have h : ContinuousOn (D.applySmooth v) U :=
      continuousOn_pi.2 fun i => Coefficient.continuousOn_applySmooth D hD hv i
    exact h.continuousAt (hU.mem_nhds hx)
  · have h0 : v =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
    have e : D.applySmooth v =ᶠ[𝓝 x] 0 := by
      filter_upwards [h0.eventuallyEq_nhds] with y hy
      have h1 : v y = 0 := hy.eq_of_nhds
      have h2 : fderiv ℝ v y = 0 := by
        rw [hy.fderiv_eq]
        exact fderiv_const_apply 0
      simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, h1, h2]
    exact continuousAt_const.congr e.symm

theorem support_applySmooth (D : ChartFirstOrder ι) (v : PlaneCoord → ι → ℝ) {x : PlaneCoord}
    (hx : x ∉ tsupport v) : D.applySmooth v x = 0 := by
  have h0 : v =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hx
  have h1 : v x = 0 := h0.eq_of_nhds
  have h2 : fderiv ℝ v x = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply 0
  simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, h1, h2]

set_option maxHeartbeats 1000000 in
/-- **Local solvability** on a small disc. -/
theorem local_solve {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) {x : PlaneCoord} (hx : x ∈ U) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧ closedBall x r ⊆ U ∧ ∀ f : PlaneCoord → ι → ℝ,
      (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball x r))) →
      ∃ u : PlaneCoord → ι → ℝ,
        (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball x r))) ∧
        D.WeakEquation (ball x r) u f ∧
        ∀ i, (eLpNorm (fun y => u y i) 2 (volume.restrict (ball x r))).toReal ≤
          ∑ j, (eLpNorm (fun y => f y j) 2 (volume.restrict (ball x r))).toReal := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  have hKU : closedBall x (R / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨C, hC, hest⟩ := Coefficient.frozenEstimate (adj D) hU (smoothElliptic_adj hU hD)
    (isCompact_closedBall x (R / 2)) hKU
  set r : ℝ := min (min R₀ (R / 2)) (min (1 / 8) (1 / (8 * C + 8))) with hrdef
  have hr : 0 < r := lt_min (lt_min hR₀ (half_pos hR))
    (lt_min (by norm_num) (by positivity))
  have hr0 : r ≤ R₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr2 : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ 1 / (8 * C + 8) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 4 * r ^ 2 * C ≤ 1 / 2 := by
    have h1 : r * (8 * C + 8) ≤ 1 := (le_div_iff₀ (by positivity)).1 hr3
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le, mul_nonneg hr.le hC.le]
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr1).trans hKU
  refine ⟨r, hr, hr0, hrU, fun f hf => ?_⟩
  set μ := volume.restrict (ball x r) with hμ
  set V := ball x r with hVdef
  have hVU : V ⊆ U := ball_subset_closedBall.trans hrU
  have hfin : IsFiniteMeasure μ := by
    constructor
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have mem : ∀ v : testFields ι V, ∀ i, Memℒp (fun y => (v.1) y i) 2 μ := by
    intro v i
    have c : Continuous fun y => v.1 y i := (continuous_apply i).comp (v.2.1 0).continuous
    have cs : HasCompactSupport fun y => v.1 y i := by
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      rw [image_eq_zero_of_nmem_tsupport hy]
      rfl
    exact (c.memℒp_of_hasCompactSupport cs).restrict _
  have hcont : ∀ v : testFields ι V, Continuous ((adj D).applySmooth v.1) := fun v =>
    continuous_applySmooth_of_support hU (smoothElliptic_adj hU hD) v.2.1 (v.2.2.2.trans hVU)
  have memA : ∀ v : testFields ι V, ∀ i, Memℒp (fun y => (adj D).applySmooth v.1 y i) 2 μ := by
    intro v i
    have c : Continuous fun y => (adj D).applySmooth v.1 y i := (continuous_apply i).comp (hcont v)
    have cs : HasCompactSupport fun y => (adj D).applySmooth v.1 y i := by
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      rw [support_applySmooth _ _ hy]
      rfl
    exact (c.memℒp_of_hasCompactSupport cs).restrict _
  have dif : ∀ v : testFields ι V, Differentiable ℝ v.1 := fun v =>
    (v.2.1 1).differentiable le_rfl
  let Φ : testFields ι V →ₗ[ℝ] VecL2 ι μ :=
    { toFun := fun v => vecLp _ (memA v)
      map_add' := fun v w => by
        change (memℒp_toE (memA (v + w))).toLp _ =
          (memℒp_toE (memA v)).toLp _ + (memℒp_toE (memA w)).toLp _
        rw [← Memℒp.toLp_add]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj D).applySmooth (v.1 + w.1)) y =
          toE ((adj D).applySmooth v.1) y + toE ((adj D).applySmooth w.1) y
        unfold toE
        rw [applySmooth_add _ (dif v) (dif w), Pi.add_apply, map_add]
      map_smul' := fun c v => by
        change (memℒp_toE (memA (c • v))).toLp _ = c • (memℒp_toE (memA v)).toLp _
        rw [← Memℒp.toLp_const_smul]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj D).applySmooth (c • v.1)) y = c • toE ((adj D).applySmooth v.1) y
        unfold toE
        rw [applySmooth_smul _ _ (dif v), Pi.smul_apply, _root_.map_smul] }
  set F : VecL2 ι μ := vecLp f hf with hF
  let Λ : testFields ι V →ₗ[ℝ] ℝ :=
    { toFun := fun v => ⟪F, vecLp v.1 (mem v)⟫
      map_add' := fun v w => by
        have e : vecLp (v + w).1 (mem (v + w)) = vecLp v.1 (mem v) + vecLp w.1 (mem w) := by
          unfold vecLp
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (v.1 + w.1) y = toE v.1 y + toE w.1 y
          unfold toE
          rw [Pi.add_apply, map_add]
        change ⟪F, vecLp (v + w).1 (mem (v + w))⟫ =
          ⟪F, vecLp v.1 (mem v)⟫ + ⟪F, vecLp w.1 (mem w)⟫
        rw [e, inner_add_right]
      map_smul' := fun c v => by
        have e : vecLp (c • v).1 (mem (c • v)) = c • vecLp v.1 (mem v) := by
          unfold vecLp
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (c • v.1) y = c • toE v.1 y
          unfold toE
          rw [Pi.smul_apply, _root_.map_smul]
        change ⟪F, vecLp (c • v).1 (mem (c • v))⟫ = c * ⟪F, vecLp v.1 (mem v)⟫
        rw [e, inner_smul_right] }
  have full : ∀ g : PlaneCoord → ℝ, (∀ y ∉ V, g y = 0) → ∫ y, g y ∂μ = ∫ y, g y := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have est : ∀ v : testFields ι V, ‖vecLp v.1 (mem v)‖ ≤ ‖Φ v‖ := by
    intro v
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change _ ≤ ‖vecLp _ (memA v)‖ ^ 2
    rw [norm_vecLp_sq, norm_vecLp_sq]
    have hsupp : tsupport v.1 ⊆ closedBall x r := v.2.2.2.trans ball_subset_closedBall
    have z : ∀ y ∉ V, v.1 y = 0 := fun y hy =>
      image_eq_zero_of_nmem_tsupport fun h => hy (v.2.2.2 h)
    have zA : ∀ y ∉ V, (adj D).applySmooth v.1 y = 0 := fun y hy =>
      support_applySmooth _ _ fun h => hy (v.2.2.2 h)
    have e1 : ∀ i, ∫ y, v.1 y i ^ 2 ∂μ = ∫ y, v.1 y i ^ 2 := fun i =>
      full _ fun y hy => by simp [z y hy]
    have e2 : ∀ i, ∫ y, (adj D).applySmooth v.1 y i ^ 2 ∂μ =
        ∫ y, (adj D).applySmooth v.1 y i ^ 2 := fun i => full _ fun y hy => by simp [zA y hy]
    simp only [e1, e2]
    have ci : ∀ i, ContDiff ℝ 1 fun y => v.1 y i := fun i =>
      (contDiff_apply ℝ ℝ i).comp (v.2.1 1)
    have csi : ∀ i, HasCompactSupport fun y => v.1 y i := by
      intro i
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      rw [image_eq_zero_of_nmem_tsupport hy]
      rfl
    have tsi : ∀ i, tsupport (fun y => v.1 y i) ⊆ closedBall x r := fun i =>
      (closure_mono (show Function.support (fun y => v.1 y i) ⊆ Function.support v.1 from
        fun y hy h0 => hy (by simp [h0]))).trans hsupp
    have ii : ∀ i, Integrable fun y => v.1 y i ^ 2 := by
      intro i
      refine ((ci i).continuous.pow 2).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      simp [image_eq_zero_of_nmem_tsupport hy]
    have iA : ∀ i, Integrable fun y => (adj D).applySmooth v.1 y i ^ 2 := by
      intro i
      refine (((continuous_apply i).comp (hcont v)).pow 2).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      simp [support_applySmooth _ _ hy]
    have ider : ∀ (d : Fin 2) i, Integrable fun y => (fderiv ℝ v.1 y (planeDir d) i) ^ 2 := by
      intro d i
      have c : Continuous fun y => fderiv ℝ v.1 y (planeDir d) i :=
        (continuous_apply i).comp (((v.2.1 1).continuous_fderiv le_rfl).clm_apply
          continuous_const)
      refine (c.pow 2).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (K := tsupport v.1) v.2.2.1 fun y hy => ?_
      simp [fderiv_of_not_mem_tsupport ℝ hy]
    have der : ∀ (i : ι) y, fderiv ℝ (fun y => v.1 y i) y (planeDir 0) =
        fderiv ℝ v.1 y (planeDir 0) i := by
      intro i y
      rw [fderiv_pi (φ := fun b y => v.1 y b) (differentiableAt_pi.1 (dif v y))]
      rfl
    have hP : ∑ i, ∫ y, v.1 y i ^ 2 ≤
        4 * r ^ 2 * ∫ y, Coefficient.gradSq v.1 y := by
      have h1 : ∀ i, ∫ y, v.1 y i ^ 2 ≤ 4 * r ^ 2 * ∫ y, (fderiv ℝ v.1 y (planeDir 0) i) ^ 2 := by
        intro i
        have := poincare hr _ (ci i) (csi i) (tsi i)
        simpa only [der] using this
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.mul_sum, ← integral_finset_sum _ fun i _ => ider 0 i]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ig : Integrable fun y => Coefficient.gradSq v.1 y := by
        unfold Coefficient.gradSq
        refine integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun i _ => ?_
        simpa only [sq_abs] using ider d i
      refine integral_mono (integrable_finset_sum _ fun i _ => ider 0 i) ig fun y => ?_
      unfold Coefficient.gradSq
      simp only [sq_abs]
      exact Finset.single_le_sum (f := fun d : Fin 2 => ∑ i, (fderiv ℝ v.1 y (planeDir d) i) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have hE := hest v.1 v.2.1 (hsupp.trans (closedBall_subset_closedBall hr1))
    have hE' : ∫ y, Coefficient.gradSq v.1 y ≤
        C * ((∑ i, ∫ y, (adj D).applySmooth v.1 y i ^ 2) + ∑ i, ∫ y, v.1 y i ^ 2) := by
      rw [← integral_finset_sum _ fun i _ => iA i, ← integral_finset_sum _ fun i _ => ii i]
      exact hE
    set a := ∑ i, ∫ y, v.1 y i ^ 2 with ha
    set b := ∑ i, ∫ y, (adj D).applySmooth v.1 y i ^ 2 with hb
    have a0 : 0 ≤ a := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have b0 : 0 ≤ b := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : a ≤ 4 * r ^ 2 * (C * (b + a)) :=
      hP.trans (mul_le_mul_of_nonneg_left hE' (by positivity))
    have h3 : 4 * r ^ 2 * (C * (b + a)) ≤ 1 / 2 * (b + a) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsmall (add_nonneg b0 a0)
    linarith
  have hΛ : ∀ v, |Λ v| ≤ ‖F‖ * ‖Φ v‖ := fun v => by
    refine (abs_real_inner_le_norm F (vecLp v.1 (mem v))).trans ?_
    exact mul_le_mul_of_nonneg_left (est v) (norm_nonneg _)
  obtain ⟨u, hu, hrep⟩ := exists_riesz Φ Λ (norm_nonneg F) hΛ
  set uf : PlaneCoord → ι → ℝ := comp' u with huf
  have um : ∀ i, Memℒp (fun y => uf y i) 2 μ := fun i => memℒp_comp' u i
  refine ⟨uf, um, ?_, fun i => ?_⟩
  swap
  · exact (component_norm_le u i).trans (hu.trans (norm_vecLp_le f hf))
  have li : ∀ g : PlaneCoord → ι → ℝ, (∀ i, Memℒp (fun y => g y i) 2 μ) →
      LocallyIntegrableOn g V volume := by
    intro g hg
    have h1 : Memℒp g 2 μ := memℒp_pi' hg
    have h2 : IntegrableOn g V volume := h1.integrable one_le_two
    exact h2.locallyIntegrableOn
  refine ⟨li uf um, li f hf, fun b φ hφ => ?_⟩
  set v : PlaneCoord → ι → ℝ := fun y i => if i = b then φ y else 0 with hv
  have vs : ∀ m : ℕ, ContDiff ℝ m v := by
    intro m
    refine contDiff_pi.2 fun i => ?_
    by_cases h : i = b
    · simp only [hv, if_pos h]
      exact hφ.1 m
    · simp only [hv, if_neg h]
      exact contDiff_const
  have vsupp : tsupport v ⊆ tsupport φ := by
    refine closure_mono fun y hy h0 => hy ?_
    funext i
    simp [hv, h0]
  have vc : HasCompactSupport v := hφ.2.1.of_isClosed_subset (isClosed_tsupport _) vsupp
  set vt : testFields ι V := ⟨v, vs, vc, vsupp.trans hφ.2.2⟩ with hvt
  have eadj : D.adjointTest b φ = (adj D).applySmooth v := by
    have h1 : D.adjointTest b φ = D.formalAdjoint v := by
      unfold ChartFirstOrder.adjointTest
      refine congrArg D.formalAdjoint ?_
      funext y i
      by_cases h : i = b <;> simp [hv, h]
    rw [h1]
    exact formalAdjoint_eq hU hD vs ((vsupp.trans hφ.2.2).trans hVU)
  have h1 : ⟪u, Φ vt⟫ = ∫ y in V, ∑ a, uf y a * D.adjointTest b φ y a := by
    change ⟪u, vecLp _ (memA vt)⟫ = _
    rw [inner_vecLp, eadj, integral_finset_sum]
    intro i _
    exact integrable_mul_L2 (um i) (memA vt i)
  have h2 : Λ vt = ∫ y in V, f y b * φ y := by
    change ⟪F, vecLp v (mem vt)⟫ = _
    rw [inner_vecLp]
    rw [Finset.sum_eq_single b]
    · refine integral_congr_ae ?_
      filter_upwards [(memℒp_toE hf).coeFn_toLp] with y hy
      have e : comp' F y b = f y b := by
        have := congrArg (fun z : EuclideanSpace ℝ ι => z b) hy
        exact this
      rw [e]
      simp [hv]
    · intro i _ hi
      simp [hv, hi]
    · intro h
      exact absurd (Finset.mem_univ b) h
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [← h1, ← h2, hrep vt, sub_self]

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
