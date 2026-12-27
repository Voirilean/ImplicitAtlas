import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Circle
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Fubini

/-!
# The translation invariant operator on the cylinder

For `P f = ∂_s f + (A - κ) f` with `A` symmetric for a constant weight and `κ` outside its
spectrum: `‖f‖ ≤ C ‖P f‖` and `‖∂_s f‖ ≤ C ‖P f‖` in `L²` of one period, for smooth periodic `f`
with compact support in `s` (the cross term is a total `s`-derivative).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Coordinates -/

def pt (t s : ℝ) : PlaneCoord := t • planeDir 0 + s • planeDir 1

theorem pt_zero (t s : ℝ) : pt t s 0 = t := by
  simp [pt, planeDir, EuclideanSpace.single_apply]

theorem pt_one (t s : ℝ) : pt t s 1 = s := by
  simp [pt, planeDir, EuclideanSpace.single_apply]

theorem pt_period (t s : ℝ) : pt (t + 1) s = pt t s + planeDir 0 := by
  unfold pt
  rw [add_smul, one_smul]
  abel

theorem hasDerivAt_pt_left (t s : ℝ) : HasDerivAt (fun t => pt t s) (planeDir 0) t := by
  unfold pt
  simpa using ((hasDerivAt_id t).smul_const (planeDir 0)).add_const (s • planeDir 1)

theorem hasDerivAt_pt_right (t s : ℝ) : HasDerivAt (fun s => pt t s) (planeDir 1) s := by
  unfold pt
  simpa using ((hasDerivAt_id s).smul_const (planeDir 1)).const_add (t • planeDir 0)

theorem continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

theorem continuous_coord (i : Fin 2) : Continuous fun y : PlaneCoord => y i :=
  (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).continuous

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun y : PlaneCoord => y i :=
  (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).contDiff

/-- One period of the whole cylinder. -/
def strip01 : Set PlaneCoord := {y | y 0 ∈ Set.Ico (0:ℝ) 1}

theorem measurableSet_strip01 : MeasurableSet strip01 :=
  (continuous_coord 0).measurable measurableSet_Ico

theorem measurePreserving_pt : MeasurePreserving (fun p : ℝ × ℝ => pt p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => pt p.1 p.2) =
      ⇑XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.planeCoordEquiv.symm := by
    funext p
    rw [XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.planeCoordEquiv_symm_apply]
    rfl
  rw [e]
  exact XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.measurePreserving_planeCoordEquiv_symm

theorem measurableEmbedding_pt : MeasurableEmbedding fun p : ℝ × ℝ => pt p.1 p.2 := by
  refine Continuous.measurableEmbedding continuous_pt fun p q h => ?_
  have h0 := congrArg (fun y : PlaneCoord => y 0) h
  have h1 := congrArg (fun y : PlaneCoord => y 1) h
  simp only [pt_zero, pt_one] at h0 h1
  exact Prod.ext h0 h1

theorem integrable_strip_prod {g : PlaneCoord → ℝ} (hg : IntegrableOn g strip01) :
    Integrable (fun p : ℝ × ℝ => g (pt p.1 p.2)) ((volume.restrict (Ico (0:ℝ) 1)).prod volume) := by
  have h := (measurePreserving_pt.integrableOn_comp_preimage measurableEmbedding_pt).2 hg
  have e : (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' strip01 = Ico (0:ℝ) 1 ×ˢ univ := by
    ext p
    simp [strip01, pt_zero]
  rw [e, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h

theorem integral_strip {g : PlaneCoord → ℝ} (hg : IntegrableOn g strip01) :
    ∫ y in strip01, g y = ∫ s, ∫ t in (0:ℝ)..1, g (pt t s) := by
  have h := measurePreserving_pt.setIntegral_preimage_emb measurableEmbedding_pt g strip01
  have e : (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' strip01 = Ico (0:ℝ) 1 ×ˢ univ := by
    ext p
    simp [strip01, pt_zero]
  rw [← h, e, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod_symm _ (integrable_strip_prod hg)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ico_ae_eq_Ioc]

/-! ### Smooth periodic functions with compact support in `s` -/

structure IsCyl (f : PlaneCoord → ι → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ y, f (y + planeDir 0) = f y
  support : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → f y = 0

theorem integrableOn_strip_of_support {g : PlaneCoord → ℝ} (hg : Continuous g) {R : ℝ}
    (hs : ∀ y : PlaneCoord, R ≤ |y 1| → g y = 0) : IntegrableOn g strip01 := by
  set K : Set PlaneCoord := (fun p : ℝ × ℝ => pt p.1 p.2) '' (Icc (0:ℝ) 1 ×ˢ Icc (-|R|) |R|) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image continuous_pt
  have h1 : IntegrableOn g K := hg.continuousOn.integrableOn_compact hKc
  refine IntegrableOn.of_forall_diff_eq_zero h1 measurableSet_strip01 fun y hy => ?_
  refine hs y ?_
  by_contra h
  push_neg at h
  have hR : |y 1| ≤ |R| := h.le.trans (le_abs_self R)
  refine hy.2 ⟨(y 0, y 1), ⟨⟨hy.1.1, hy.1.2.le⟩, abs_le.1 hR⟩, ?_⟩
  ext i
  fin_cases i
  · exact pt_zero _ _
  · exact pt_one _ _

def D0 (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ := fderiv ℝ f y (planeDir 0)

def D1 (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ := fderiv ℝ f y (planeDir 1)

theorem contDiff_D (f : PlaneCoord → ι → ℝ) (hf : ContDiff ℝ ∞ f) (v : PlaneCoord) :
    ContDiff ℝ ∞ fun y => fderiv ℝ f y v :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_periodic {f : PlaneCoord → ι → ℝ} (hp : ∀ y, f (y + planeDir 0) = f y)
    (y v : PlaneCoord) : fderiv ℝ f (y + planeDir 0) v = fderiv ℝ f y v := by
  have e : (fun z => f (z + planeDir 0)) = f := funext hp
  rw [← fderiv_comp_add_right, e]

theorem fderiv_support {f : PlaneCoord → ι → ℝ} {R : ℝ}
    (hs : ∀ y : PlaneCoord, R ≤ |y 1| → f y = 0) (y v : PlaneCoord) (hy : R + 1 ≤ |y 1|) :
    fderiv ℝ f y v = 0 := by
  have h : f =ᶠ[𝓝 y] fun _ => 0 := by
    have ho : IsOpen {z : PlaneCoord | R < |z 1|} :=
      isOpen_lt continuous_const (continuous_coord 1).abs
    filter_upwards [ho.mem_nhds (show R < |y 1| by linarith)] with z hz
    exact hs z (le_of_lt hz)
  rw [h.fderiv_eq]
  simp

theorem IsCyl.deriv {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) (v : PlaneCoord) :
    IsCyl fun y => fderiv ℝ f y v := by
  obtain ⟨R, hR⟩ := hf.support
  exact ⟨contDiff_D f hf.smooth v, fun y => fderiv_periodic hf.periodic y v,
    R + 1, fun y hy => fderiv_support hR y v hy⟩

theorem IsCyl.slice {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) (s : ℝ) :
    ContDiff ℝ ∞ (fun t => f (pt t s)) ∧ Function.Periodic (fun t => f (pt t s)) 1 := by
  refine ⟨hf.smooth.comp ?_, fun t => ?_⟩
  · unfold pt
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  · show f (pt (t + 1) s) = f (pt t s)
    rw [pt_period, hf.periodic]

theorem hasDerivAt_slice {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (t s : ℝ) :
    HasDerivAt (fun t => f (pt t s)) (D0 f (pt t s)) t :=
  ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_pt_left t s)

theorem hasDerivAt_slice_s {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (t s : ℝ) :
    HasDerivAt (fun s => f (pt t s)) (D1 f (pt t s)) s :=
  ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
    (hasDerivAt_pt_right t s)

theorem deriv_slice {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun t => f (pt t s)) = fun t => D0 f (pt t s) :=
  funext fun t => (hasDerivAt_slice hf t s).deriv

theorem D_comm {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (y v w : PlaneCoord) :
    fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
  have h2 : ContDiffAt ℝ 2 f y := (contDiff_infty.1 hf 2).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((h2.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl)
  have e : ∀ u u' : PlaneCoord, fderiv ℝ (fun z => fderiv ℝ f z u) y u' =
      fderiv ℝ (fderiv ℝ f) y u' u := by
    intro u u'
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  rw [e, e]
  exact (h2.isSymmSndFDerivAt (by simp)).eq w v

/-! ### The operator -/

variable (L : EndLimit ι) (κ : ℝ)

/-- `(A - κ) f`, the angular part. -/
def Bop (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ :=
  (L.a₁ (y 0))⁻¹ *ᵥ (L.a₀ (y 0) *ᵥ D0 f y + L.b (y 0) *ᵥ f y) - κ • f y

/-- `∂_s f + (A - κ) f`. -/
def Pop (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ := D1 f y + Bop L κ f y

theorem slice_Bop {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    opVal L (fun t => f (pt t s)) (_root_.deriv fun t => f (pt t s)) t - κ • f (pt t s) =
      Bop L κ f (pt t s) := by
  rw [deriv_slice hf]
  simp only [opVal, Bop, pt_zero]

theorem contDiff_mulVec {m : PlaneCoord → Matrix ι ι ℝ} {v : PlaneCoord → ι → ℝ}
    (hm : ∀ i j, ContDiff ℝ ∞ fun y => m y i j) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun y => m y *ᵥ v y :=
  contDiff_pi.2 fun i => ContDiff.sum fun j _ => (hm i j).mul (contDiff_pi.1 hv j)

theorem contDiff_coeff {m : ℝ → Matrix ι ι ℝ} (hm : IsPeriodicSmoothMatrix m) (i j : ι) :
    ContDiff ℝ ∞ fun y : PlaneCoord => m (y 0) i j := (hm.2 i j).comp (contDiff_coord 0)

theorem contDiff_coeff_inv (h : ∀ t, (L.a₁ t).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ fun y : PlaneCoord => (L.a₁ (y 0))⁻¹ i j := by
  have := contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
    (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h t) i j
  exact (contDiffOn_univ.1 this).comp (contDiff_coord 0)

theorem IsCyl.Bop (h : ∀ t, (L.a₁ t).det ≠ 0) {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) :
    IsCyl (Bop L κ f) := by
  obtain ⟨R, hR⟩ := hf.support
  refine ⟨?_, fun y => ?_, R + 1, fun y hy => ?_⟩
  · exact (contDiff_mulVec (contDiff_coeff_inv L h)
      ((contDiff_mulVec (contDiff_coeff L.smooth_a₀) (contDiff_D f hf.smooth _)).add
        (contDiff_mulVec (contDiff_coeff L.smooth_b) hf.smooth))).sub (hf.smooth.const_smul κ)
  · have e0 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    simp only [KernelRange.Bop, D0, e0, L.smooth_a₁.1 (y 0), L.smooth_a₀.1 (y 0),
      L.smooth_b.1 (y 0), fderiv_periodic hf.periodic, hf.periodic]
  · simp only [KernelRange.Bop, D0]
    rw [fderiv_support hR y _ hy, hR y (by linarith)]
    simp

/-- `∂_s` commutes with the angular part. -/
theorem D1_Bop (h : ∀ t, (L.a₁ t).det ≠ 0) {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) (t s : ℝ) :
    D1 (Bop L κ f) (pt t s) = Bop L κ (D1 f) (pt t s) := by
  have h1 := hasDerivAt_slice_s (hf.Bop L κ h).smooth t s
  have h2 : HasDerivAt (fun s => Bop L κ f (pt t s)) (Bop L κ (D1 f) (pt t s)) s := by
    have e : (fun s => Bop L κ f (pt t s)) = fun s => (L.a₁ t)⁻¹ *ᵥ
        (L.a₀ t *ᵥ D0 f (pt t s) + L.b t *ᵥ f (pt t s)) - κ • f (pt t s) := by
      funext s
      simp only [KernelRange.Bop, pt_zero]
    rw [e]
    have hD : HasDerivAt (fun s => D0 f (pt t s)) (D0 (D1 f) (pt t s)) s := by
      have := hasDerivAt_slice_s (contDiff_D f hf.smooth (planeDir 0)) t s
      have c : D1 (D0 f) (pt t s) = D0 (D1 f) (pt t s) := D_comm hf.smooth _ _ _
      rw [← c]
      exact this
    have hF := hasDerivAt_slice_s hf.smooth t s
    have lin : ∀ (M : Matrix ι ι ℝ) (g : ℝ → ι → ℝ) (g' : ι → ℝ), HasDerivAt g g' s →
        HasDerivAt (fun s => M *ᵥ g s) (M *ᵥ g') s := fun M g g' hg =>
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).hasFDerivAt.comp_hasDerivAt s hg
    have key := (lin (L.a₁ t)⁻¹ _ _ ((lin (L.a₀ t) _ _ hD).add (lin (L.b t) _ _ hF))).sub
      (hF.const_smul κ)
    simpa only [KernelRange.Bop, pt_zero] using key
  exact h1.unique h2

theorem cont_dot {X : Type*} [TopologicalSpace X] {v w : X → ι → ℝ} (hv : Continuous v)
    (hw : Continuous w) : Continuous fun x => v x ⬝ᵥ w x :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hv).mul
    ((continuous_apply i).comp hw)

theorem cont_const_mulVec {X : Type*} [TopologicalSpace X] (M : Matrix ι ι ℝ) {v : X → ι → ℝ}
    (hv : Continuous v) : Continuous fun x => M *ᵥ v x :=
  cont_mulVec (fun _ _ => continuous_const) hv

/-- The symmetry of `A` for a constant weight on smooth periodic functions. -/
def IsSymmetricFor (Mm : Matrix ι ι ℝ) : Prop :=
  ∀ v w : ℝ → ι → ℝ, ContDiff ℝ ∞ v → Function.Periodic v 1 → ContDiff ℝ ∞ w →
    Function.Periodic w 1 →
    ∫ t in (0:ℝ)..1, (Mm *ᵥ opVal L v (_root_.deriv v) t) ⬝ᵥ w t =
      ∫ t in (0:ℝ)..1, (Mm *ᵥ v t) ⬝ᵥ opVal L w (_root_.deriv w) t

theorem symm_dot {Mm : Matrix ι ι ℝ} (hM : Mmᵀ = Mm) (x y : ι → ℝ) :
    (Mm *ᵥ x) ⬝ᵥ y = (Mm *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm (Mm *ᵥ y), dotProduct_mulVec, ← mulVec_transpose, hM]

set_option maxHeartbeats 1000000 in
/-- The smooth estimate on the cylinder. -/
theorem smooth_cylinder (h : ∀ t, (L.a₁ t).det ≠ 0) {Mm : Matrix ι ι ℝ} (hM : Mmᵀ = Mm)
    (hlow : ∀ x : ι → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ (Mm *ᵥ x)) (hsym : IsSymmetricFor L Mm)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v : ℝ → ι → ℝ, ContDiff ℝ ∞ v → Function.Periodic v 1 →
      ∫ t in (0:ℝ)..1, ‖v t‖ ^ 2 ≤
        C * ∫ t in (0:ℝ)..1, ‖opVal L v (_root_.deriv v) t - κ • v t‖ ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ, IsCyl f →
      (∫ y in strip01, ‖f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2) ∧
      (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2) := by
  set Bm : ℝ := Fintype.card ι * mnorm Mm * Fintype.card ι with hBm
  have hBm0 : 0 ≤ Bm := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mnorm_nonneg _))
    (Nat.cast_nonneg _)
  have hup : ∀ x : ι → ℝ, x ⬝ᵥ (Mm *ᵥ x) ≤ Bm * ‖x‖ ^ 2 := by
    intro x
    have h1 : ∀ i, x i * (Mm *ᵥ x) i ≤ ‖x‖ * (mnorm Mm * ‖x‖) := fun i => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      · have := (norm_le_pi_norm (Mm *ᵥ x) i).trans (norm_mulVec_le Mm x)
        rwa [Real.norm_eq_abs] at this
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hBm]
    rcases isEmpty_or_nonempty ι with hi | hi
    · simp [Fintype.card_eq_zero]
    · have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      have h2 : 0 ≤ (Fintype.card ι : ℝ) * (mnorm Mm * ‖x‖ ^ 2) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mnorm_nonneg _) (sq_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left this h2]
  refine ⟨(C + 1) * Bm, mul_nonneg (by linarith) hBm0, fun f hf => ?_⟩
  obtain ⟨R, hR⟩ := hf.support
  have hB := hf.Bop L κ h
  have hD := hf.deriv (planeDir 1)
  obtain ⟨RB, hRB⟩ := hB.support
  obtain ⟨RD, hRD⟩ := hD.support
  set R' : ℝ := max R (max RB RD) with hR'
  have z : ∀ y : PlaneCoord, R' ≤ |y 1| → f y = 0 ∧ Bop L κ f y = 0 ∧ D1 f y = 0 :=
    fun y hy => ⟨hR y ((le_max_left _ _).trans hy),
      hRB y ((le_max_left _ _).trans ((le_max_right _ _).trans hy)),
      hRD y ((le_max_right _ _).trans ((le_max_right _ _).trans hy))⟩
  have cf : Continuous f := hf.smooth.continuous
  have cB : Continuous (Bop L κ f) := hB.smooth.continuous
  have cD : Continuous (D1 f) := hD.smooth.continuous
  have cP : Continuous (Pop L κ f) := cD.add cB
  have int : ∀ g : PlaneCoord → ℝ, Continuous g → (∀ y : PlaneCoord, R' ≤ |y 1| → g y = 0) →
      IntegrableOn g strip01 := fun g hg hz => integrableOn_strip_of_support hg hz
  set N : (PlaneCoord → ι → ℝ) → PlaneCoord → ℝ := fun g y => g y ⬝ᵥ (Mm *ᵥ g y) with hN
  have cN : ∀ g, Continuous g → Continuous (N g) := fun g hg =>
    cont_dot hg (cont_const_mulVec _ hg)
  have iB : IntegrableOn (N (Bop L κ f)) strip01 :=
    int _ (cN _ cB) fun y hy => by simp [hN, (z y hy).2.1]
  have iD : IntegrableOn (N (D1 f)) strip01 :=
    int _ (cN _ cD) fun y hy => by simp [hN, (z y hy).2.2]
  set X : PlaneCoord → ℝ := fun y => (Mm *ᵥ D1 f y) ⬝ᵥ Bop L κ f y with hX
  have cX : Continuous X := cont_dot (cont_const_mulVec _ cD) cB
  have iX : IntegrableOn X strip01 := int _ cX fun y hy => by simp [hX, (z y hy).2.1]
  have sq : ∀ g : PlaneCoord → ι → ℝ, Continuous g →
      (∀ y : PlaneCoord, R' ≤ |y 1| → g y = 0) → IntegrableOn (fun y => ‖g y‖ ^ 2) strip01 :=
    fun g hg hz => int _ (hg.norm.pow 2) fun y hy => by simp [hz y hy]
  have iP : IntegrableOn (fun y => ‖Pop L κ f y‖ ^ 2) strip01 :=
    sq _ cP fun y hy => by simp [Pop, (z y hy).2.1, (z y hy).2.2]
  have iNP : IntegrableOn (N (Pop L κ f)) strip01 :=
    int _ (cN _ cP) fun y hy => by simp [hN, Pop, (z y hy).2.1, (z y hy).2.2]
  -- the cross term
  set Φ : PlaneCoord → ℝ := fun y => (Mm *ᵥ f y) ⬝ᵥ Bop L κ f y with hΦ
  have sΦ : ∀ t s, HasDerivAt (fun s => Φ (pt t s))
      ((Mm *ᵥ D1 f (pt t s)) ⬝ᵥ Bop L κ f (pt t s) +
        (Mm *ᵥ f (pt t s)) ⬝ᵥ Bop L κ (D1 f) (pt t s)) s := by
    intro t s
    have d1 := hasDerivAt_slice_s hf.smooth t s
    have d2 : HasDerivAt (fun s => Bop L κ f (pt t s)) (Bop L κ (D1 f) (pt t s)) s := by
      rw [← D1_Bop L κ h hf]
      exact hasDerivAt_slice_s hB.smooth t s
    have d3 : HasDerivAt (fun s => Mm *ᵥ f (pt t s)) (Mm *ᵥ D1 f (pt t s)) s :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Mm)).hasFDerivAt.comp_hasDerivAt s d1
    have := HasDerivAt.sum (u := Finset.univ)
      (A := fun i s => (Mm *ᵥ f (pt t s)) i * Bop L κ f (pt t s) i)
      fun i _ => (hasDerivAt_pi.1 d3 i).mul (hasDerivAt_pi.1 d2 i)
    rw [Finset.sum_add_distrib] at this
    exact this
  set Φ' : PlaneCoord → ℝ := fun y => (Mm *ᵥ D1 f y) ⬝ᵥ Bop L κ f y +
    (Mm *ᵥ f y) ⬝ᵥ Bop L κ (D1 f) y with hΦ'
  have cBD : Continuous (Bop L κ (D1 f)) := (hD.Bop L κ h).smooth.continuous
  have cΦ' : Continuous Φ' := cX.add (cont_dot (cont_const_mulVec _ cf) cBD)
  obtain ⟨RE, hRE⟩ := (hD.Bop L κ h).support
  have iΦ' : IntegrableOn Φ' strip01 :=
    integrableOn_strip_of_support cΦ' (R := max R' RE) fun y hy => by
      have a := z y ((le_max_left _ _).trans hy)
      simp [hΦ', a.1, a.2.1, hRE y ((le_max_right _ _).trans hy)]
  have hzero : ∫ y in strip01, Φ' y = 0 := by
    rw [integral_strip iΦ']
    have hsw : (∫ s, ∫ t in (0:ℝ)..1, Φ' (pt t s)) = ∫ t in (0:ℝ)..1, ∫ s, Φ' (pt t s) := by
      have hi := integrable_strip_prod iΦ'
      have := (integral_integral_swap (f := fun t s => Φ' (pt t s)) hi).symm
      simp only [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1))]
      exact this
    rw [hsw]
    have inner0 : ∀ t : ℝ, (∫ s, Φ' (pt t s)) = 0 := by
      intro t
      have hz : ∀ s : ℝ, |R'| + 1 ≤ |s| → Φ (pt t s) = 0 := fun s hs => by
        have a := z (pt t s) (by rw [pt_one]; exact (le_abs_self R').trans (by linarith))
        simp [hΦ, a.1]
      have hz' : ∀ s : ℝ, s ∉ Ioc (-(|R'| + |RE| + 2)) (|R'| + |RE| + 2) → Φ' (pt t s) = 0 := by
        intro s hs
        have h2 : |R'| + |RE| + 2 ≤ |s| := by
          by_contra hh
          push_neg at hh
          have := abs_lt.1 hh
          exact hs ⟨this.1, this.2.le⟩
        have a := z (pt t s) (by
          rw [pt_one]
          exact (le_abs_self R').trans (by linarith [abs_nonneg RE]))
        have b := hRE (pt t s) (by
          rw [pt_one]
          exact (le_abs_self RE).trans (by linarith [abs_nonneg R']))
        simp [hΦ', a.1, a.2.1, b]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz',
        ← intervalIntegral.integral_of_le (by linarith [abs_nonneg R', abs_nonneg RE]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Φ (pt t s))
          (fun s _ => sΦ t s)
          ((cΦ'.comp (continuous_pt.comp (continuous_const.prod_mk continuous_id))).intervalIntegrable _ _)]
      have e1 := hz (|R'| + |RE| + 2) (by
        linarith [le_abs_self (|R'| + |RE| + 2), abs_nonneg RE])
      have e2 := hz (-(|R'| + |RE| + 2)) (by
        rw [abs_neg]
        linarith [le_abs_self (|R'| + |RE| + 2), abs_nonneg RE])
      rw [e1, e2, sub_zero]
    simp [inner0]
  have hslice : ∀ s : ℝ, (∫ t in (0:ℝ)..1, Φ' (pt t s)) = 2 * ∫ t in (0:ℝ)..1, X (pt t s) := by
    intro s
    have v := hf.slice s
    have w := hD.slice s
    have cps : Continuous fun t : ℝ => pt t s :=
      continuous_pt.comp (continuous_id.prod_mk continuous_const)
    have i1 : IntervalIntegrable (fun t => X (pt t s)) volume 0 1 :=
      (cX.comp cps).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (Mm *ᵥ f (pt t s)) ⬝ᵥ Bop L κ (D1 f) (pt t s))
        volume 0 1 :=
      ((cont_dot (cont_const_mulVec _ cf) cBD).comp cps).intervalIntegrable _ _
    have key : (∫ t in (0:ℝ)..1, (Mm *ᵥ f (pt t s)) ⬝ᵥ Bop L κ (D1 f) (pt t s)) =
        ∫ t in (0:ℝ)..1, X (pt t s) := by
      set v' : ℝ → ι → ℝ := fun t => f (pt t s) with hv'
      set w' : ℝ → ι → ℝ := fun t => D1 f (pt t s) with hw'
      have c1 : Continuous fun t => opVal L v' (_root_.deriv v') t :=
        cont_opVal L h v.1.continuous (contDiff_deriv_top v.1)
      have c2 : Continuous fun t => opVal L w' (_root_.deriv w') t :=
        cont_opVal L h w.1.continuous (contDiff_deriv_top w.1)
      have j1 : IntervalIntegrable (fun t => (Mm *ᵥ opVal L v' (_root_.deriv v') t) ⬝ᵥ w' t)
          volume 0 1 :=
        (cont_dot (cont_const_mulVec _ c1) w.1.continuous).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun t => (Mm *ᵥ v' t) ⬝ᵥ opVal L w' (_root_.deriv w') t)
          volume 0 1 :=
        (cont_dot (cont_const_mulVec _ v.1.continuous) c2).intervalIntegrable _ _
      have j3 : IntervalIntegrable (fun t => (Mm *ᵥ v' t) ⬝ᵥ (κ • w' t)) volume 0 1 :=
        (cont_dot (cont_const_mulVec _ v.1.continuous)
          (w.1.continuous.const_smul κ)).intervalIntegrable _ _
      have eL : (fun t => (Mm *ᵥ f (pt t s)) ⬝ᵥ Bop L κ (D1 f) (pt t s)) =
          fun t => (Mm *ᵥ v' t) ⬝ᵥ opVal L w' (_root_.deriv w') t -
            (Mm *ᵥ v' t) ⬝ᵥ (κ • w' t) := by
        funext t
        rw [← dotProduct_sub]
        exact congrArg (fun x => (Mm *ᵥ v' t) ⬝ᵥ x) (slice_Bop L κ (f := D1 f) hD.smooth s t).symm
      have eR : (fun t => X (pt t s)) =
          fun t => (Mm *ᵥ opVal L v' (_root_.deriv v') t) ⬝ᵥ w' t -
            (Mm *ᵥ v' t) ⬝ᵥ (κ • w' t) := by
        funext t
        have a : (Mm *ᵥ D1 f (pt t s)) ⬝ᵥ Bop L κ f (pt t s) =
            (Mm *ᵥ Bop L κ f (pt t s)) ⬝ᵥ w' t := symm_dot hM _ _
        show (Mm *ᵥ D1 f (pt t s)) ⬝ᵥ Bop L κ f (pt t s) = _
        have e2 : Bop L κ f (pt t s) = opVal L v' (_root_.deriv v') t - κ • v' t :=
          (slice_Bop L κ hf.smooth s t).symm
        rw [a, e2, mulVec_sub, sub_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul]
      have hs : (∫ t in (0:ℝ)..1, (Mm *ᵥ opVal L v' (_root_.deriv v') t) ⬝ᵥ w' t) =
          ∫ t in (0:ℝ)..1, (Mm *ᵥ v' t) ⬝ᵥ opVal L w' (_root_.deriv w') t :=
        hsym v' w' v.1 v.2 w.1 w.2
      rw [eL, eR, intervalIntegral.integral_sub j2 j3, intervalIntegral.integral_sub j1 j3, hs]
    have esum : (fun t => Φ' (pt t s)) = fun t =>
        X (pt t s) + (Mm *ᵥ f (pt t s)) ⬝ᵥ Bop L κ (D1 f) (pt t s) := rfl
    rw [esum, intervalIntegral.integral_add i1 i2, key]
    ring
  have hXz : ∫ y in strip01, X y = 0 := by
    have h2 : ∫ y in strip01, Φ' y = 2 * ∫ y in strip01, X y := by
      rw [integral_strip iΦ', integral_strip iX, ← integral_mul_left]
      exact integral_congr_ae (Eventually.of_forall hslice)
    linarith
  have hsum : (∫ y in strip01, N (Pop L κ f) y) =
      (∫ y in strip01, N (D1 f) y) + ∫ y in strip01, N (Bop L κ f) y := by
    have e : N (Pop L κ f) = fun y => N (D1 f) y + N (Bop L κ f) y + 2 * X y := by
      funext y
      have a : D1 f y ⬝ᵥ (Mm *ᵥ Bop L κ f y) = X y := by
        rw [dotProduct_comm]
        exact (symm_dot hM _ _).symm ▸ rfl
      have b : Bop L κ f y ⬝ᵥ (Mm *ᵥ D1 f y) = X y := by
        rw [dotProduct_comm]
      simp only [hN, Pop, mulVec_add, add_dotProduct, dotProduct_add, a, b]
      ring
    have i12 : Integrable (fun y => N (D1 f) y + N (Bop L κ f) y) (volume.restrict strip01) :=
      iD.add iB
    have i3 : Integrable (fun y => 2 * X y) (volume.restrict strip01) := Integrable.const_mul iX 2
    rw [e, integral_add i12 i3, integral_add iD iB, integral_mul_left, hXz, mul_zero, add_zero]
  have hPle : (∫ y in strip01, N (Pop L κ f) y) ≤ Bm * ∫ y in strip01, ‖Pop L κ f y‖ ^ 2 := by
    rw [← integral_mul_left]
    exact integral_mono iNP (Integrable.const_mul iP Bm) fun y => hup _
  have low : ∀ g : PlaneCoord → ι → ℝ, ∀ y, ‖g y‖ ^ 2 ≤ N g y := fun g y =>
    (sq_norm_le_dot _).trans (hlow _)
  have hN0 : ∀ g : PlaneCoord → ι → ℝ, 0 ≤ ∫ y in strip01, N g y := fun g =>
    integral_nonneg fun y => (sq_nonneg _).trans (low g y)
  have hP0 : 0 ≤ ∫ y in strip01, ‖Pop L κ f y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD1 : (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤ Bm * ∫ y in strip01, ‖Pop L κ f y‖ ^ 2 := by
    have a := integral_mono (sq _ cD fun y hy => (z y hy).2.2) iD (low (D1 f))
    linarith [hN0 (Bop L κ f)]
  have hF : (∫ y in strip01, ‖f y‖ ^ 2) ≤ C * (Bm * ∫ y in strip01, ‖Pop L κ f y‖ ^ 2) := by
    have iF := sq _ cf fun y hy => (z y hy).1
    have iBs := sq _ cB fun y hy => (z y hy).2.1
    have s1 : (∫ y in strip01, ‖f y‖ ^ 2) ≤ C * ∫ y in strip01, ‖Bop L κ f y‖ ^ 2 := by
      rw [integral_strip iF, integral_strip iBs, ← integral_mul_left]
      have j1 : Integrable (fun s => ∫ t in (0:ℝ)..1, ‖f (pt t s)‖ ^ 2) := by
        refine ((integrable_strip_prod iF).integral_prod_right).congr
          (Eventually.of_forall fun s => ?_)
        simp only
        rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ico_ae_eq_Ioc]
      have j2 : Integrable (fun s => ∫ t in (0:ℝ)..1, ‖Bop L κ f (pt t s)‖ ^ 2) := by
        refine ((integrable_strip_prod iBs).integral_prod_right).congr
          (Eventually.of_forall fun s => ?_)
        simp only
        rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ico_ae_eq_Ioc]
      refine integral_mono j1 (j2.const_mul C) fun s => ?_
      have v := hf.slice s
      refine (hC _ v.1 v.2).trans_eq ?_
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [slice_Bop L κ hf.smooth]
    have s2 := integral_mono iBs iB (low (Bop L κ f))
    have s3 : (∫ y in strip01, N (Bop L κ f) y) ≤ Bm * ∫ y in strip01, ‖Pop L κ f y‖ ^ 2 := by
      linarith [hN0 (D1 f)]
    exact s1.trans (mul_le_mul_of_nonneg_left (s2.trans s3) hC0)
  have hBP : 0 ≤ Bm * ∫ y in strip01, ‖Pop L κ f y‖ ^ 2 := mul_nonneg hBm0 hP0
  constructor
  · rw [mul_assoc]
    exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) hBP)
  · rw [mul_assoc]
    refine hD1.trans ?_
    nlinarith

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
