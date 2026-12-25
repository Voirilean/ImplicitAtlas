import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Kernel
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic

/-!
# The local right inverse of `∇^{0,1}` near a point of a chart

Near a point `c` the operator is conjugated by a frame `P` with `J P = P J(c)` to the constant
coefficient operator `½(∂₀ + J(c) ∂₁)` plus a term of order zero.  The constant coefficient operator
is solved by the Cauchy kernel; the interior estimate gives the gain of one derivative.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (hasChartWeakJet_congr_fun)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
  (norm_zero_le)
open MeasureTheory Set Metric Filter Matrix
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sobolev_two : IsSobolevExponent 2 := by
  constructor <;> norm_num

theorem isChartSobolev_congr {U : Set PlaneCoord} {k : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 g :=
  let ⟨G, hG⟩ := hf
  ⟨G, hasChartWeakJet_congr_fun h G hG⟩

theorem isCompact_closure_ball (z : PlaneCoord) (s : ℝ) : IsCompact (closure (ball z s)) :=
  (isCompact_closedBall z s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

theorem relCompact_ball (c : PlaneCoord) {s t : ℝ} (h : s < t) :
    IsChartRelCompact (ball c s) (ball c t) :=
  ⟨isCompact_closure_ball _ _, closure_ball_subset_closedBall.trans (closedBall_subset_ball h)⟩

theorem integrable_vec {μ : Measure PlaneCoord} {f : PlaneCoord → ι → ℝ}
    (h : ∀ i, Integrable (fun y => f y i) μ) : Integrable f μ := by
  have e : f = fun y => ∑ i, f y i • (Pi.single i 1 : ι → ℝ) := by
    funext y j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact integrable_finset_sum _ fun i _ => (h i).smul_const _

/-! ### The constant coefficient model -/

/-- The operator `½(∂₀ + J₀ ∂₁)`. -/
def model (J0 : Matrix ι ι ℝ) : ChartFirstOrder ι where
  A _ d := (1 / 2 : ℝ) • (if d = 0 then 1 else J0)
  B _ := 0

theorem model_smoothElliptic (J0 : Matrix ι ι ℝ) (hJ : J0 * J0 = -1) (U : Set PlaneCoord) :
    (model J0).SmoothEllipticOn U :=
  ⟨fun _ _ _ _ => contDiffOn_const, fun _ _ _ => contDiffOn_const,
    fun _ _ ξ hξ => symbol_bijective_of_sq J0 hJ ξ hξ⟩

/-- The solution of the model equation given by the Cauchy kernel. -/
def solve (J0 : Matrix ι ι ℝ) (g : PlaneCoord → ι → ℝ) : PlaneCoord → ι → ℝ := fun y i =>
  Real.pi⁻¹ * (solT 0 (fun z => g z i) y - ∑ j, J0 i j * solT 1 (fun z => g z j) y)

theorem model_adjoint (J0 : Matrix ι ι ℝ) (b : ι) {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : PlaneCoord) (a : ι) :
    (model J0).adjointTest b φ x a =
      -((1 / 2) * (if b = a then 1 else 0) * fderiv ℝ φ x (planeDir 0) +
        (1 / 2) * J0 b a * fderiv ℝ φ x (planeDir 1)) := by
  have had : (model J0).adjointTest b φ =
      (model J0).formalAdjoint (fun y => Pi.single b (φ y)) := by
    unfold ChartFirstOrder.adjointTest
    refine congrArg (model J0).formalAdjoint ?_
    funext y i
    rw [Pi.single_apply]
    split_ifs <;> rfl
  have hd : ∀ d : Fin 2,
      (fun y => ∑ b', (model J0).A y d b' a * (Pi.single b (φ y) : ι → ℝ) b') =
        fun y => ((1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else J0)) b a * φ y := by
    intro d
    funext y
    rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same]; rfl
    · intro c _ hc
      rw [Pi.single_eq_of_ne hc, mul_zero]
    · exact fun h => absurd (Finset.mem_univ b) h
  have hf : ∀ (r : ℝ) (v : PlaneCoord),
      fderiv ℝ (fun y => r * φ y) x v = r * fderiv ℝ φ x v := by
    intro r v
    rw [fderiv_const_mul (hφ.differentiable le_rfl x)]
    rfl
  have h0 : (∑ b', (model J0).B x b' a * (Pi.single b (φ x) : ι → ℝ) b') = 0 :=
    Finset.sum_eq_zero fun _ _ => zero_mul _
  rw [had]
  unfold ChartFirstOrder.formalAdjoint
  rw [h0, zero_sub, Fin.sum_univ_two, hd 0, hd 1, hf, hf]
  simp only [Matrix.smul_apply, smul_eq_mul, if_pos, Matrix.one_apply]
  norm_num

/-- The test pairing of a section with the model adjoint. -/
theorem model_pairing (J0 : Matrix ι ι ℝ) (b : ι) {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : PlaneCoord) (u : ι → ℝ) :
    (∑ a, u a * (model J0).adjointTest b φ x a) =
      -(1 / 2) * (u b * fderiv ℝ φ x (planeDir 0) +
        (∑ a, J0 b a * u a) * fderiv ℝ φ x (planeDir 1)) := by
  have h : ∀ a, u a * (model J0).adjointTest b φ x a =
      -(1 / 2) * ((if b = a then u a * fderiv ℝ φ x (planeDir 0) else 0) +
        J0 b a * u a * fderiv ℝ φ x (planeDir 1)) := by
    intro a
    rw [model_adjoint J0 b hφ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ b), Finset.sum_mul]

theorem solve_weak (J0 : Matrix ι ι ℝ) (hJ : J0 * J0 = -1) {g : PlaneCoord → ι → ℝ}
    (hg : ∀ i, Integrable fun z => g z i) {c : PlaneCoord} {ρ ρ' : ℝ}
    (hs : ∀ z ∉ closedBall c ρ, g z = 0)
    (hsol : ∀ i, IntegrableOn (fun y => solve J0 g y i) (ball c ρ') volume) :
    (model J0).WeakEquation (ball c ρ') (solve J0 g) g := by
  have hu : IntegrableOn (solve J0 g) (ball c ρ') volume := integrable_vec hsol
  refine ⟨hu.locallyIntegrableOn,
    (integrable_vec hg).locallyIntegrable.locallyIntegrableOn _, fun b φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hgs : ∀ j, ∀ y ∉ closedBall c ρ, g y j = 0 := fun j y hy => by rw [hs y hy]; rfl
  have hdc : ∀ v : PlaneCoord, Continuous (fun z => fderiv ℝ φ z v) ∧
      HasCompactSupport (fun z => fderiv ℝ φ z v) := fun v =>
    ⟨(hφ1.continuous_fderiv le_rfl).clm_apply continuous_const, hφ.2.1.fderiv_apply (𝕜 := ℝ) v⟩
  have I : ∀ (j : Fin 2) (a : ι) (v : PlaneCoord),
      Integrable fun x => solT j (fun z => g z a) x * fderiv ℝ φ x v := fun j a v =>
    (solT_pair j (hg a) (hgs a) (hdc v).1 (hdc v).2).1
  have W := fun a : ι => solT_weak (hg a) (hgs a) hφ1 hφ.2.1
  -- the combination `J₀ u`
  have hJu : ∀ x, (∑ a, J0 b a * solve J0 g x a) =
      Real.pi⁻¹ * ((∑ a, J0 b a * solT 0 (fun z => g z a) x) + solT 1 (fun z => g z b) x) := by
    intro x
    set T0 : ι → ℝ := fun a => solT 0 (fun z => g z a) x with hT0
    set T1 : ι → ℝ := fun a => solT 1 (fun z => g z a) x with hT1
    have e : (∑ a, J0 b a * ∑ j, J0 a j * T1 j) = -T1 b := by
      have h1 : (∑ a, J0 b a * ∑ j, J0 a j * T1 j) = (J0 *ᵥ (J0 *ᵥ T1)) b := rfl
      rw [h1, Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
      rfl
    have h2 : ∀ a, J0 b a * solve J0 g x a =
        Real.pi⁻¹ * (J0 b a * T0 a - J0 b a * ∑ j, J0 a j * T1 j) := by
      intro a
      show J0 b a * (Real.pi⁻¹ * (T0 a - ∑ j, J0 a j * T1 j)) = _
      ring
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.mul_sum, Finset.sum_sub_distrib, e,
      sub_neg_eq_add]
  set F : PlaneCoord → ℝ := fun x =>
    solT 0 (fun z => g z b) x * fderiv ℝ φ x (planeDir 0) +
      solT 1 (fun z => g z b) x * fderiv ℝ φ x (planeDir 1) with hF
  set G : ι → PlaneCoord → ℝ := fun a x =>
    solT 0 (fun z => g z a) x * fderiv ℝ φ x (planeDir 1) -
      solT 1 (fun z => g z a) x * fderiv ℝ φ x (planeDir 0) with hG
  have iF : Integrable F := (I 0 b _).add (I 1 b _)
  have iG : ∀ a, Integrable (G a) := fun a => (I 0 a _).sub (I 1 a _)
  have hpt : ∀ x, (∑ a, solve J0 g x a * (model J0).adjointTest b φ x a) =
      -(1 / 2) * Real.pi⁻¹ * (F x + ∑ a, J0 b a * G a x) := by
    intro x
    rw [model_pairing J0 b hφ1, hJu]
    have e1 : (∑ a, J0 b a * G a x) =
        (∑ a, J0 b a * solT 0 (fun z => g z a) x) * fderiv ℝ φ x (planeDir 1) -
          (∑ a, J0 b a * solT 1 (fun z => g z a) x) * fderiv ℝ φ x (planeDir 0) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hG]; ring
    have e2 : solve J0 g x b = Real.pi⁻¹ * (solT 0 (fun z => g z b) x -
        ∑ a, J0 b a * solT 1 (fun z => g z a) x) := rfl
    rw [e1, e2, hF]
    ring
  have hzero : ∀ x ∉ ball c ρ', (∀ v, fderiv ℝ φ x v = 0) := by
    intro x hx v
    have h : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    rw [fderiv_of_not_mem_tsupport (𝕜 := ℝ) h]
    rfl
  have h1 : (∫ x in ball c ρ', ∑ a, solve J0 g x a * (model J0).adjointTest b φ x a) =
      ∫ x, -(1 / 2) * Real.pi⁻¹ * (F x + ∑ a, J0 b a * G a x) := by
    refine (integral_congr_ae (Eventually.of_forall hpt)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    simp only [hF, hG, hzero x hx, mul_zero, sub_zero, add_zero, Finset.sum_const_zero]
  have h2 : (∫ x, -(1 / 2) * Real.pi⁻¹ * (F x + ∑ a, J0 b a * G a x)) =
      ∫ y, g y b * φ y := by
    have iS : Integrable fun x => ∑ a, J0 b a * G a x :=
      integrable_finset_sum _ fun a _ => (iG a).const_mul _
    have s0 : (∫ x, ∑ a, J0 b a * G a x) = 0 := by
      rw [integral_finset_sum _ fun a _ => (iG a).const_mul _]
      exact Finset.sum_eq_zero fun a _ => by
        rw [integral_mul_left, hG, (W a).2, mul_zero]
    rw [integral_mul_left, integral_add iF iS, s0, add_zero, hF, (W b).1]
    field_simp
  have h3 : (∫ x in ball c ρ', g x b * φ x) = ∫ y, g y b * φ y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_nmem_tsupport fun h => hx (hφ.2.2 h), mul_zero]
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [h1, h2, h3, sub_self]

/-- A `C¹` representative of a weak solution solves the model equation classically. -/
theorem model_classical (J0 : Matrix ι ι ℝ) {U : Set PlaneCoord} (hU : IsOpen U)
    {v vh g : PlaneCoord → ι → ℝ} (he : (model J0).WeakEquation U v g)
    (hvh : ContDiffOn ℝ 1 vh U) (hae : v =ᵐ[volume.restrict U] vh) :
    ∀ᵐ y ∂volume.restrict U, (1 / 2 : ℝ) •
      (fderiv ℝ vh y (planeDir 0) + J0 *ᵥ fderiv ℝ vh y (planeDir 1)) = g y := by
  have hvi : ∀ a, ContDiffOn ℝ 1 (fun y => vh y a) U := fun a => contDiffOn_pi.1 hvh a
  have hdc : ∀ d a, ContinuousOn (fun y => fderiv ℝ (fun z => vh z a) y (planeDir d)) U :=
    fun d a => ((hvi a).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  set cl : ι → PlaneCoord → ℝ := fun b y => (1 / 2) *
    (fderiv ℝ (fun z => vh z b) y (planeDir 0) +
      ∑ a, J0 b a * fderiv ℝ (fun z => vh z a) y (planeDir 1)) with hcl
  have hclc : ∀ b, ContinuousOn (cl b) U := fun b => by
    refine continuousOn_const.mul ((hdc 0 b).add ?_)
    exact continuousOn_finset_sum _ fun a _ => continuousOn_const.mul (hdc 1 a)
  have hgi : ∀ b, LocallyIntegrableOn (fun x => g x b) U volume := by
    intro b x hx
    obtain ⟨t, ht, hi⟩ := he.2.1 x hx
    exact ⟨t, ht, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).integrable_comp hi⟩
  have hb : ∀ b, (fun x => g x b) =ᵐ[volume.restrict U] cl b := by
    intro b
    refine extUnique_of_pairing hU (hgi b) ((hclc b).locallyIntegrableOn hU.measurableSet)
      fun φ hφ => ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
    have hφ0 : Continuous φ := hφ1.continuous
    have E := he.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at E
    have ht : ∀ v : PlaneCoord, ∀ a, IntegrableOn (fun x => vh x a * fderiv ℝ φ x v) U volume := by
      intro v a
      have h := extTest_fderiv hφ v
      exact extIntegrable_mul ((hvi a).continuousOn.locallyIntegrableOn hU.measurableSet)
        (h.1 0).continuous h.2.1 h.2.2
    have hd : ∀ d a, IntegrableOn (fun x => fderiv ℝ (fun z => vh z a) x (planeDir d) * φ x) U
        volume := fun d a =>
      extIntegrable_mul ((hdc d a).locallyIntegrableOn hU.measurableSet) hφ0 hφ.2.1 hφ.2.2
    have ibp : ∀ d a, (∫ x in U, vh x a * fderiv ℝ φ x (planeDir d)) =
        -∫ x in U, fderiv ℝ (fun z => vh z a) x (planeDir d) * φ x := fun d a =>
      (extClassical_weak (v := planeDir d) hU (hvi a)).2.2 φ hφ
    have iS : IntegrableOn (fun x => ∑ a, J0 b a * (vh x a * fderiv ℝ φ x (planeDir 1))) U
        volume := integrable_finset_sum _ fun a _ => (ht _ a).const_mul _
    have iS' : IntegrableOn (fun x => ∑ a, J0 b a *
        (fderiv ℝ (fun z => vh z a) x (planeDir 1) * φ x)) U volume :=
      integrable_finset_sum _ fun a _ => (hd 1 a).const_mul _
    have L : (∫ x in U, ∑ a, v x a * (model J0).adjointTest b φ x a) =
        ∫ x in U, cl b x * φ x := by
      have e1 : (∫ x in U, ∑ a, v x a * (model J0).adjointTest b φ x a) =
          ∫ x in U, -(1 / 2) * (vh x b * fderiv ℝ φ x (planeDir 0) +
            ∑ a, J0 b a * (vh x a * fderiv ℝ φ x (planeDir 1))) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx, model_pairing J0 b hφ1, Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
      have e2 : (∫ x in U, cl b x * φ x) = ∫ x in U, (1 / 2) *
          (fderiv ℝ (fun z => vh z b) x (planeDir 0) * φ x +
            ∑ a, J0 b a * (fderiv ℝ (fun z => vh z a) x (planeDir 1) * φ x)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hcl]
        rw [mul_assoc, add_mul, Finset.sum_mul]
        simp only [mul_assoc]
      rw [e1, e2, integral_mul_left, integral_mul_left, integral_add (ht _ b) iS,
        integral_add (hd 0 b) iS', integral_finset_sum _ fun a _ => (ht _ a).const_mul _,
        integral_finset_sum _ fun a _ => (hd 1 a).const_mul _, ibp 0 b]
      have e3 : (∑ a, ∫ x in U, J0 b a * (vh x a * fderiv ℝ φ x (planeDir 1))) =
          -∑ a, ∫ x in U, J0 b a * (fderiv ℝ (fun z => vh z a) x (planeDir 1) * φ x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_mul_left, integral_mul_left, ibp 1 a, mul_neg]
      rw [e3]
      ring
    rw [L] at E
    linarith
  have h2 : ∀ᵐ x ∂volume.restrict U, ∀ b, g x b = cl b x := ae_all_iff.2 hb
  filter_upwards [h2, ae_restrict_mem hU.measurableSet] with y hy hyU
  have hdy : DifferentiableAt ℝ vh y := (hvh.contDiffAt (hU.mem_nhds hyU)).differentiableAt le_rfl
  funext b
  rw [hy b]
  have e : ∀ (d : Fin 2) (a : ι), (fderiv ℝ vh y (planeDir d)) a =
      fderiv ℝ (fun z => vh z a) y (planeDir d) := fun d a => extFderiv_apply hdy (planeDir d) a
  simp only [hcl, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct, e]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

end
