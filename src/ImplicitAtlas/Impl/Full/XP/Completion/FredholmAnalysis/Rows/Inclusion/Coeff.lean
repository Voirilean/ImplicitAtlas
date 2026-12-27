import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Geometry
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Jets

/-!
# Coefficients of the disc operator of a bubble end

The identity of `HasBubbleDiscOperator` determines the coefficients of the disc operator on the
punctured disc in terms of the end operator. Since the end operator is smooth on the extended strip
and periodic, these coefficients and all their derivatives are bounded on the whole open disc.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (SmoothOnAll DerBdd)
open scoped Topology ContDiff Matrix

variable (dir : EndDirection) (N : ℝ)

/-- The extended strip. -/
abbrev extOf : Set PlaneCoord := (dir.region (dir.extend N)).strip

theorem mem_ext_iff (y : PlaneCoord) : y ∈ extOf dir N ↔ -1 < (dir.region N).distance y := by
  cases dir
  · show N - 1 < y 1 ↔ -1 < y 1 - N
    constructor <;> intro h <;> linarith
  · show y 1 < N + 1 ↔ -1 < N - y 1
    constructor <;> intro h <;> linarith

theorem strip_sub_ext : stripOf dir N ⊆ extOf dir N := fun y hy => by
  rw [mem_ext_iff]
  rw [mem_strip_iff] at hy
  linarith

theorem isOpen_extOf : IsOpen (extOf dir N) := (dir.region (dir.extend N)).isOpen_strip

/-- Scalar functions on the disc whose pull back is smooth on the extended strip and periodic. -/
def InK (a : PlaneCoord → ℝ) : Prop :=
  (∀ m : ℕ, ContDiffOn ℝ m a bubbleDisc) ∧ ∃ F : PlaneCoord → ℝ,
    ContDiffOn ℝ ∞ F (extOf dir N) ∧ (∀ y ∈ stripOf dir N, F (y + planeDir 0) = F y) ∧
    ∀ y ∈ stripOf dir N, a (bubbleParam dir N y) = F y

theorem isOpen_bubbleDisc : IsOpen bubbleDisc := Metric.isOpen_ball

/-- A compact set containing one period of the strip near the boundary. -/
def halfBox : Set PlaneCoord :=
  (fun p : ℝ × ℝ => (!₂[p.1, N + dir.outwardSign * p.2] : PlaneCoord)) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2))

theorem continuous_pair :
    Continuous fun p : ℝ × ℝ => (!₂[p.1, N + dir.outwardSign * p.2] : PlaneCoord) := by
  have h : Continuous fun p : ℝ × ℝ => (![p.1, N + dir.outwardSign * p.2] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_const.add (continuous_const.mul continuous_snd)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h

theorem isCompact_halfBox : IsCompact (halfBox dir N) :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_pair dir N)

theorem halfBox_sub_ext : halfBox dir N ⊆ extOf dir N := by
  rintro y ⟨p, ⟨-, hp⟩, rfl⟩
  rw [mem_ext_iff, distance_eq]
  show -1 < dir.outwardSign * (N + dir.outwardSign * p.2 - N)
  have e : dir.outwardSign * (N + dir.outwardSign * p.2 - N) = p.2 := by
    linear_combination p.2 * outwardSign_sq dir
  rw [e]
  linarith [hp.1]

variable {dir N}

theorem InK.bounded {a : PlaneCoord → ℝ} (h : InK dir N a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ bubbleDisc, |a z| ≤ K := by
  obtain ⟨hs, F, hF, -, hid⟩ := h
  have hsub : Metric.closedBall (0 : PlaneCoord) (Real.exp (-(1 / 2))) ⊆ bubbleDisc := by
    refine Metric.closedBall_subset_ball ?_
    rw [Real.exp_lt_one_iff]
    norm_num
  obtain ⟨K1, h1⟩ := (isCompact_closedBall (0 : PlaneCoord) _).exists_bound_of_continuousOn
    ((hs 0).continuousOn.mono hsub)
  obtain ⟨K2, h2⟩ := (isCompact_halfBox dir N).exists_bound_of_continuousOn
    (hF.continuousOn.mono (halfBox_sub_ext dir N))
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  by_cases hr : ‖z‖ ≤ Real.exp (-(1 / 2))
  · refine (h1 z ?_).trans ((le_max_left _ _).trans (le_max_left _ _))
    rwa [mem_closedBall_zero_iff]
  · rw [not_le] at hr
    have hn : 0 < ‖z‖ := (Real.exp_pos _).trans hr
    have h0 : z ≠ 0 := norm_pos_iff.1 hn
    have hb := sect_mem_box dir N hz h0
    have e := hid _ hb.2.2
    rw [bubbleParam_sect dir N h0] at e
    rw [e]
    refine (h2 _ ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hd := distance_sect dir N z
    refine ⟨(sect dir N z 0, (dir.region N).distance (sect dir N z)),
      ⟨⟨hb.1, hb.2.1.le⟩, ((mem_strip_iff dir N _).1 hb.2.2).le, ?_⟩, ?_⟩
    · rw [hd]
      have := (Real.lt_log_iff_exp_lt hn).2 hr
      linarith
    · have e2 : N + dir.outwardSign * (dir.region N).distance (sect dir N z) = sect dir N z 1 := by
        rw [distance_eq]
        linear_combination (sect dir N z 1 - N) * outwardSign_sq dir
      ext j
      fin_cases j
      · rfl
      · exact e2

theorem InK.smooth {a : PlaneCoord → ℝ} (h : InK dir N a) : SmoothOnAll bubbleDisc a := h.1

theorem InK.partial {a : PlaneCoord → ℝ} (h : InK dir N a) (i : Fin 2) :
    InK dir N (fun z => fderiv ℝ a z (planeDir i)) := by
  refine ⟨ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.SmoothOnAll.dir
    isOpen_bubbleDisc h.smooth (planeDir i), ?_⟩
  obtain ⟨hs, F, hF, hp, hid⟩ := h
  refine ⟨fun y => fderiv ℝ F y (invCol dir N i y), ?_, ?_, ?_⟩
  · refine contDiffOn_infty.2 fun n => ?_
    have h1 : ContDiffOn ℝ n (fderiv ℝ F) (extOf dir N) :=
      ((contDiffOn_infty.1 hF) (n + 1)).fderiv_of_isOpen (isOpen_extOf dir N)
        (by exact_mod_cast le_rfl)
    exact h1.clm_apply ((contDiff_invCol dir N i).of_le (by exact_mod_cast le_top)).contDiffOn
  · intro y hy
    have hy' : y + planeDir 0 ∈ stripOf dir N := (strip_add dir N y).2 hy
    have hFd : DifferentiableAt ℝ F (y + planeDir 0) :=
      (((contDiffOn_infty.1 hF) 1).differentiableOn (by exact_mod_cast le_rfl)).differentiableAt
        ((isOpen_extOf dir N).mem_nhds (strip_sub_ext dir N hy'))
    have h1 : HasFDerivAt (fun x => F (x + planeDir 0)) (fderiv ℝ F (y + planeDir 0)) y := by
      have := hFd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (planeDir 0))
      simpa [Function.comp_def] using this
    have h2 : (fun x => F (x + planeDir 0)) =ᶠ[𝓝 y] F :=
      eventuallyEq_of_mem ((isOpen_stripOf dir N).mem_nhds hy) fun x hx => hp x hx
    show fderiv ℝ F (y + planeDir 0) (invCol dir N i (y + planeDir 0)) =
      fderiv ℝ F y (invCol dir N i y)
    rw [invCol_add, ← h1.fderiv, h2.fderiv_eq]
  · intro y hy
    have hm := (bubbleParam_ne_zero dir N hy).1
    have hd : DifferentiableAt ℝ a (bubbleParam dir N y) :=
      ((hs 1).differentiableOn (by exact_mod_cast le_rfl)).differentiableAt
        (isOpen_bubbleDisc.mem_nhds hm)
    have hc := hd.hasFDerivAt.comp y (differentiable_bubbleParam dir N y).hasFDerivAt
    have he : (a ∘ bubbleParam dir N) =ᶠ[𝓝 y] F :=
      eventuallyEq_of_mem ((isOpen_stripOf dir N).mem_nhds hy) fun x hx => hid x hx
    have h3 := hc.fderiv
    rw [he.fderiv_eq] at h3
    show fderiv ℝ a (bubbleParam dir N y) (planeDir i) = fderiv ℝ F y (invCol dir N i y)
    rw [h3, ContinuousLinearMap.comp_apply, fderiv_invCol]

theorem InK.norm_iter_le (m : ℕ) : ∀ a : PlaneCoord → ℝ, InK dir N a →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ bubbleDisc, ‖iteratedFDeriv ℝ m a x‖ ≤ K := by
  induction m with
  | zero =>
    intro a ha
    obtain ⟨K, hK, h⟩ := ha.bounded
    exact ⟨K, hK, fun x hx => by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact h x hx⟩
  | succ m ih =>
    intro a ha
    choose K hK h using fun i : Fin 2 => ih _ (ha.partial i)
    set T : Fin 2 → (ℝ →L[ℝ] (PlaneCoord →L[ℝ] ℝ)) := fun i =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ) with hT
    set g : Fin 2 → PlaneCoord → ℝ := fun i z => fderiv ℝ a z (planeDir i) with hg
    refine ⟨‖T 0‖ * K 0 + ‖T 1‖ * K 1,
      add_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hK 0))
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hK 1)),
      fun x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ a = T 0 ∘ g 0 + T 1 ∘ g 1 := by
      funext z
      refine ContinuousLinearMap.ext fun v => ?_
      have e : fderiv ℝ a z v = g 0 z * v 0 + g 1 z * v 1 := by
        conv_lhs => rw [plane_decomp v]
        rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
          mul_comm (v 1)]
      exact e
    have hgs : ∀ i, ContDiffOn ℝ m (g i) bubbleDisc := fun i => (ha.partial i).smooth m
    have hTg : ∀ i, ContDiffOn ℝ m (T i ∘ g i) bubbleDisc := fun i =>
      (T i).contDiff.comp_contDiffOn (hgs i)
    have hu : UniqueDiffOn ℝ bubbleDisc := isOpen_bubbleDisc.uniqueDiffOn
    have hw : ∀ i, ‖iteratedFDerivWithin ℝ m (T i ∘ g i) bubbleDisc x‖ ≤ ‖T i‖ * K i := by
      intro i
      rw [(T i).iteratedFDerivWithin_comp_left (hgs i x hx) hu hx le_rfl]
      refine ((T i).norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))
      rw [iteratedFDerivWithin_of_isOpen m isOpen_bubbleDisc hx]
      exact h i x hx
    rw [he, ← iteratedFDerivWithin_of_isOpen m isOpen_bubbleDisc hx,
      iteratedFDerivWithin_add_apply (hTg 0) (hTg 1) hu hx]
    exact (norm_add_le _ _).trans (add_le_add (hw 0) (hw 1))

theorem InK.derBdd {a : PlaneCoord → ℝ} (h : InK dir N a) (n : ℕ) :
    DerBdd bubbleDisc (fun _ => 1) n a := by
  intro m _
  obtain ⟨K, hK, hb⟩ := InK.norm_iter_le m a h
  exact ⟨K, hK, fun x hx => by rw [mul_one]; exact hb x hx⟩

/-! ### The matrices -/

variable (dir N)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two components of the derivative of `bubbleParam` along the cylinder. -/
def vel0 (y : PlaneCoord) : ℝ := -(dir.outwardSign * rad dir N y * Real.cos (ang dir y))

def vel1 (y : PlaneCoord) : ℝ := -(dir.outwardSign * rad dir N y * Real.sin (ang dir y))

theorem vel_eq (y : PlaneCoord) :
    fderiv ℝ (bubbleParam dir N) y (planeDir 1) 0 = vel0 dir N y ∧
      fderiv ℝ (bubbleParam dir N) y (planeDir 1) 1 = vel1 dir N y := by
  have p10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have p11 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  constructor
  · rw [fderiv_zero_comp, p10, p11, vel0]
    ring
  · rw [fderiv_one_comp, p10, p11, vel1]
    ring

theorem vel_sq (y : PlaneCoord) : vel0 dir N y ^ 2 + vel1 dir N y ^ 2 = rad dir N y ^ 2 := by
  have h1 := outwardSign_sq dir
  have h2 := Real.sin_sq_add_cos_sq (ang dir y)
  unfold vel0 vel1
  linear_combination (rad dir N y ^ 2 * (Real.sin (ang dir y) ^ 2 +
    Real.cos (ang dir y) ^ 2)) * h1 + rad dir N y ^ 2 * h2

/-- The matrix relating the two targets. -/
def Mmat (J : Matrix ι ι ℝ) (y : PlaneCoord) : Matrix ι ι ℝ :=
  vel0 dir N y • (1 : Matrix ι ι ℝ) - vel1 dir N y • J

def Minv (J : Matrix ι ι ℝ) (y : PlaneCoord) : Matrix ι ι ℝ :=
  (rad dir N y ^ 2)⁻¹ • (vel0 dir N y • (1 : Matrix ι ι ℝ) + vel1 dir N y • J)

theorem Minv_mul_Mmat {J : Matrix ι ι ℝ} (hJ : J * J = -1) (y : PlaneCoord) :
    Minv dir N J y * Mmat dir N J y = 1 := by
  have h : (vel0 dir N y • (1 : Matrix ι ι ℝ) + vel1 dir N y • J) *
      (vel0 dir N y • (1 : Matrix ι ι ℝ) - vel1 dir N y • J) =
      (vel0 dir N y ^ 2 + vel1 dir N y ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJ]
    module
  rw [Minv, Mmat, Matrix.smul_mul, h, vel_sq, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (rad_pos dir N y).ne'), one_smul]

theorem Mmat_mul_Minv {J : Matrix ι ι ℝ} (hJ : J * J = -1) (y : PlaneCoord) :
    Mmat dir N J y * Minv dir N J y = 1 :=
  Matrix.mul_eq_one_comm.1 (Minv_mul_Mmat dir N hJ y)

theorem bubbleTargetPull_eq (J : Matrix ι ι ℝ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    bubbleTargetPull dir N J f y = Mmat dir N J y *ᵥ f (bubbleParam dir N y) := by
  obtain ⟨h0, h1⟩ := vel_eq dir N y
  rw [bubbleTargetPull, Mmat]
  simp only [h0, h1, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

theorem contDiff_vel0 : ContDiff ℝ ∞ (vel0 dir N) :=
  ((contDiff_const.mul (contDiff_rad dir N)).mul (contDiff_ang dir).cos).neg

theorem contDiff_vel1 : ContDiff ℝ ∞ (vel1 dir N) :=
  ((contDiff_const.mul (contDiff_rad dir N)).mul (contDiff_ang dir).sin).neg

theorem contDiff_Minv (J : Matrix ι ι ℝ) (r c : ι) :
    ContDiff ℝ ∞ (fun y => Minv dir N J y r c) := by
  have e : (fun y => Minv dir N J y r c) = fun y => (rad dir N y ^ 2)⁻¹ *
      (vel0 dir N y * (1 : Matrix ι ι ℝ) r c + vel1 dir N y * J r c) := by
    funext y
    simp [Minv]
  rw [e]
  exact (((contDiff_rad dir N).pow 2).inv fun y => pow_ne_zero 2 (rad_pos dir N y).ne').mul
    (((contDiff_vel0 dir N).mul contDiff_const).add ((contDiff_vel1 dir N).mul contDiff_const))

theorem vel_add (y : PlaneCoord) :
    vel0 dir N (y + planeDir 0) = vel0 dir N y ∧ vel1 dir N (y + planeDir 0) = vel1 dir N y := by
  unfold vel0 vel1
  rw [rad_add, cos_ang_add, sin_ang_add]
  exact ⟨rfl, rfl⟩

theorem Minv_add (J : Matrix ι ι ℝ) (y : PlaneCoord) :
    Minv dir N J (y + planeDir 0) = Minv dir N J y := by
  unfold Minv
  rw [rad_add, (vel_add dir N y).1, (vel_add dir N y).2]

/-- The entries of the derivative of `bubbleParam`. -/
def jac (i j : Fin 2) (y : PlaneCoord) : ℝ := fderiv ℝ (bubbleParam dir N) y (planeDir j) i

theorem contDiff_jac (i j : Fin 2) : ContDiff ℝ ∞ (jac dir N i j) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (bubbleParam dir N)) := by
    refine contDiff_infty.2 fun n => ?_
    exact ((contDiff_infty.1 (contDiff_bubbleParam dir N)) (n + 1)).fderiv_right
      (by exact_mod_cast le_rfl)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (h.clm_apply contDiff_const)

theorem jac_add (i j : Fin 2) (y : PlaneCoord) : jac dir N i j (y + planeDir 0) = jac dir N i j y := by
  have h1 : HasFDerivAt (fun x => bubbleParam dir N (x + planeDir 0))
      (fderiv ℝ (bubbleParam dir N) (y + planeDir 0)) y := by
    have := (differentiable_bubbleParam dir N (y + planeDir 0)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (planeDir 0))
    simpa [Function.comp_def] using this
  have h2 : (fun x => bubbleParam dir N (x + planeDir 0)) = bubbleParam dir N :=
    funext fun x => bubbleParam_add dir N x
  rw [h2] at h1
  unfold jac
  rw [h1.fderiv]

/-! ### The coefficients of the disc operator -/

variable {dir N}
variable {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S)

theorem matrix_eq_of_mulVec {M M' : Matrix ι ι ℝ} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa [Matrix.toLin'_apply] using h v)

/-- The disc coefficients on the punctured disc. -/
theorem disc_coeffs {discOp : ChartFirstOrder ι} {J : Matrix ι ι ℝ} {Aop} (hJ : J * J = -1)
    (hs : e.spectral = .bubble J Aop) (h : e.HasBubbleDiscOperator discOp) {y : PlaneCoord}
    (hy : y ∈ stripOf e.direction e.start) :
    discOp.B (bubbleParam e.direction e.start y) = Minv e.direction e.start J y * e.op.B y ∧
    ∀ i, discOp.A (bubbleParam e.direction e.start y) i =
      Minv e.direction e.start J y * ∑ j, jac e.direction e.start i j y • e.op.A y j := by
  unfold CylindricalEnd.HasBubbleDiscOperator at h
  rw [hs] at h
  obtain ⟨-, hid⟩ := h
  have solve : ∀ X Y : Matrix ι ι ℝ, Y = Mmat e.direction e.start J y * X →
      X = Minv e.direction e.start J y * Y := by
    intro X Y hXY
    rw [hXY, ← Matrix.mul_assoc, Minv_mul_Mmat _ _ hJ, Matrix.one_mul]
  constructor
  · refine solve _ _ (matrix_eq_of_mulVec fun v => ?_)
    have h0 := hid y hy v 0
    have hj : cylinderJet e y 0 = 0 := by
      funext j
      simp [cylinderJet]
    rw [hj, bubbleTargetPull_eq] at h0
    simpa [ChartFirstOrder.onJet, Matrix.mulVec_mulVec] using h0
  · intro i
    refine solve _ _ (matrix_eq_of_mulVec fun w => ?_)
    have h0 := hid y hy 0 (Pi.single i w)
    have hj : cylinderJet e y (Pi.single i w) = fun j => jac e.direction e.start i j y • w := by
      funext j
      unfold cylinderJet jac
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, smul_zero]
      · simp
    have hd : ∀ z, discOp.onJet z 0 (Pi.single i w) = discOp.A z i *ᵥ w := by
      intro z
      unfold ChartFirstOrder.onJet
      rw [Matrix.mulVec_zero, add_zero, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, Matrix.mulVec_zero]
      · simp
    rw [hj, bubbleTargetPull_eq, hd] at h0
    unfold ChartFirstOrder.onJet at h0
    rw [Matrix.mulVec_zero, add_zero] at h0
    rw [← Matrix.mulVec_mulVec]
    refine Eq.trans ?_ h0
    have hsum : ∀ M : Fin 2 → Matrix ι ι ℝ, (∑ j, M j) *ᵥ w = ∑ j, M j *ᵥ w := fun M => by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Matrix.add_mulVec]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec_assoc, Matrix.mulVec_smul]

/-- All entries of the disc coefficients lie in the bounded class. -/
theorem disc_inK {discOp : ChartFirstOrder ι} {k : ℕ} {δb : ℝ} (he : e.Admissible k δb)
    {J : Matrix ι ι ℝ} {Aop} (hs : e.spectral = .bubble J Aop)
    (h : e.HasBubbleDiscOperator discOp) :
    (∀ r c, InK e.direction e.start (fun z => discOp.B z r c)) ∧
    ∀ i r c, InK e.direction e.start (fun z => discOp.A z i r c) := by
  have hJ : J * J = -1 := by
    have := he.spectral
    rw [hs] at this
    exact this.1
  have hsm : discOp.SmoothEllipticOn bubbleDisc := by
    have h' := h
    unfold CylindricalEnd.HasBubbleDiscOperator at h'
    rw [hs] at h'
    exact h'.1
  have hA : ∀ j r c, ContDiffOn ℝ ∞ (fun y => e.op.A y j r c) (extOf e.direction e.start) :=
    fun j r c => contDiffOn_infty.2 fun n => he.elliptic.1 j r c n
  have hB : ∀ r c, ContDiffOn ℝ ∞ (fun y => e.op.B y r c) (extOf e.direction e.start) :=
    fun r c => contDiffOn_infty.2 fun n => he.elliptic.2.1 r c n
  have hM : ∀ r c, ContDiffOn ℝ ∞ (fun y => Minv e.direction e.start J y r c)
      (extOf e.direction e.start) := fun r c => (contDiff_Minv _ _ J r c).contDiffOn
  have hper : ∀ y ∈ stripOf e.direction e.start,
      (∀ j, e.op.A (y + planeDir 0) j = e.op.A y j) ∧ e.op.B (y + planeDir 0) = e.op.B y :=
    fun y hy => ⟨he.periodic_A y hy, he.periodic_B y hy⟩
  constructor
  · refine fun r c => ⟨fun m => hsm.2.1 r c m,
      fun y => (Minv e.direction e.start J y * e.op.B y) r c, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ => (hM r k).mul (hB k c)
    · intro y hy
      simp only [Minv_add, (hper y hy).2]
    · intro y hy
      simp only [(disc_coeffs e hJ hs h hy).1]
  · refine fun i r c => ⟨fun m => hsm.1 i r c m,
      fun y => (Minv e.direction e.start J y * ∑ j, jac e.direction e.start i j y • e.op.A y j) r c,
      ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact ContDiffOn.sum fun k _ => (hM r k).mul
        (ContDiffOn.sum fun j _ => ((contDiff_jac _ _ i j).contDiffOn).mul (hA j k c))
    · intro y hy
      simp only [Minv_add, jac_add, (hper y hy).1]
    · intro y hy
      simp only [(disc_coeffs e hJ hs h hy).2 i]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
