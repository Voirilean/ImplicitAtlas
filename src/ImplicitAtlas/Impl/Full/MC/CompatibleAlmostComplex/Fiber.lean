import Mathlib

/-!
# Polar decomposition of a symplectic form relative to an inner product

Linear algebra behind the construction of compatible almost complex structures
(Cannas da Silva, *Lectures on Symplectic Geometry*, arXiv:math/0505366, polar
decomposition; McDuff–Salamon, Prop. 2.5.6). Given an inner product `G` and a
nondegenerate alternating form `W`, write `W u v = G (A u) v`. Then
`J = A (-A²)^{-1/2}` is a complex structure compatible with `W`. The inverse square
root is written as
`P^{-1/2} = (2/π) ∫₀^{π/2} (cos² θ P + sin² θ)⁻¹ dθ`,
so that its smooth dependence on parameters follows from smoothness of inversion in
the Banach algebra `C([0, π/2], End E)`.
-/

noncomputable section
open scoped ContDiff
open Real Set

namespace ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex

/-! ### The scalar integral -/

theorem angle_integral {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (0 : ℝ)..(π / 2), (cos t ^ 2 * μ + sin t ^ 2)⁻¹ = π / 2 / √μ := by
  set s : ℝ := √μ with hsdef
  have hs : 0 < s := sqrt_pos.2 hμ
  have hμs : μ = s ^ 2 := (sq_sqrt hμ.le).symm
  have hD : ∀ t : ℝ, 0 < s * cos t ^ 2 + sin t ^ 2 := by
    intro t
    rcases eq_or_ne (sin t) 0 with h0 | h0
    · have h1 : cos t ^ 2 = 1 := by
        have h2 := sin_sq_add_cos_sq t
        rw [h0] at h2
        simpa using h2
      rw [h0, h1]
      simpa using hs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (sq_nonneg _)) (by positivity)
  have hE : ∀ t : ℝ, 0 < cos t ^ 2 * μ + sin t ^ 2 := by
    intro t
    rcases eq_or_ne (sin t) 0 with h0 | h0
    · have h1 : cos t ^ 2 = 1 := by
        have h2 := sin_sq_add_cos_sq t
        rw [h0] at h2
        simpa using h2
      rw [h0, h1]
      simpa using hμ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hμ.le) (by positivity)
  set F : ℝ → ℝ := fun t =>
    s⁻¹ * (t + arctan ((1 - s) * sin t * cos t / (s * cos t ^ 2 + sin t ^ 2))) with hF
  have hder : ∀ t : ℝ, HasDerivAt F ((cos t ^ 2 * μ + sin t ^ 2)⁻¹) t := by
    intro t
    have hN : HasDerivAt (fun t : ℝ => (1 - s) * sin t * cos t)
        ((1 - s) * cos t * cos t + (1 - s) * sin t * (-sin t)) t :=
      ((hasDerivAt_sin t).const_mul (1 - s)).mul (hasDerivAt_cos t)
    have hDe : HasDerivAt (fun t : ℝ => s * cos t ^ 2 + sin t ^ 2)
        (s * (2 * cos t * (-sin t)) + 2 * sin t * cos t) t := by
      have h1 := ((hasDerivAt_cos t).pow 2).const_mul s
      have h2 := (hasDerivAt_sin t).pow 2
      refine (h1.add h2).congr_deriv ?_
      norm_num
    have hu := hN.div hDe (hD t).ne'
    have hFd := ((hasDerivAt_id t).add hu.arctan).const_mul s⁻¹
    refine hFd.congr_deriv ?_
    have h1 : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
    have hDt := hD t
    have hEt := hE t
    rw [hμs] at hEt ⊢
    generalize cos t = c at h1 hDt hEt ⊢
    generalize sin t = n at h1 hDt hEt ⊢
    have key : (s * c ^ 2 + n ^ 2) ^ 2 + ((1 - s) * n * c) ^ 2 = c ^ 2 * s ^ 2 + n ^ 2 := by
      linear_combination (s ^ 2 * c ^ 2 + n ^ 2) * h1
    have hQ : ((1 - s) * c * c + (1 - s) * n * (-n)) * (s * c ^ 2 + n ^ 2)
        - (1 - s) * n * c * (s * (2 * c * (-n)) + 2 * n * c)
        = s - (c ^ 2 * s ^ 2 + n ^ 2) := by
      linear_combination ((1 - s) * (s * c ^ 2 - n ^ 2) + s) * h1
    rw [hQ]
    have e1 : 1 / (1 + ((1 - s) * n * c / (s * c ^ 2 + n ^ 2)) ^ 2)
        * ((s - (c ^ 2 * s ^ 2 + n ^ 2)) / (s * c ^ 2 + n ^ 2) ^ 2)
        = (s - (c ^ 2 * s ^ 2 + n ^ 2)) / (c ^ 2 * s ^ 2 + n ^ 2) := by
      have hD0 := hDt.ne'
      have hE0 := hEt.ne'
      rw [← key] at hE0 ⊢
      field_simp
      ring
    rw [e1]
    have hE0 := hEt.ne'
    have hs0 := hs.ne'
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => (cos t ^ 2 * μ + sin t ^ 2)⁻¹)
      MeasureTheory.volume 0 (π / 2) :=
    (Continuous.inv₀ (by fun_prop) fun t => (hE t).ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint]
  simp only [hF, cos_pi_div_two, sin_pi_div_two, sin_zero, cos_zero, mul_zero, zero_mul,
    zero_div, arctan_zero, add_zero]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Orthonormal eigenbases for an auxiliary inner product -/

/-- A copy of `E` carrying the inner product `G` instead of the norm of `E`. -/
def Twisted (_ : E →L[ℝ] E →L[ℝ] ℝ) : Type _ := E

instance (G : E →L[ℝ] E →L[ℝ] ℝ) : AddCommGroup (Twisted G) := inferInstanceAs (AddCommGroup E)

instance (G : E →L[ℝ] E →L[ℝ] ℝ) : Module ℝ (Twisted G) := inferInstanceAs (Module ℝ E)

instance [FiniteDimensional ℝ E] (G : E →L[ℝ] E →L[ℝ] ℝ) : FiniteDimensional ℝ (Twisted G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- The identity of the underlying vector space. -/
def Twisted.toE (G : E →L[ℝ] E →L[ℝ] ℝ) : Twisted G ≃ₗ[ℝ] E := LinearEquiv.refl ℝ E

theorem eigenbasis_aux [FiniteDimensional ℝ E] {G : E →L[ℝ] E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hsymm : ∀ u v, G u v = G v u) (hpos : ∀ u, u ≠ 0 → 0 < G u u)
    (hP : ∀ u v, G (P u) v = G u (P v)) (hPpos : ∀ u, u ≠ 0 → 0 < G (P u) u) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E) (μ : Fin n → ℝ),
      (∀ i j, G (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, P (b i) = μ i • b i) ∧ ∀ i, 0 < μ i := by
  set τ : Twisted G ≃ₗ[ℝ] E := Twisted.toE G with hτ
  let core : InnerProductSpace.Core ℝ (Twisted G) :=
    { inner := fun u v => G (τ u) (τ v)
      conj_symm := fun u v => hsymm (τ v) (τ u)
      nonneg_re := fun u => by
        change 0 ≤ G (τ u) (τ u)
        rcases eq_or_ne (τ u) 0 with h0 | h0
        · simp [h0]
        · exact (hpos _ h0).le
      add_left := fun u v w => by
        change G (τ (u + v)) (τ w) = G (τ u) (τ w) + G (τ v) (τ w)
        rw [map_add, map_add, ContinuousLinearMap.add_apply]
      smul_left := fun u v r => by
        change G (τ (r • u)) (τ v) = r * G (τ u) (τ v)
        rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      definite := fun u hu => by
        by_contra hne
        exact (hpos (τ u) (τ.map_ne_zero_iff.2 hne)).ne' hu }
  letI : NormedAddCommGroup (Twisted G) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Twisted G) _ _ _ core
  letI : InnerProductSpace ℝ (Twisted G) := InnerProductSpace.ofCore core
  let T : Twisted G →ₗ[ℝ] Twisted G :=
    τ.symm.toLinearMap ∘ₗ P.toLinearMap ∘ₗ τ.toLinearMap
  have hTτ : ∀ x, τ (T x) = P (τ x) := fun x => τ.apply_symm_apply _
  have hT : T.IsSymmetric := fun u v => by
    change G (τ (T u)) (τ v) = G (τ u) (τ (T v))
    rw [hTτ, hTτ]
    exact hP _ _
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ (Twisted G)) rfl
  let μ := hT.eigenvalues (n := Module.finrank ℝ (Twisted G)) rfl
  have horth : ∀ i j, G (τ (b i)) (τ (b j)) = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have heig : ∀ i, P (τ (b i)) = μ i • τ (b i) := fun i => by
    have h1 : T (b i) = μ i • b i :=
      hT.apply_eigenvectorBasis (n := Module.finrank ℝ (Twisted G)) rfl i
    rw [← hTτ, h1, map_smul]
  let b' : Basis (Fin (Module.finrank ℝ (Twisted G))) ℝ E := b.toBasis.map τ
  have hb' : ∀ i, b' i = τ (b i) := fun i => by
    rw [show b' i = τ (b.toBasis i) from Basis.map_apply _ _ _, b.coe_toBasis]
  refine ⟨_, b', μ, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hb', hb']
    exact horth i j
  · rw [hb']
    exact heig i
  · have h2 : G (τ (b i)) (τ (b i)) = 1 := by rw [horth, if_pos rfl]
    have h1 : G (P (τ (b i))) (τ (b i)) = μ i := by
      rw [heig, map_smul, ContinuousLinearMap.smul_apply, h2, smul_eq_mul, mul_one]
    rw [← h1]
    refine hPpos _ fun h0 => ?_
    simp [h0] at h2

/-! ### The operator construction -/

/-- The pointwise data: an inner product `G` and a nondegenerate alternating form `W`. -/
structure Good (G W : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ u v, G u v = G v u
  pos : ∀ u, u ≠ 0 → 0 < G u u
  skew : ∀ u v, W u v = -W v u
  nondeg : ∀ u, (∀ v, W u v = 0) → u = 0

/-- The parameter interval of the integral formula for the inverse square root. -/
abbrev Angle := Icc (0 : ℝ) (π / 2)

/-- `θ ↦ cos² θ • P`. -/
def cosSqFun (P : E →L[ℝ] E) : C(Angle, E →L[ℝ] E) :=
  ⟨fun θ => cos (θ : ℝ) ^ 2 • P,
    ((continuous_cos.comp continuous_subtype_val).pow 2).smul continuous_const⟩

/-- `θ ↦ cos² θ • P`, as a continuous linear function of `P`. -/
def cosSq : (E →L[ℝ] E) →L[ℝ] C(Angle, E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := cosSqFun
      map_add' := fun P Q => ContinuousMap.ext fun θ => smul_add (cos (θ : ℝ) ^ 2) P Q
      map_smul' := fun c P => ContinuousMap.ext fun θ => smul_comm (cos (θ : ℝ) ^ 2) c P }
    1 fun P => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => ?_
      change ‖cos (θ : ℝ) ^ 2 • P‖ ≤ ‖P‖
      refine (norm_smul_le (cos (θ : ℝ) ^ 2) P).trans ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cos_sq_le_one _)

/-- `θ ↦ sin² θ`. -/
def sinSq : C(Angle, E →L[ℝ] E) :=
  ⟨fun θ => sin (θ : ℝ) ^ 2 • (1 : E →L[ℝ] E),
    ((continuous_sin.comp continuous_subtype_val).pow 2).smul continuous_const⟩

/-- `θ ↦ cos² θ P + sin² θ`. -/
def qMap (P : E →L[ℝ] E) : C(Angle, E →L[ℝ] E) := cosSq P + sinSq

theorem qMap_apply (P : E →L[ℝ] E) (θ : Angle) :
    qMap P θ = cos (θ : ℝ) ^ 2 • P + sin (θ : ℝ) ^ 2 • (1 : E →L[ℝ] E) := rfl

theorem half_pi_nonneg : (0 : ℝ) ≤ π / 2 := by positivity

/-- Constant extension of a function on the angle interval. -/
def extend (f : C(Angle, E →L[ℝ] E)) (t : ℝ) : E →L[ℝ] E :=
  f (projIcc 0 (π / 2) half_pi_nonneg t)

theorem continuous_extend (f : C(Angle, E →L[ℝ] E)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Integration over the angle interval. -/
def integ : C(Angle, E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0 : ℝ)..(π / 2), extend f t
      map_add' := fun f g => intervalIntegral.integral_add
        ((continuous_extend f).intervalIntegrable _ _)
        ((continuous_extend g).intervalIntegrable _ _)
      map_smul' := fun c f => by
        change (∫ t in (0 : ℝ)..(π / 2), c • extend f t)
          = c • ∫ t in (0 : ℝ)..(π / 2), extend f t
        exact intervalIntegral.integral_smul c (extend f) }
    (π / 2) fun f => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
        fun t _ => f.norm_coe_le_norm _).trans_eq ?_
      rw [sub_zero, abs_of_nonneg half_pi_nonneg, mul_comm]

theorem integ_apply (f : C(Angle, E →L[ℝ] E)) :
    integ f = ∫ t in (0 : ℝ)..(π / 2), extend f t := rfl

/-- The inverse square root of a positive operator. -/
def invSqrt (P : E →L[ℝ] E) : E →L[ℝ] E := (2 / π) • integ (Ring.inverse (qMap P))

/-- The operator `A` with `G (A u) v = W u v`. -/
def aOp (G W : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E := G.inverse.comp W

/-- `-A²`. -/
def pOp (G W : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E := -((aOp G W).comp (aOp G W))

/-- The compatible complex structure `J = A (-A²)^{-1/2}`. -/
def jOp (G W : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E := (aOp G W).comp (invSqrt (pOp G W))

namespace Good

variable {G W : E →L[ℝ] E →L[ℝ] ℝ} (h : Good G W)
include h

theorem isInvertible : G.IsInvertible := by
  have inj : Function.Injective G.toLinearMap := by
    intro u v huv
    by_contra hne
    have h1 := h.pos (u - v) (sub_ne_zero.2 hne)
    have h2 : G (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 huv
    rw [h2, ContinuousLinearMap.zero_apply] at h1
    exact lt_irrefl _ h1
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  refine ⟨(LinearMap.linearEquivOfInjective G.toLinearMap inj hrank).toContinuousLinearEquiv, ?_⟩
  ext u : 1
  rfl

theorem apply_aOp (u v : E) : G (aOp G W u) v = W u v := by
  have h1 : G (aOp G W u) = W u := by
    obtain ⟨e, he⟩ := h.isInvertible
    change G (G.inverse (W u)) = W u
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply (W u)
  rw [h1]

theorem aOp_skew (u v : E) : G (aOp G W u) v = -G u (aOp G W v) := by
  rw [h.apply_aOp, h.skew, h.symm u, h.apply_aOp]

theorem aOp_ne_zero {u : E} (hu : u ≠ 0) : aOp G W u ≠ 0 := by
  intro h0
  refine hu (h.nondeg u fun v => ?_)
  rw [← h.apply_aOp, h0, map_zero, ContinuousLinearMap.zero_apply]

theorem apply_pOp (u v : E) : G (pOp G W u) v = G (aOp G W u) (aOp G W v) := by
  change G (-(aOp G W (aOp G W u))) v = _
  rw [map_neg, ContinuousLinearMap.neg_apply, h.aOp_skew (aOp G W u) v, neg_neg]

theorem pOp_symm (u v : E) : G (pOp G W u) v = G u (pOp G W v) := by
  rw [h.apply_pOp, h.symm u, h.apply_pOp, h.symm]

theorem pOp_pos {u : E} (hu : u ≠ 0) : 0 < G (pOp G W u) u := by
  rw [h.apply_pOp]
  exact h.pos _ (h.aOp_ne_zero hu)

theorem isUnit_q (θ : ℝ) :
    IsUnit (cos θ ^ 2 • pOp G W + sin θ ^ 2 • (1 : E →L[ℝ] E)) := by
  set T : E →L[ℝ] E := cos θ ^ 2 • pOp G W + sin θ ^ 2 • (1 : E →L[ℝ] E) with hT
  have hker : ∀ u, T u = 0 → u = 0 := by
    intro u h0
    by_contra hu
    have h1 : G (T u) u = cos θ ^ 2 * G (pOp G W u) u + sin θ ^ 2 * G u u := by
      have h2 : T u = cos θ ^ 2 • pOp G W u + sin θ ^ 2 • u := rfl
      rw [h2, map_add, map_smul, map_smul]
      rfl
    have h3 : 0 < cos θ ^ 2 * G (pOp G W u) u + sin θ ^ 2 * G u u := by
      rcases eq_or_ne (sin θ) 0 with h4 | h4
      · have h5 : cos θ ^ 2 = 1 := by
          have h6 := sin_sq_add_cos_sq θ
          rw [h4] at h6
          simpa using h6
        rw [h4, h5]
        simpa using h.pOp_pos hu
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (h.pOp_pos hu).le)
          (mul_pos (by positivity) (h.pos u hu))
    rw [← h1, h0, map_zero, ContinuousLinearMap.zero_apply] at h3
    exact lt_irrefl _ h3
  have inj : Function.Injective T.toLinearMap := by
    intro u v huv
    have h7 : T (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 huv
    exact sub_eq_zero.1 (hker _ h7)
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap inj).toContinuousLinearEquiv
  have he : ∀ v, e v = T v := fun v => rfl
  refine ⟨⟨T, (e.symm : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
  · ext v
    change T (e.symm v) = v
    rw [← he]
    exact e.apply_symm_apply v
  · ext v
    change e.symm (T v) = v
    rw [← he]
    exact e.symm_apply_apply v

theorem isUnit_qMap : IsUnit (qMap (pOp G W)) := by
  have hu : ∀ θ : Angle, IsUnit (qMap (pOp G W) θ) := fun θ => h.isUnit_q θ
  have hc : Continuous fun θ => Ring.inverse (qMap (pOp G W) θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    obtain ⟨u, hu'⟩ := hu θ
    have h1 : ContinuousAt Ring.inverse (qMap (pOp G W) θ) :=
      hu' ▸ NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (g := Ring.inverse) h1 (qMap (pOp G W)).continuous.continuousAt
  refine ⟨⟨qMap (pOp G W), ⟨_, hc⟩, ?_, ?_⟩, rfl⟩
  · exact ContinuousMap.ext fun θ => Ring.mul_inverse_cancel _ (hu θ)
  · exact ContinuousMap.ext fun θ => Ring.inverse_mul_cancel _ (hu θ)

theorem inverse_qMap_apply (θ : Angle) :
    Ring.inverse (qMap (pOp G W)) θ = Ring.inverse (qMap (pOp G W) θ) := by
  have h1 : qMap (pOp G W) * Ring.inverse (qMap (pOp G W)) = 1 :=
    Ring.mul_inverse_cancel _ h.isUnit_qMap
  have h2 : qMap (pOp G W) θ * Ring.inverse (qMap (pOp G W)) θ = 1 :=
    congrArg (fun g : C(Angle, E →L[ℝ] E) => g θ) h1
  have h3 : IsUnit (qMap (pOp G W) θ) := h.isUnit_q θ
  calc Ring.inverse (qMap (pOp G W)) θ
      = (Ring.inverse (qMap (pOp G W) θ) * qMap (pOp G W) θ)
          * Ring.inverse (qMap (pOp G W)) θ := by
        rw [Ring.inverse_mul_cancel _ h3, one_mul]
    _ = Ring.inverse (qMap (pOp G W) θ) := by rw [mul_assoc, h2, mul_one]

theorem invSqrt_eigen {v : E} {μ : ℝ} (hμ : 0 < μ) (hv : pOp G W v = μ • v) :
    invSqrt (pOp G W) v = (√μ)⁻¹ • v := by
  have hE : ∀ t : ℝ, 0 < cos t ^ 2 * μ + sin t ^ 2 := by
    intro t
    rcases eq_or_ne (sin t) 0 with h0 | h0
    · have h1 : cos t ^ 2 = 1 := by
        have h2 := sin_sq_add_cos_sq t
        rw [h0] at h2
        simpa using h2
      rw [h0, h1]
      simpa using hμ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hμ.le) (by positivity)
  have hpt : ∀ t ∈ uIcc (0 : ℝ) (π / 2),
      extend (Ring.inverse (qMap (pOp G W))) t v = (cos t ^ 2 * μ + sin t ^ 2)⁻¹ • v := by
    intro t ht
    rw [uIcc_of_le half_pi_nonneg] at ht
    unfold extend
    rw [projIcc_of_mem half_pi_nonneg ht, h.inverse_qMap_apply, qMap_apply]
    set Q : E →L[ℝ] E := cos t ^ 2 • pOp G W + sin t ^ 2 • (1 : E →L[ℝ] E) with hQ
    have hQv : Q v = (cos t ^ 2 * μ + sin t ^ 2) • v := by
      have h1 : Q v = cos t ^ 2 • pOp G W v + sin t ^ 2 • v := rfl
      rw [h1, hv, smul_smul, add_smul]
    have h3 : Ring.inverse Q (Q v) = v := by
      have h4 := congrArg (fun T : E →L[ℝ] E => T v)
        (Ring.inverse_mul_cancel Q (h.isUnit_q t))
      exact h4
    rw [hQv, map_smul] at h3
    exact (eq_inv_smul_iff₀ (hE t).ne').2 h3
  have hint : IntervalIntegrable (extend (Ring.inverse (qMap (pOp G W))))
      MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
  have h5 : integ (Ring.inverse (qMap (pOp G W))) v = (π / 2 / √μ) • v := by
    rw [integ_apply, ContinuousLinearMap.intervalIntegral_apply hint,
      intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const,
      angle_integral hμ]
  unfold invSqrt
  rw [ContinuousLinearMap.smul_apply, h5, smul_smul]
  congr 1
  have h6 : √μ ≠ 0 := (sqrt_pos.2 hμ).ne'
  field_simp

/-- A `G`-orthonormal eigenbasis of `-A²`, with positive eigenvalues. -/
theorem eigenbasis :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E) (μ : Fin n → ℝ),
      (∀ i j, G (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, pOp G W (b i) = μ i • b i) ∧ ∀ i, 0 < μ i :=
  eigenbasis_aux h.symm h.pos h.pOp_symm fun _ hu => h.pOp_pos hu

theorem invSqrt_symm (x y : E) :
    G (invSqrt (pOp G W) x) y = G x (invSqrt (pOp G W) y) := by
  obtain ⟨n, b, μ, horth, heig, hμ⟩ := h.eigenbasis
  have hRb : ∀ i, invSqrt (pOp G W) (b i) = (√(μ i))⁻¹ • b i := fun i =>
    h.invSqrt_eigen (hμ i) (heig i)
  have h1 : ∀ i z, G (invSqrt (pOp G W) (b i)) z = G (b i) (invSqrt (pOp G W) z) := by
    intro i
    have h2 : (G (invSqrt (pOp G W) (b i))).toLinearMap
        = ((G (b i)).comp (invSqrt (pOp G W))).toLinearMap := by
      refine b.ext fun j => ?_
      change G (invSqrt (pOp G W) (b i)) (b j) = G (b i) (invSqrt (pOp G W) (b j))
      rw [hRb, hRb, map_smul, map_smul, ContinuousLinearMap.smul_apply, horth]
      split_ifs with hij
      · rw [hij]
      · simp
    exact fun z => LinearMap.congr_fun h2 z
  have h3 : ((G.flip y).comp (invSqrt (pOp G W))).toLinearMap
      = (G.flip (invSqrt (pOp G W) y)).toLinearMap := b.ext fun i => h1 i y
  exact LinearMap.congr_fun h3 x

theorem invSqrt_pos {v : E} (hv : v ≠ 0) : 0 < G v (invSqrt (pOp G W) v) := by
  obtain ⟨n, b, μ, horth, heig, hμ⟩ := h.eigenbasis
  have hRb : ∀ i, invSqrt (pOp G W) (b i) = (√(μ i))⁻¹ • b i := fun i =>
    h.invSqrt_eigen (hμ i) (heig i)
  have hcoord : ∀ i, G (b i) v = b.repr v i := by
    intro i
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, horth, if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, horth, if_neg (Ne.symm hj), smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : G v = ∑ i, b.repr v i • G (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul G _ _
  have hsum : G v (invSqrt (pOp G W) v) = ∑ i, (√(μ i))⁻¹ * (b.repr v i) ^ 2 := by
    rw [h2, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply, ← h.invSqrt_symm, hRb, map_smul,
      ContinuousLinearMap.smul_apply, hcoord, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsum]
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra h0
    push_neg at h0
    exact hv (b.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
  obtain ⟨i, hi⟩ := hex
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (sq_nonneg _)
  · have := sq_pos_of_ne_zero hi
    have := inv_pos.2 (sqrt_pos.2 (hμ i))
    positivity

/-- `R = (-A²)^{-1/2}` commutes with `A`. -/
theorem invSqrt_comm (u : E) :
    invSqrt (pOp G W) (aOp G W u) = aOp G W (invSqrt (pOp G W) u) := by
  obtain ⟨n, b, μ, horth, heig, hμ⟩ := h.eigenbasis
  have hRb : ∀ i, invSqrt (pOp G W) (b i) = (√(μ i))⁻¹ • b i := fun i =>
    h.invSqrt_eigen (hμ i) (heig i)
  have hRAb : ∀ i, invSqrt (pOp G W) (aOp G W (b i)) = (√(μ i))⁻¹ • aOp G W (b i) := by
    intro i
    refine h.invSqrt_eigen (hμ i) ?_
    have h1 : pOp G W (aOp G W (b i)) = aOp G W (pOp G W (b i)) := by
      change -(aOp G W (aOp G W (aOp G W (b i))))
        = aOp G W (-(aOp G W (aOp G W (b i))))
      rw [map_neg]
    rw [h1, heig, map_smul]
  have h2 : ((invSqrt (pOp G W)).comp (aOp G W)).toLinearMap
      = ((aOp G W).comp (invSqrt (pOp G W))).toLinearMap := by
    refine b.ext fun i => ?_
    change invSqrt (pOp G W) (aOp G W (b i)) = aOp G W (invSqrt (pOp G W) (b i))
    rw [hRAb, hRb, map_smul]
  exact LinearMap.congr_fun h2 u

theorem jOp_sq (v : E) : jOp G W (jOp G W v) = -v := by
  obtain ⟨n, b, μ, horth, heig, hμ⟩ := h.eigenbasis
  have hRb : ∀ i, invSqrt (pOp G W) (b i) = (√(μ i))⁻¹ • b i := fun i =>
    h.invSqrt_eigen (hμ i) (heig i)
  have hAA : ∀ u, aOp G W (aOp G W u) = -(pOp G W u) := fun u =>
    (neg_neg (aOp G W (aOp G W u))).symm
  have h2 : ((jOp G W).comp (jOp G W)).toLinearMap
      = (-(ContinuousLinearMap.id ℝ E)).toLinearMap := by
    refine b.ext fun i => ?_
    change aOp G W (invSqrt (pOp G W) (aOp G W (invSqrt (pOp G W) (b i)))) = -(b i)
    rw [h.invSqrt_comm, hAA, hRb, map_smul, hRb, smul_smul, map_smul, heig, smul_smul]
    have h1 : (√(μ i))⁻¹ * (√(μ i))⁻¹ * μ i = 1 := by
      rw [← mul_inv, mul_self_sqrt (hμ i).le, inv_mul_cancel₀ (hμ i).ne']
    rw [h1, one_smul]
  exact LinearMap.congr_fun h2 v

theorem jOp_eq (x : E) : jOp G W x = invSqrt (pOp G W) (aOp G W x) :=
  (h.invSqrt_comm x).symm

theorem jOp_compat (u v : E) : W (jOp G W u) (jOp G W v) = W u v := by
  have hsq : invSqrt (pOp G W) (aOp G W (jOp G W v)) = -v := by
    rw [← h.jOp_eq, h.jOp_sq]
  rw [← h.apply_aOp, h.aOp_skew, h.jOp_eq u, h.invSqrt_symm, hsq, map_neg, neg_neg,
    h.apply_aOp]

theorem jOp_tame {v : E} (hv : v ≠ 0) : 0 < W v (jOp G W v) := by
  rw [← h.apply_aOp, h.jOp_eq]
  exact h.invSqrt_pos (h.aOp_ne_zero hv)

/-- Naturality of the construction under a linear change of coordinates. -/
theorem jOp_conj {G' W' : E →L[ℝ] E →L[ℝ] ℝ} (T : E ≃L[ℝ] E)
    (hG : ∀ u v, G' u v = G (T u) (T v)) (hW : ∀ u v, W' u v = W (T u) (T v)) (v : E) :
    jOp G' W' (T.symm v) = T.symm (jOp G W v) := by
  have h' : Good G' W' :=
    { symm := fun u v => by rw [hG, hG, h.symm]
      pos := fun u hu => by
        rw [hG]
        exact h.pos _ fun h0 => hu (T.injective (by rw [h0, map_zero]))
      skew := fun u v => by rw [hW, hW, h.skew]
      nondeg := fun u hu => by
        apply T.injective
        rw [map_zero]
        refine h.nondeg _ fun w => ?_
        have h1 := hu (T.symm w)
        rwa [hW, T.apply_symm_apply] at h1 }
  have hA : ∀ x, aOp G' W' (T.symm x) = T.symm (aOp G W x) := by
    intro x
    have key : ∀ w, G' (aOp G' W' (T.symm x) - T.symm (aOp G W x)) w = 0 := by
      intro w
      rw [map_sub, ContinuousLinearMap.sub_apply, h'.apply_aOp, hG (T.symm _),
        T.apply_symm_apply, h.apply_aOp, hW, T.apply_symm_apply, sub_self]
    exact sub_eq_zero.1 (by_contra fun hne => (h'.pos _ hne).ne' (key _))
  have hP : ∀ x, pOp G' W' (T.symm x) = T.symm (pOp G W x) := fun x => by
    change -(aOp G' W' (aOp G' W' (T.symm x))) = T.symm (-(aOp G W (aOp G W x)))
    rw [hA, hA, map_neg]
  obtain ⟨n, b, μ, horth, heig, hμ⟩ := h.eigenbasis
  have h2 : ((jOp G' W').comp (T.symm : E →L[ℝ] E)).toLinearMap
      = ((T.symm : E →L[ℝ] E).comp (jOp G W)).toLinearMap := by
    refine b.ext fun i => ?_
    change aOp G' W' (invSqrt (pOp G' W') (T.symm (b i)))
      = T.symm (aOp G W (invSqrt (pOp G W) (b i)))
    have h1 : invSqrt (pOp G' W') (T.symm (b i)) = (√(μ i))⁻¹ • T.symm (b i) :=
      h'.invSqrt_eigen (hμ i) (by rw [hP, heig, map_smul])
    simp only [h1, h.invSqrt_eigen (hμ i) (heig i), map_smul, hA]
  exact LinearMap.congr_fun h2 v

end Good

/-! ### Smooth dependence on parameters -/

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem contDiffOn_aOp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {G W : D → E →L[ℝ] E →L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G U) (hW : ContDiffOn ℝ ∞ W U)
    (hinv : ∀ y ∈ U, (G y).IsInvertible) :
    ContDiffOn ℝ ∞ (fun y => aOp (G y) (W y)) U := by
  have hi : ContDiffOn ℝ ∞ (fun y => (G y).inverse) U := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞
        (ContinuousLinearMap.inverse :
          (E →L[ℝ] (E →L[ℝ] ℝ)) → ((E →L[ℝ] ℝ) →L[ℝ] E)) (G y) :=
      (hinv y hy).contDiffAt_map_inverse
    exact ContDiffAt.comp_contDiffWithinAt
      (g := (ContinuousLinearMap.inverse :
        (E →L[ℝ] (E →L[ℝ] ℝ)) → ((E →L[ℝ] ℝ) →L[ℝ] E))) (f := G) y h1 (hG y hy)
  exact hi.clm_comp hW

set_option maxHeartbeats 2000000 in
theorem contDiff_qMap : ContDiff ℝ ∞ (qMap : (E →L[ℝ] E) → C(Angle, E →L[ℝ] E)) := by
  have h1 : ContDiff ℝ ∞ (fun P : E →L[ℝ] E => cosSq (E := E) P) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E)
      (F := C(Angle, E →L[ℝ] E)) (cosSq (E := E))
  have h2 : ContDiff ℝ ∞ (fun _ : E →L[ℝ] E => (sinSq : C(Angle, E →L[ℝ] E))) :=
    contDiff_const
  exact h1.add h2

set_option maxHeartbeats 2000000 in
theorem contDiffOn_invSqrt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {P : D → E →L[ℝ] E} (hP : ContDiffOn ℝ ∞ P U) (hunit : ∀ y ∈ U, IsUnit (qMap (P y))) :
    ContDiffOn ℝ ∞ (fun y => invSqrt (P y)) U := by
  have hQ : ContDiffOn ℝ ∞ (fun y => qMap (P y)) U :=
    (contDiff_qMap (E := E)).comp_contDiffOn hP
  have hI : ContDiffOn ℝ ∞ (fun y => Ring.inverse (qMap (P y))) U := by
    intro y hy
    obtain ⟨u, hu⟩ := hunit y hy
    have h1 : ContDiffAt ℝ ∞
        (Ring.inverse : C(Angle, E →L[ℝ] E) → C(Angle, E →L[ℝ] E)) (qMap (P y)) := by
      rw [← hu]
      exact contDiffAt_ring_inverse ℝ (R := C(Angle, E →L[ℝ] E)) u
    exact ContDiffAt.comp_contDiffWithinAt
      (g := (Ring.inverse : C(Angle, E →L[ℝ] E) → C(Angle, E →L[ℝ] E)))
      (f := fun y => qMap (P y)) y h1 (hQ y hy)
  exact ((integ (E := E)).contDiff.comp_contDiffOn hI).const_smul (2 / π)

theorem contDiffOn_jOp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {G W : D → E →L[ℝ] E →L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G U) (hW : ContDiffOn ℝ ∞ W U)
    (hgood : ∀ y ∈ U, Good (G y) (W y)) :
    ContDiffOn ℝ ∞ (fun y => jOp (G y) (W y)) U := by
  have hA : ContDiffOn ℝ ∞ (fun y => aOp (G y) (W y)) U :=
    contDiffOn_aOp hG hW fun y hy => (hgood y hy).isInvertible
  have hP : ContDiffOn ℝ ∞ (fun y => pOp (G y) (W y)) U := (hA.clm_comp hA).neg
  have hR : ContDiffOn ℝ ∞ (fun y => invSqrt (pOp (G y) (W y))) U :=
    contDiffOn_invSqrt hP fun y hy => (hgood y hy).isUnit_qMap
  exact hA.clm_comp hR

end ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
end
