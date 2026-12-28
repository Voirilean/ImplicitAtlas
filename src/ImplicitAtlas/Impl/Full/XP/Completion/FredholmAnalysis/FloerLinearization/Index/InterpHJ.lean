import ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Fiber
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps

/-!
# Smooth interpolation of Hamiltonian and almost complex structure paths

Given two admissible `FloerCylinderPath`s `P₀, P₁` between the same ends `(p, q)` on a
`FloerTarget T`, we construct:
1. A smooth 1-parameter family `interpPath P₀ P₁ : ℝ → FloerCylinderPath T p q` with
   `interpPath P₀ P₁ 0 = P₀` and `interpPath P₀ P₁ 1 = P₁`, using fiberwise polar decomposition
   (`CompatibleAlmostComplex.jOp`) to keep every `J` `σ`-compatible.
2. A uniform admissible weight `δ' > 0` (`δ' ≤ δ`) avoiding the asymptotic spectra of both ends
   along `t ∈ [0, 1]`, proved by deforming a fixed periodic unitary frame via `invSqrt`.
3. Continuity of `t ↦ (interpPath P₀ P₁ t, U)` in `FloerStage.standard T p q k δ' R`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology MeasureTheory Metric Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open scoped Manifold ContDiff RealInnerProductSpace

/-! ### Part 1: Inverse square root of a symmetric positive-definite operator -/

section PosInvSqrt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isUnit_q_of_pos {P : V →L[ℝ] V} (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) (θ : ℝ) :
    IsUnit (cos θ ^ 2 • P + sin θ ^ 2 • (1 : V →L[ℝ] V)) := by
  set T : V →L[ℝ] V := cos θ ^ 2 • P + sin θ ^ 2 • (1 : V →L[ℝ] V) with hT
  have hker : ∀ u, T u = 0 → u = 0 := by
    intro u h0
    by_contra hu
    have h1 : ⟪T u, u⟫ = cos θ ^ 2 * ⟪P u, u⟫ + sin θ ^ 2 * ⟪u, u⟫ := by
      have h2 : T u = cos θ ^ 2 • P u + sin θ ^ 2 • u := rfl
      rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have huu : 0 < ⟪u, u⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.2 hu))
    have h3 : 0 < cos θ ^ 2 * ⟪P u, u⟫ + sin θ ^ 2 * ⟪u, u⟫ := by
      rcases eq_or_ne (sin θ) 0 with h4 | h4
      · have h5 : cos θ ^ 2 = 1 := by
          have h6 := sin_sq_add_cos_sq θ
          rw [h4] at h6
          simpa using h6
        rw [h4, h5]
        simpa using hPpos u hu
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hPpos u hu).le)
          (mul_pos (by positivity) huu)
    rw [← h1, h0, inner_zero_left] at h3
    exact lt_irrefl _ h3
  have inj : Function.Injective T.toLinearMap := by
    intro u v huv
    have h7 : T (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 huv
    exact sub_eq_zero.1 (hker _ h7)
  let e : V ≃L[ℝ] V :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap inj).toContinuousLinearEquiv
  have he : ∀ v, e v = T v := fun _ => rfl
  refine ⟨⟨T, (e.symm : V →L[ℝ] V), ?_, ?_⟩, rfl⟩
  · ext v
    change T (e.symm v) = v
    rw [← he]
    exact e.apply_symm_apply v
  · ext v
    change e.symm (T v) = v
    rw [← he]
    exact e.symm_apply_apply v

private theorem isUnit_qMap_of_pos {P : V →L[ℝ] V} (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) :
    IsUnit (qMap P) := by
  have hu : ∀ θ : ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle,
      IsUnit (qMap P θ) := fun θ => isUnit_q_of_pos hPpos θ
  have hc : Continuous fun θ => Ring.inverse (qMap P θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    obtain ⟨u, hu'⟩ := hu θ
    have h1 : ContinuousAt Ring.inverse (qMap P θ) :=
      hu' ▸ NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (g := Ring.inverse) h1 (qMap P).continuous.continuousAt
  refine ⟨⟨qMap P, ⟨_, hc⟩, ?_, ?_⟩, rfl⟩
  · exact ContinuousMap.ext fun θ => Ring.mul_inverse_cancel _ (hu θ)
  · exact ContinuousMap.ext fun θ => Ring.inverse_mul_cancel _ (hu θ)

private theorem inverse_qMap_apply_of_pos {P : V →L[ℝ] V}
    (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫)
    (θ : ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle) :
    Ring.inverse (qMap P) θ = Ring.inverse (qMap P θ) := by
  have h1 : qMap P * Ring.inverse (qMap P) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_qMap_of_pos hPpos)
  have h2 : qMap P θ * Ring.inverse (qMap P) θ = 1 :=
    congrArg (fun g : C(ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, V →L[ℝ] V) =>
      g θ) h1
  have h3 : IsUnit (qMap P θ) := isUnit_q_of_pos hPpos θ
  calc Ring.inverse (qMap P) θ
      = (Ring.inverse (qMap P θ) * qMap P θ) * Ring.inverse (qMap P) θ := by
        rw [Ring.inverse_mul_cancel _ h3, one_mul]
    _ = Ring.inverse (qMap P θ) := by rw [mul_assoc, h2, mul_one]

private theorem invSqrt_eigen_of_pos {P : V →L[ℝ] V}
    (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) {v : V} {μ : ℝ} (hμ : 0 < μ) (hv : P v = μ • v) :
    invSqrt P v = (√μ)⁻¹ • v := by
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
      ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend
        (Ring.inverse (qMap P)) t v = (cos t ^ 2 * μ + sin t ^ 2)⁻¹ • v := by
    intro t ht
    rw [uIcc_of_le half_pi_nonneg] at ht
    unfold ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend
    rw [projIcc_of_mem half_pi_nonneg ht, inverse_qMap_apply_of_pos hPpos, qMap_apply]
    set Q : V →L[ℝ] V := cos t ^ 2 • P + sin t ^ 2 • (1 : V →L[ℝ] V) with hQ
    have hQv : Q v = (cos t ^ 2 * μ + sin t ^ 2) • v := by
      have h1 : Q v = cos t ^ 2 • P v + sin t ^ 2 • v := rfl
      rw [h1, hv, smul_smul, add_smul]
    have h3 : Ring.inverse Q (Q v) = v :=
      congrArg (fun T : V →L[ℝ] V => T v) (Ring.inverse_mul_cancel Q (isUnit_q_of_pos hPpos t))
    rw [hQv, _root_.map_smul] at h3
    exact (eq_inv_smul_iff₀ (hE t).ne').2 h3
  have hint : IntervalIntegrable
      (ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend (Ring.inverse (qMap P)))
      MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
  have h5 : integ (Ring.inverse (qMap P)) v = (π / 2 / √μ) • v := by
    rw [integ_apply, ContinuousLinearMap.intervalIntegral_apply hint,
      intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const,
      angle_integral hμ]
  unfold invSqrt
  rw [ContinuousLinearMap.smul_apply, h5, smul_smul]
  congr 1
  have h6 : √μ ≠ 0 := (sqrt_pos.2 hμ).ne'
  field_simp

private theorem invSqrt_pos_props {P : V →L[ℝ] V}
    (hPsym : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) :
    (∀ u v, ⟪P (invSqrt P u), invSqrt P v⟫ = ⟪u, v⟫) ∧ Function.Bijective (invSqrt P) := by
  have hT : P.toLinearMap.IsSymmetric := hPsym
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ V) rfl
  let μ := hT.eigenvalues (n := Module.finrank ℝ V) rfl
  have heig : ∀ i, P (b i) = μ i • b i := fun i =>
    hT.apply_eigenvectorBasis (n := Module.finrank ℝ V) rfl i
  have horth : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have hμ : ∀ i, 0 < μ i := by
    intro i
    have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
    have h1 : ⟪P (b i), b i⟫ = μ i := by
      rw [heig i, real_inner_smul_left, horth i i, if_pos rfl, mul_one]
    rw [← h1]
    exact hPpos _ hbi
  have hRb : ∀ i, invSqrt P (b i) = (√(μ i))⁻¹ • b i := fun i =>
    invSqrt_eigen_of_pos hPpos (hμ i) (heig i)
  have hmet : ∀ u v, ⟪P (invSqrt P u), invSqrt P v⟫ = ⟪u, v⟫ := by
    intro u v
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, _root_.map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hRb j, hRb i, _root_.map_smul, heig j, smul_smul, real_inner_smul_left,
      real_inner_smul_right, horth j i]
    split_ifs with hji
    · subst hji
      have h1 : (√(μ j))⁻¹ * ((√(μ j))⁻¹ * μ j) = 1 := by
        have hs : √(μ j) ≠ 0 := (sqrt_pos.2 (hμ j)).ne'
        have hsq : √(μ j) * √(μ j) = μ j := mul_self_sqrt (hμ j).le
        rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (hμ j).ne']
      rw [mul_one, mul_one, mul_comm ((√(μ j))⁻¹ * μ j), h1, mul_one]
    · simp
  have hinj : Function.Injective (invSqrt P).toLinearMap := by
    intro u v huv
    have h0 : invSqrt P (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 huv
    have h1 := hmet (u - v) (u - v)
    rw [h0, map_zero, inner_zero_left] at h1
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h1.symm)
  exact ⟨hmet, hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end PosInvSqrt

/-! ### Part 2: Smooth `σ`-compatible interpolation of almost complex structures -/

section InterpJ

variable {T : FloerTarget}

private def bilinToCLM (B : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  letI := T.σ.finite
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (T.E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T.E →L[ℝ] ℝ)).toLinearMap ∘ₗ B)

private theorem bilinToCLM_apply (B : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ) (u v : T.E) :
    bilinToCLM (T := T) B u v = B u v := rfl

private theorem compat_metric_symm {J : AlmostComplexStructure T.I T.M}
    (hJ : T.σ.IsCompatibleWith J) (x : T.M) (u v : T.E) :
    T.σ.omega x u (J.endo x v) = T.σ.omega x v (J.endo x u) := by
  have h1 := hJ.2 x u (J.endo x v)
  rw [J.sq x v, map_neg] at h1
  rw [← h1, T.σ.skew x (J.endo x u) v, neg_neg]

private def endoCLM (J : AlmostComplexStructure T.I T.M) (x : T.M) : T.E →L[ℝ] T.E :=
  J.endo x

/-- Fiberwise Riemannian metric interpolating between `J₀` and `J₁` via `Real.smoothTransition`. -/
private def interpMetric (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M) (x : T.M) :
    T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  (1 - Real.smoothTransition t) •
      (bilinToCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM (T := T) J₀ x) +
    Real.smoothTransition t •
      (bilinToCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM (T := T) J₁ x)

private theorem interpMetric_apply (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M)
    (x : T.M) (u v : T.E) :
    interpMetric (T := T) t J₀ J₁ x u v =
      (1 - Real.smoothTransition t) * T.σ.omega x u (J₀.endo x v) +
        Real.smoothTransition t * T.σ.omega x u (J₁.endo x v) := rfl

private theorem interpMetric_good (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) :
    Good (interpMetric (T := T) t J₀ J₁ x) (bilinToCLM (T := T) (T.σ.omega x)) := by
  refine ⟨fun u v => ?_, fun u hu => ?_, fun u v => T.σ.skew x u v, fun u hu => ?_⟩
  · rw [interpMetric_apply, interpMetric_apply, compat_metric_symm h₀, compat_metric_symm h₁]
  · rw [interpMetric_apply]
    have hχ0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have hχ1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have hp0 : 0 < T.σ.omega x u (J₀.endo x u) := h₀.1 x u hu
    have hp1 : 0 < T.σ.omega x u (J₁.endo x u) := h₁.1 x u hu
    by_cases hlt : Real.smoothTransition t < 1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hp0) (mul_nonneg hχ0 hp1.le)
    · have heq : Real.smoothTransition t = 1 := le_antisymm hχ1 (not_lt.1 hlt)
      rw [heq, sub_self, zero_mul, zero_add, one_mul]
      exact hp1
  · exact T.σ.nondegenerate x u hu

/-- Pointwise `σ`-compatible complex structure interpolating between `J₀` and `J₁`. -/
def interpJEndo (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M) (x : T.M) : T.E →L[ℝ] T.E :=
  letI := T.σ.finite
  letI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  jOp (interpMetric (T := T) t J₀ J₁ x) (bilinToCLM (T := T) (T.σ.omega x))

private theorem jOp_of_compat {J : AlmostComplexStructure T.I T.M}
    (hJ : T.σ.IsCompatibleWith J) (x : T.M) :
    letI := T.σ.finite
    letI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
    let G : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
      (bilinToCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM (T := T) J x)
    let W : T.E →L[ℝ] T.E →L[ℝ] ℝ := bilinToCLM (T := T) (T.σ.omega x)
    jOp G W = endoCLM (T := T) J x := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  intro G W
  have hGapp : ∀ u v : T.E, G u v = T.σ.omega x u (J.endo x v) := fun _ _ => rfl
  have hgood : Good G W :=
    ⟨fun u v => by rw [hGapp, hGapp]; exact compat_metric_symm hJ x u v,
      fun u hu => by rw [hGapp]; exact hJ.1 x u hu,
      fun u v => T.σ.skew x u v, fun u hu => T.σ.nondegenerate x u hu⟩
  have hA : aOp G W = endoCLM (T := T) J x := by
    ext u
    have hdiff : ∀ w : T.E, G (aOp G W u - endoCLM (T := T) J x u) w = 0 := by
      intro w
      rw [map_sub, ContinuousLinearMap.sub_apply, hgood.apply_aOp, hGapp]
      change T.σ.omega x u w - T.σ.omega x (J.endo x u) (J.endo x w) = 0
      rw [hJ.2 x u w, sub_self]
    exact sub_eq_zero.1 (by_contra fun hne => (hgood.pos _ hne).ne' (hdiff _))
  have hP : pOp G W = 1 := by
    ext u
    change -(aOp G W (aOp G W u)) = u
    rw [hA]
    change -(J.endo x (J.endo x u)) = u
    rw [J.sq x u, neg_neg]
  ext u
  change aOp G W (invSqrt (pOp G W) u) = endoCLM (T := T) J x u
  have hR : invSqrt (pOp G W) u = u := by
    have h1 := hgood.invSqrt_eigen one_pos (v := u) (by rw [hP]; simp)
    simpa using h1
  rw [hR, hA]

private theorem interpJEndo_zero {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (x : T.M) :
    interpJEndo (T := T) 0 J₀ J₁ x = J₀.endo x := by
  have h0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hmet : interpMetric (T := T) 0 J₀ J₁ x =
      (bilinToCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM (T := T) J₀ x) := by
    ext u v
    simp [interpMetric_apply, h0, bilinToCLM_apply, endoCLM]
    rfl
  unfold interpJEndo
  rw [hmet]
  exact jOp_of_compat h₀ x

private theorem interpJEndo_one {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) :
    interpJEndo (T := T) 1 J₀ J₁ x = J₁.endo x := by
  have h1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hmet : interpMetric (T := T) 1 J₀ J₁ x =
      (bilinToCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM (T := T) J₁ x) := by
    ext u v
    simp [interpMetric_apply, h1, bilinToCLM_apply, endoCLM]
    rfl
  unfold interpJEndo
  rw [hmet]
  exact jOp_of_compat h₁ x

private theorem interpJEndo_sq (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) (v : T.E) :
    interpJEndo (T := T) t J₀ J₁ x (interpJEndo (T := T) t J₀ J₁ x v) = -v := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  exact (interpMetric_good t h₀ h₁ x).jOp_sq v

private theorem interpJEndo_tame (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) {v : T.E}
    (hv : v ≠ 0) :
    0 < T.σ.omega x v (interpJEndo (T := T) t J₀ J₁ x v) := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  exact (interpMetric_good t h₀ h₁ x).jOp_tame hv

private theorem interpJEndo_compat (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) (u v : T.E) :
    T.σ.omega x (interpJEndo (T := T) t J₀ J₁ x u) (interpJEndo (T := T) t J₀ J₁ x v) =
      T.σ.omega x u v := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  exact (interpMetric_good t h₀ h₁ x).jOp_compat u v

/-- Chart expression of a parameterized family of `AlmostComplexStructure`s on `(extChartAt T.I x₀).target`. -/
private def acChartCLM {D : Type*} (J : D → AlmostComplexStructure T.I T.M) (x₀ : T.M)
    (z : D × T.E) : T.E →L[ℝ] T.E :=
  let φ := extChartAt T.I x₀
  let y := φ.symm z.2
  (mfderiv T.I 𝓘(ℝ, T.E) φ y).comp
    ((endoCLM (T := T) (J z.1) y).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2))

/-- Pullback of `T.σ.omega` to `(extChartAt T.I x₀).target` as a continuous bilinear map. -/
private def omegaChartCLM (x₀ : T.M) (y : T.E) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  let φ := extChartAt T.I x₀
  let Dψ : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I φ.symm y
  (bilinToCLM (T := T) (T.σ.omega (φ.symm y))).bilinearComp Dψ Dψ

private theorem contDiffOn_omegaChartCLM (x₀ : T.M) :
    ContDiffOn ℝ ∞ (omegaChartCLM (T := T) x₀) (extChartAt T.I x₀).target := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  have hUo : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
  refine (T.σ.smooth x₀ a b).congr fun y hy => ?_
  change T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y a)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y b) =
    T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y a)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y b)
  rw [mfderivWithin_of_isOpen hUo hy]

/-- Smoothness of the chart matrix of a smooth `AlmostComplexStructure` family on `ℝ × M`. -/
private theorem contDiffOn_acChartCLM_of_smoothJ
    {J : ℝ → AlmostComplexStructure T.I T.M}
    (hJ : letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
        (fun z : ℝ × TangentBundle T.I T.M =>
          (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    (x₀ : T.M) :
    ContDiffOn ℝ ∞ (acChartCLM (T := T) J x₀) (univ ×ˢ (extChartAt T.I x₀).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set φ := extChartAt T.I x₀
  set U := φ.target
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  refine contDiffOn_clm_apply.2 fun v => ?_
  intro z₀ hz₀
  have hy₀ : z₀.2 ∈ U := hz₀.2
  have hq₀ : φ.symm z₀.2 ∈ φ.source := φ.map_target hy₀
  have hψ : ContMDiffAt 𝓘(ℝ, T.E) T.I ∞ φ.symm z₀.2 :=
    contMDiffAt_chart_symm (I := T.I) x₀ hy₀
  have hsec : ContMDiffAt 𝓘(ℝ, T.E) T.I.tangent ∞
      (fun y : T.E => (⟨φ.symm y, mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v⟩ : TangentBundle T.I T.M))
      z₀.2 := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hψ, ?_⟩
    have hsrc : ∀ᶠ y in 𝓝 z₀.2, φ.symm y ∈ φ.source :=
      hψ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hq₀)
    have htriv : ∀ᶠ y in 𝓝 z₀.2,
        (trivializationAt T.E (TangentSpace T.I) (φ.symm z₀.2)
          ⟨φ.symm y, mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v⟩).2 =
        fderiv ℝ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) y v := by
      have hsrc2 : ∀ᶠ y in 𝓝 z₀.2, φ.symm y ∈ (extChartAt T.I (φ.symm z₀.2)).source :=
        hψ.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (φ.symm z₀.2)).mem_nhds (mem_extChartAt_source _))
      filter_upwards [hsrc, hsrc2, hUo.mem_nhds hy₀] with y hy1 hy2 hyU
      rw [triv_snd T.I (φ.symm z₀.2) hy2]
      have hd1 : MDifferentiableAt 𝓘(ℝ, T.E) T.I φ.symm y :=
        (contMDiffAt_chart_symm (I := T.I) x₀ hyU).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I (φ.symm z₀.2)) (φ.symm y) :=
        mdifferentiableAt_chart (φ.symm z₀.2) hy2
      have hcomp := mfderiv_comp y hd2 hd1
      rw [mfderiv_eq_fderiv] at hcomp
      exact (DFunLike.congr_fun hcomp v).symm
    have hcomp_sm : ContDiffAt ℝ ∞ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) z₀.2 := by
      have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I (φ.symm z₀.2)) (φ.symm z₀.2) :=
        contMDiffAt_extChartAt
      exact (h1.comp z₀.2 hψ).contDiffAt
    have hfd : ContDiffAt ℝ ∞
        (fun y => fderiv ℝ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) y v) z₀.2 :=
      (hcomp_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hfd.contMDiffAt.congr_of_eventuallyEq htriv
  have hcompJ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) T.I.tangent ∞
      (fun z : ℝ × T.E =>
        (⟨φ.symm z.2, (J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩ :
          TangentBundle T.I T.M)) z₀ :=
    (hJ _).comp z₀ (contMDiffAt_fst.prod_mk (hsec.comp z₀ contMDiffAt_snd))
  have hres0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E) ∞
      (fun z : ℝ × T.E =>
        (trivializationAt T.E (TangentSpace T.I) x₀
          ⟨φ.symm z.2, (J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩).2) z₀ := by
    have hmem : (⟨φ.symm z₀.2, (J z₀.1).endo (φ.symm z₀.2)
        (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z₀.2 v)⟩ : TangentBundle T.I T.M) ∈
        (trivializationAt T.E (TangentSpace T.I) x₀).source := by
      change φ.symm z₀.2 ∈ (chartAt T.B x₀).source
      rwa [← extChartAt_source T.I]
    have htriv_sm : ContMDiffAt T.I.tangent (T.I.prod 𝓘(ℝ, T.E)) ∞
        (trivializationAt T.E (TangentSpace T.I) x₀)
        ⟨φ.symm z₀.2, (J z₀.1).endo (φ.symm z₀.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z₀.2 v)⟩ :=
      (trivializationAt T.E (TangentSpace T.I) x₀).contMDiffOn.contMDiffAt
        ((trivializationAt T.E (TangentSpace T.I) x₀).open_source.mem_nhds hmem)
    exact (htriv_sm.comp z₀ hcompJ).snd
  have hres : ContDiffAt ℝ ∞
      (fun z : ℝ × T.E =>
        (trivializationAt T.E (TangentSpace T.I) x₀
          ⟨φ.symm z.2, (J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩).2) z₀ := by
    rw [contMDiffAt_iff] at hres0
    have hmem_r : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) ∈ 𝓝 (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) z₀ z₀) := by
      simp [ModelWithCorners.range_prod]
    simpa [extChartAt_prod] using hres0.2.contDiffAt hmem_r
  refine (hres.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hnhds : ∀ᶠ z : ℝ × T.E in 𝓝 z₀, z.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hUo.mem_nhds hy₀)
  filter_upwards [hnhds] with z hz
  exact (triv_snd T.I x₀ (φ.map_target hz) _).symm

/-- Smoothness of a fixed `AlmostComplexStructure` that appears as a slice of a smooth family. -/
private theorem contDiffOn_acChartCLM_const_of_slice
    {J : ℝ → AlmostComplexStructure T.I T.M}
    (hJ : letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
        (fun z : ℝ × TangentBundle T.I T.M =>
          (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    {J₀ : AlmostComplexStructure T.I T.M} {s₀ : ℝ} (hs₀ : J s₀ = J₀) (x₀ : T.M) :
    ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun _ : ℝ => J₀) x₀)
      (univ ×ˢ (extChartAt T.I x₀).target) := by
  have h1 := contDiffOn_acChartCLM_of_smoothJ (T := T) hJ x₀
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E => (s₀, z.2))
      (univ ×ˢ (extChartAt T.I x₀).target) :=
    ((contDiff_const (c := s₀)).prod contDiff_snd).contDiffOn
  refine (h1.comp h2 fun z hz => ⟨mem_univ _, hz.2⟩).congr fun z _ => ?_
  simp only [acChartCLM, Function.comp_apply, hs₀]

private def interpJChartCLM {D : Type*} (J₀ J₁ : D → AlmostComplexStructure T.I T.M) (x₀ : T.M)
    (z : ℝ × D × T.E) : T.E →L[ℝ] T.E :=
  let φ := extChartAt T.I x₀
  let y := φ.symm z.2.2
  (mfderiv T.I 𝓘(ℝ, T.E) φ y).comp
    ((interpJEndo (T := T) z.1 (J₀ z.2.1) (J₁ z.2.1) y).comp
      (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2))

/-- Joint smoothness in `(t, d, y)` of the chart matrix of `interpJEndo t (J₀ d) (J₁ d)`. -/
private theorem contDiffOn_interpJ_chart
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {J₀ J₁ : D → AlmostComplexStructure T.I T.M}
    (h₀ : ∀ d, T.σ.IsCompatibleWith (J₀ d)) (h₁ : ∀ d, T.σ.IsCompatibleWith (J₁ d))
    (x₀ : T.M)
    (hsm₀ : ContDiffOn ℝ ∞ (acChartCLM (T := T) J₀ x₀) (univ ×ˢ (extChartAt T.I x₀).target))
    (hsm₁ : ContDiffOn ℝ ∞ (acChartCLM (T := T) J₁ x₀) (univ ×ˢ (extChartAt T.I x₀).target)) :
    ContDiffOn ℝ ∞ (interpJChartCLM (T := T) J₀ J₁ x₀)
      ((univ : Set ℝ) ×ˢ ((univ : Set D) ×ˢ (extChartAt T.I x₀).target)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  set φ := extChartAt T.I x₀
  set U := φ.target
  set Vset : Set (ℝ × D × T.E) := univ ×ˢ (univ ×ˢ U)
  let W₀ : ℝ × D × T.E → T.E →L[ℝ] T.E →L[ℝ] ℝ := fun z => omegaChartCLM (T := T) x₀ z.2.2
  let G₀ : ℝ × D × T.E → T.E →L[ℝ] T.E →L[ℝ] ℝ := fun z =>
    (1 - Real.smoothTransition z.1) •
      (W₀ z).bilinearComp (ContinuousLinearMap.id ℝ T.E) (acChartCLM (T := T) J₀ x₀ z.2) +
    Real.smoothTransition z.1 •
      (W₀ z).bilinearComp (ContinuousLinearMap.id ℝ T.E) (acChartCLM (T := T) J₁ x₀ z.2)
  have hW₀ : ContDiffOn ℝ ∞ W₀ Vset :=
    (contDiffOn_omegaChartCLM (T := T) x₀).comp
      (contDiff_snd.comp contDiff_snd).contDiffOn (fun _ hz => hz.2.2)
  have hsm₀' : ContDiffOn ℝ ∞ (fun z : ℝ × D × T.E => acChartCLM (T := T) J₀ x₀ z.2) Vset :=
    hsm₀.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hsm₁' : ContDiffOn ℝ ∞ (fun z : ℝ × D × T.E => acChartCLM (T := T) J₁ x₀ z.2) Vset :=
    hsm₁.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hχ : ContDiffOn ℝ ∞ (fun z : ℝ × D × T.E => Real.smoothTransition z.1) Vset :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hG₀ : ContDiffOn ℝ ∞ G₀ Vset := by
    refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
    have h0' : ContDiffOn ℝ ∞ (fun z : ℝ × D × T.E =>
        W₀ z a (acChartCLM (T := T) J₀ x₀ z.2 b)) Vset :=
      (hW₀.clm_apply contDiffOn_const).clm_apply (hsm₀'.clm_apply contDiffOn_const)
    have h1' : ContDiffOn ℝ ∞ (fun z : ℝ × D × T.E =>
        W₀ z a (acChartCLM (T := T) J₁ x₀ z.2 b)) Vset :=
      (hW₀.clm_apply contDiffOn_const).clm_apply (hsm₁'.clm_apply contDiffOn_const)
    exact ((contDiffOn_const.sub hχ).mul h0').add (hχ.mul h1')
  have hGood₀ : ∀ z ∈ Vset, Good (G₀ z) (W₀ z) := by
    intro z hz
    have hyU : z.2.2 ∈ U := hz.2.2
    have hq : φ.symm z.2.2 ∈ φ.source := φ.map_target hyU
    let L : T.E ≃L[ℝ] T.E := (chartEquiv T.I x₀ hq).symm
    have hL : ∀ v, L v = mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 v := by
      intro v
      change mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (φ.symm z.2.2)) v = _
      rw [φ.right_inv hyU]
    have hLs : ∀ v, L.symm v = mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2) v := fun _ => rfl
    have hW : ∀ a b, W₀ z a b = bilinToCLM (T := T) (T.σ.omega (φ.symm z.2.2)) (L a) (L b) :=
      fun a b => by simp only [W₀, omegaChartCLM, hL]; rfl
    have hG : ∀ a b, G₀ z a b =
        interpMetric (T := T) z.1 (J₀ z.2.1) (J₁ z.2.1) (φ.symm z.2.2) (L a) (L b) := by
      intro a b
      simp only [G₀, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        interpMetric_apply, hW, acChartCLM, ContinuousLinearMap.comp_apply, endoCLM]
      have hLL : ∀ w, L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2) w) = w := fun w => by
        rw [← hLs]; exact L.apply_symm_apply w
      change (1 - Real.smoothTransition z.1) *
          T.σ.omega (φ.symm z.2.2) (L a)
            (L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2)
              ((J₀ z.2.1).endo (φ.symm z.2.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 b)))) +
        Real.smoothTransition z.1 *
          T.σ.omega (φ.symm z.2.2) (L a)
            (L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2)
              ((J₁ z.2.1).endo (φ.symm z.2.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 b)))) = _
      rw [hLL, hLL, ← hL b]
    have hgood := interpMetric_good (T := T) z.1 (h₀ z.2.1) (h₁ z.2.1) (φ.symm z.2.2)
    refine ⟨fun a b => by rw [hG, hG, hgood.symm], fun a ha => ?_,
      fun a b => by rw [hW, hW, hgood.skew], fun a ha => ?_⟩
    · rw [hG]
      exact hgood.pos _ fun h0 => ha (L.injective (by rw [h0, map_zero]))
    · apply L.injective
      rw [map_zero]
      refine hgood.nondeg _ fun w => ?_
      have h1 := ha (L.symm w)
      rwa [hW, L.apply_symm_apply] at h1
  have hjOp : ContDiffOn ℝ ∞ (fun z => jOp (G₀ z) (W₀ z)) Vset :=
    contDiffOn_jOp hG₀ hW₀ hGood₀
  refine hjOp.congr fun z hz => ?_
  have hyU : z.2.2 ∈ U := hz.2.2
  have hq : φ.symm z.2.2 ∈ φ.source := φ.map_target hyU
  let L : T.E ≃L[ℝ] T.E := (chartEquiv T.I x₀ hq).symm
  have hL : ∀ v, L v = mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 v := by
    intro v
    change mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (φ.symm z.2.2)) v = _
    rw [φ.right_inv hyU]
  have hLs : ∀ v, L.symm v = mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2) v := fun _ => rfl
  have hW : ∀ a b, W₀ z a b = bilinToCLM (T := T) (T.σ.omega (φ.symm z.2.2)) (L a) (L b) :=
    fun a b => by simp only [W₀, omegaChartCLM, hL]; rfl
  have hG : ∀ a b, G₀ z a b =
      interpMetric (T := T) z.1 (J₀ z.2.1) (J₁ z.2.1) (φ.symm z.2.2) (L a) (L b) := by
    intro a b
    simp only [G₀, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      interpMetric_apply, hW, acChartCLM, ContinuousLinearMap.comp_apply, endoCLM]
    have hLL : ∀ w, L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2) w) = w := fun w => by
      rw [← hLs]; exact L.apply_symm_apply w
    change (1 - Real.smoothTransition z.1) *
        T.σ.omega (φ.symm z.2.2) (L a)
          (L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2)
            ((J₀ z.2.1).endo (φ.symm z.2.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 b)))) +
      Real.smoothTransition z.1 *
        T.σ.omega (φ.symm z.2.2) (L a)
          (L (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2)
            ((J₁ z.2.1).endo (φ.symm z.2.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 b)))) = _
    rw [hLL, hLL, ← hL b]
  have hgood := interpMetric_good (T := T) z.1 (h₀ z.2.1) (h₁ z.2.1) (φ.symm z.2.2)
  ext v
  have hconj := hgood.jOp_conj L hG hW (L v)
  rw [L.symm_apply_apply] at hconj
  change mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm z.2.2)
      (interpJEndo (T := T) z.1 (J₀ z.2.1) (J₁ z.2.1) (φ.symm z.2.2)
        (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2.2 v)) = jOp (G₀ z) (W₀ z) v
  rw [← hL v, ← hLs]
  exact hconj.symm

/-- From chart smoothness of a family `J : ℝ → AlmostComplexStructure T.I T.M` on every chart,
deduce `ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞`. -/
private theorem contMDiff_of_acChartCLM
    (J : ℝ → AlmostComplexStructure T.I T.M)
    (hchart : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) J x₀) (univ ×ˢ (extChartAt T.I x₀).target)) :
    letI := T.σ.manifold
    ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
      (fun z : ℝ × TangentBundle T.I T.M =>
        (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  intro z₀
  set x₀ : T.M := z₀.2.1
  set φ := extChartAt T.I x₀
  set U := φ.target
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiffAt_proj (TangentSpace T.I)).comp (f := Prod.snd) z₀ contMDiffAt_snd, ?_⟩
  have htriv_id : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) 𝓘(ℝ, T.E) ∞
      (fun z : ℝ × TangentBundle T.I T.M =>
        (trivializationAt T.E (TangentSpace T.I) x₀ z.2).2) z₀ := by
    have h1 : ContMDiffAt T.I.tangent T.I.tangent ∞
        (id : TangentBundle T.I T.M → TangentBundle T.I T.M) z₀.2 := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at h1
    exact h1.2.comp z₀ contMDiffAt_snd
  have hbase : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) ∞
      (fun z : ℝ × TangentBundle T.I T.M => (z.1, φ z.2.1)) z₀ := by
    refine contMDiffAt_fst.prod_mk ?_
    have hφ : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ x₀ := contMDiffAt_extChartAt
    exact hφ.comp z₀
      ((Bundle.contMDiffAt_proj (TangentSpace T.I)).comp (f := Prod.snd) z₀ contMDiffAt_snd)
  have hmat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E →L[ℝ] T.E) ∞
      (acChartCLM (T := T) J x₀) (z₀.1, φ x₀) := by
    have hf : ContDiffAt ℝ ∞ (acChartCLM (T := T) J x₀) (z₀.1, φ x₀) :=
      (hchart x₀).contDiffAt ((isOpen_univ.prod hUo).mem_nhds (x := (z₀.1, φ x₀))
        ⟨mem_univ _, mem_extChartAt_target (I := T.I) x₀⟩)
    rw [contMDiffAt_iff]
    exact ⟨hf.continuousAt, by simpa [extChartAt_prod] using hf.contDiffWithinAt⟩
  have hsrc : ∀ᶠ z : ℝ × TangentBundle T.I T.M in 𝓝 z₀, z.2.1 ∈ φ.source := by
    have hc : ContinuousAt (fun z : ℝ × TangentBundle T.I T.M => z.2.1) z₀ :=
      (FiberBundle.continuous_proj T.E (TangentSpace T.I)).continuousAt.comp continuousAt_snd
    exact hc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  refine ((hmat.comp z₀ hbase).clm_apply htriv_id).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with z hz
  rw [triv_snd T.I x₀ hz, triv_snd T.I x₀ hz]
  change mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 ((J z.1).endo z.2.1 z.2.2) =
    mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ z.2.1))
      ((J z.1).endo (φ.symm (φ z.2.1))
        (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ z.2.1) (mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 z.2.2)))
  have hback : φ.symm (φ z.2.1) = z.2.1 := φ.left_inv hz
  have hid : mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ z.2.1) (mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 z.2.2) =
      z.2.2 := (chartEquiv T.I x₀ hz).symm_apply_apply z.2.2
  rw [hid, hback]

/-! ### Part 3: Smooth interpolation of `FloerCylinderPath` -/

private theorem almostComplexStructure_ext {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h : J₀.endo = J₁.endo) : J₀ = J₁ := by
  cases J₀; cases J₁; simp only [AlmostComplexStructure.mk.injEq]; exact h

private def interpAC (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    (hsm₀ : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun _ : ℝ => J₀) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target))
    (hsm₁ : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun _ : ℝ => J₁) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target)) : AlmostComplexStructure T.I T.M where
  manifold := T.σ.manifold
  finite := T.σ.finite
  endo := interpJEndo (T := T) t J₀ J₁
  sq := interpJEndo_sq t h₀ h₁
  smooth := fun Y hY => by
    haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
    haveI := T.σ.manifold
    haveI := T.σ.finite
    intro x₀
    set φ := extChartAt T.I x₀
    set U := φ.target
    have hUo : IsOpen U := isOpen_extChartAt_target x₀
    have hch : ContDiffOn ℝ ∞
        (fun z : ℝ × T.E => interpJChartCLM (T := T) (fun _ : ℝ => J₀) (fun _ : ℝ => J₁) x₀ (z.1, (0 : ℝ), z.2))
        (univ ×ˢ U) := by
      have h1 := contDiffOn_interpJ_chart (T := T) (D := ℝ)
        (J₀ := fun _ => J₀) (J₁ := fun _ => J₁) (fun _ => h₀) (fun _ => h₁)
        x₀ (hsm₀ x₀) (hsm₁ x₀)
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E => (z.1, (0 : ℝ), z.2)) (univ ×ˢ U) :=
        (contDiff_fst.prod ((contDiff_const (c := (0 : ℝ))).prod contDiff_snd)).contDiffOn
      exact h1.comp h2 fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hYv : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞
        (fun x : T.M => (trivializationAt T.E (TangentSpace T.I) x₀ ⟨x, Y x⟩).2) x₀ := by
      have h1 := hY x₀
      rw [Bundle.contMDiffAt_totalSpace] at h1
      exact h1.2
    have hmat : ContMDiffAt T.I 𝓘(ℝ, T.E →L[ℝ] T.E) ∞
        (fun x : T.M =>
          interpJChartCLM (T := T) (fun _ : ℝ => J₀) (fun _ : ℝ => J₁) x₀ (t, (0 : ℝ), φ x)) x₀ := by
      have h1 : ContDiffAt ℝ ∞
          (fun z : ℝ × T.E =>
            interpJChartCLM (T := T) (fun _ : ℝ => J₀) (fun _ : ℝ => J₁) x₀ (z.1, (0 : ℝ), z.2))
          (t, φ x₀) :=
        hch.contDiffAt ((isOpen_univ.prod hUo).mem_nhds (x := (t, φ x₀))
          ⟨mem_univ _, mem_extChartAt_target (I := T.I) x₀⟩)
      have h2 : ContDiffAt ℝ ∞
          (fun y : T.E =>
            interpJChartCLM (T := T) (fun _ : ℝ => J₀) (fun _ : ℝ => J₁) x₀ (t, (0 : ℝ), y))
          (φ x₀) :=
        h1.comp (φ x₀) (contDiffAt_const.prod contDiffAt_id)
      exact h2.contMDiffAt.comp x₀ contMDiffAt_extChartAt
    have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source :=
      (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
    refine (hmat.clm_apply hYv).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with x hx
    rw [triv_snd T.I x₀ hx, triv_snd T.I x₀ hx]
    have hback : φ.symm (φ x) = x := φ.left_inv hx
    have hid : mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) (mfderiv T.I 𝓘(ℝ, T.E) φ x (Y x)) =
        Y x := (chartEquiv T.I x₀ hx).symm_apply_apply (Y x)
    change mfderiv T.I 𝓘(ℝ, T.E) φ x (interpJEndo (T := T) t J₀ J₁ x (Y x)) =
      mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ x))
        (interpJEndo (T := T) t J₀ J₁ (φ.symm (φ x))
          (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) (mfderiv T.I 𝓘(ℝ, T.E) φ x (Y x))))
    rw [hid, hback]

private theorem interpAC_compatible (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    (hsm₀ : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun _ : ℝ => J₀) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target))
    (hsm₁ : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun _ : ℝ => J₁) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target)) :
    T.σ.IsCompatibleWith (interpAC t h₀ h₁ hsm₀ hsm₁) :=
  ⟨fun x _ hv => interpJEndo_tame t h₀ h₁ x hv, fun x u v => interpJEndo_compat t h₀ h₁ x u v⟩

private theorem floerCylinderPath_atMinus_compat {p q : FloerEnd T} (P : FloerCylinderPath T p q) :
    ∃ s₀ : ℝ, P.J s₀ = P.minus ∧ T.σ.IsCompatibleWith P.minus := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 P.atMinus
  have h := (ha a le_rfl).2
  exact ⟨a, h, h ▸ P.compatible a⟩

private theorem floerCylinderPath_atPlus_compat {p q : FloerEnd T} (P : FloerCylinderPath T p q) :
    ∃ s₀ : ℝ, P.J s₀ = P.plus ∧ T.σ.IsCompatibleWith P.plus := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 P.atPlus
  have h := (hb b le_rfl).2
  exact ⟨b, h, h ▸ P.compatible b⟩

/-- Smooth 1-parameter interpolation between two `FloerCylinderPath`s with the same ends `(p, q)`. -/
def interpPath {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) (t : ℝ) :
    FloerCylinderPath T p q :=
  let hmin₀ := floerCylinderPath_atMinus_compat P₀
  let hmin₁ := floerCylinderPath_atMinus_compat P₁
  let hpls₀ := floerCylinderPath_atPlus_compat P₀
  let hpls₁ := floerCylinderPath_atPlus_compat P₁
  let Jfam : ℝ → AlmostComplexStructure T.I T.M := fun s =>
    interpAC t (P₀.compatible s) (P₁.compatible s)
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₀.smoothJ (s₀ := s) rfl x₀)
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₁.smoothJ (s₀ := s) rfl x₀)
  { H := fun s x θ =>
      (1 - Real.smoothTransition t) * P₀.H s x θ + Real.smoothTransition t * P₁.H s x θ
    smoothH := by
      haveI := T.σ.manifold
      exact (contMDiff_const.mul P₀.smoothH).add (contMDiff_const.mul P₁.smoothH)
    J := Jfam
    smoothJ := by
      refine contMDiff_of_acChartCLM (T := T) Jfam fun x₀ => ?_
      have h1 := contDiffOn_interpJ_chart (T := T) (D := ℝ)
        (J₀ := P₀.J) (J₁ := P₁.J) P₀.compatible P₁.compatible x₀
        (contDiffOn_acChartCLM_of_smoothJ P₀.smoothJ x₀)
        (contDiffOn_acChartCLM_of_smoothJ P₁.smoothJ x₀)
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E => (t, z.1, z.2))
          (univ ×ˢ (extChartAt T.I x₀).target) :=
        ((contDiff_const (c := t)).prod (contDiff_fst.prod contDiff_snd)).contDiffOn
      exact h1.comp h2 fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩
    compatible := fun s => interpAC_compatible t (P₀.compatible s) (P₁.compatible s) _ _
    minus := interpAC t hmin₀.choose_spec.2 hmin₁.choose_spec.2
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hmin₀.choose_spec.1 x₀)
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hmin₁.choose_spec.1 x₀)
    plus := interpAC t hpls₀.choose_spec.2 hpls₁.choose_spec.2
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hpls₀.choose_spec.1 x₀)
      (fun x₀ => contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hpls₁.choose_spec.1 x₀)
    atMinus := by
      filter_upwards [P₀.atMinus, P₁.atMinus] with s hs₀ hs₁
      refine ⟨?_, ?_⟩
      · funext x θ
        rw [hs₀.1, hs₁.1]
        ring
      · refine almostComplexStructure_ext ?_
        funext x
        change interpJEndo (T := T) t (P₀.J s) (P₁.J s) x =
          interpJEndo (T := T) t P₀.minus P₁.minus x
        rw [hs₀.2, hs₁.2]
    atPlus := by
      filter_upwards [P₀.atPlus, P₁.atPlus] with s hs₀ hs₁
      refine ⟨?_, ?_⟩
      · funext x θ
        rw [hs₀.1, hs₁.1]
        ring
      · refine almostComplexStructure_ext ?_
        funext x
        change interpJEndo (T := T) t (P₀.J s) (P₁.J s) x =
          interpJEndo (T := T) t P₀.plus P₁.plus x
        rw [hs₀.2, hs₁.2] }

theorem interpPath_zero {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) :
    interpPath P₀ P₁ 0 = P₀ := by
  have h0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  cases P₀ with | mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀ =>
  dsimp only [interpPath]
  congr 1
  · funext s x θ; simp [h0]
  · funext s
    refine almostComplexStructure_ext ?_
    funext x
    exact interpJEndo_zero (comp₀ s) x
  · refine almostComplexStructure_ext ?_
    funext x
    have hmin₀ := floerCylinderPath_atMinus_compat
      (FloerCylinderPath.mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀)
    exact interpJEndo_zero hmin₀.choose_spec.2 x
  · refine almostComplexStructure_ext ?_
    funext x
    have hpls₀ := floerCylinderPath_atPlus_compat
      (FloerCylinderPath.mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀)
    exact interpJEndo_zero hpls₀.choose_spec.2 x

theorem interpPath_one {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) :
    interpPath P₀ P₁ 1 = P₁ := by
  have h1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  cases P₁ with | mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁ =>
  dsimp only [interpPath]
  congr 1
  · funext s x θ; simp [h1]
  · funext s
    refine almostComplexStructure_ext ?_
    funext x
    exact interpJEndo_one (comp₁ s) x
  · refine almostComplexStructure_ext ?_
    funext x
    have hmin₁ := floerCylinderPath_atMinus_compat
      (FloerCylinderPath.mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁)
    exact interpJEndo_one hmin₁.choose_spec.2 x
  · refine almostComplexStructure_ext ?_
    funext x
    have hpls₁ := floerCylinderPath_atPlus_compat
      (FloerCylinderPath.mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁)
    exact interpJEndo_one hpls₁.choose_spec.2 x

theorem interpPath_left {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) {R : ℕ}
    (h₀ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus)
    (h₁ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus)
    (t : ℝ) :
    ∀ s : ℝ, s ≤ -(R : ℝ) →
      (interpPath P₀ P₁ t).H s = q.H ∧ (interpPath P₀ P₁ t).J s = (interpPath P₀ P₁ t).minus := by
  intro s hs
  refine ⟨?_, ?_⟩
  · funext x θ
    change (1 - Real.smoothTransition t) * P₀.H s x θ +
        Real.smoothTransition t * P₁.H s x θ = q.H x θ
    rw [(h₀ s hs).1, (h₁ s hs).1]
    ring
  · refine almostComplexStructure_ext ?_
    funext x
    change interpJEndo (T := T) t (P₀.J s) (P₁.J s) x =
      interpJEndo (T := T) t P₀.minus P₁.minus x
    rw [(h₀ s hs).2, (h₁ s hs).2]

theorem interpPath_right {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) {R : ℕ}
    (h₀ : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus)
    (h₁ : ∀ s : ℝ, (R : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus)
    (t : ℝ) :
    ∀ s : ℝ, (R : ℝ) ≤ s →
      (interpPath P₀ P₁ t).H s = p.H ∧ (interpPath P₀ P₁ t).J s = (interpPath P₀ P₁ t).plus := by
  intro s hs
  refine ⟨?_, ?_⟩
  · funext x θ
    change (1 - Real.smoothTransition t) * P₀.H s x θ +
        Real.smoothTransition t * P₁.H s x θ = p.H x θ
    rw [(h₀ s hs).1, (h₁ s hs).1]
    ring
  · refine almostComplexStructure_ext ?_
    funext x
    change interpJEndo (T := T) t (P₀.J s) (P₁.J s) x =
      interpJEndo (T := T) t P₀.plus P₁.plus x
    rw [(h₀ s hs).2, (h₁ s hs).2]

/-! ### Part 4: Uniform spectral gap along a smooth family of compatible `J` -/

private theorem lp_norm_le_of_ae_mul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : OrbitL2 V} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ θ ∂orbitMeasure, ‖f θ‖ ≤ c * ‖g θ‖) :
    ‖f‖ ≤ c * ‖g‖ := by
  have h1 : ‖f‖ = (eLpNorm f 2 orbitMeasure).toReal := Lp.norm_def f
  have h2 : ‖c • g‖ = (eLpNorm (c • g) 2 orbitMeasure).toReal := Lp.norm_def (c • g)
  have h3 : eLpNorm f 2 orbitMeasure ≤ eLpNorm (c • g) 2 orbitMeasure := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [h, Lp.coeFn_smul c g] with θ hθ hsm
    rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    exact hθ
  calc ‖f‖ = (eLpNorm f 2 orbitMeasure).toReal := h1
    _ ≤ (eLpNorm (c • g) 2 orbitMeasure).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h3
    _ = ‖c • g‖ := h2.symm
    _ = c * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hc]

set_option maxHeartbeats 800000 in
/-- Helper: given a continuous family of unitary frames `Fr(t)` with continuous `C(t, θ)` and
`S(t, θ)`, every `t₀` has a neighborhood with a uniform spectral gap `g₀ > 0`. -/
private theorem local_gap_of_continuous_CS {p : FloerEnd T}
    (J : ℝ → AlmostComplexStructure T.I T.M)
    {n : ℕ} [hnt : Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hn : n = Module.finrank ℝ T.E)
    (Fr : ∀ t : ℝ, p.Frame (J t) n)
    (hFr_nd : ∀ t, (Fr t).nonDegenerate)
    (C S : ℝ × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC_cont : Continuous C) (hS_cont : Continuous S)
    (hC_apply : ∀ t θ v, C (t, θ) v = (Fr t).complex θ v)
    (hC_iso : ∀ t θ v, ‖C (t, θ) v‖ = ‖v‖)
    (hS_spec : ∀ t θ v,
      deriv (fun r => (Fr t).transport r v) θ = S (t, θ) ((Fr t).transport θ v))
    (t₀ : ℝ) :
    ∃ r₀ > 0, ∃ g₀ > 0, g₀ < 1 ∧ ∀ t ∈ Metric.ball t₀ r₀, p.avoids (J t) g₀ := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : SecondCountableTopology T.M := by
    haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
    haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M
  let V := EuclideanSpace ℝ (Fin n)
  have hb₀ := transportBijective T.I T.boundaryless (Fr t₀)
  obtain ⟨-, A₀, hA₀, -, hgap₀⟩ := spectralClaim T.I T.boundaryless (Fr t₀) hb₀
  obtain ⟨gap₀, hgap₀_spec, hbound₀⟩ := hgap₀ hnt (hFr_nd t₀)
  have hgap₀_pos : 0 < gap₀ := hgap₀_spec.1
  have hK_comp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (continuous_norm.comp hS_cont).continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hS_le : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ θ ∈ Icc (0 : ℝ) 1, ‖S (t, θ)‖ ≤ M := by
    intro t ht θ hθ
    have h1 := hM₀ (t, θ) ⟨ht, hθ⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  set ε₁ : ℝ := min (1 / 2) (gap₀ / (8 * (M + 1)))
  set ε₂ : ℝ := gap₀ / 8
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₂_pos : 0 < ε₂ := by positivity
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖C (t, θ) - C (t₀, θ)‖ < ε₁ ∧
        ‖(C (t, θ)).comp (S (t, θ)) - (C (t₀, θ)).comp (S (t₀, θ))‖ < ε₂ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hc1 : ContinuousAt (fun z : ℝ × ℝ => ‖C z - C (t₀, z.2)‖) (t₀, θ) :=
      continuous_norm.continuousAt.comp
        (hC_cont.continuousAt.sub
          (hC_cont.continuousAt.comp (continuousAt_const.prod continuousAt_snd)))
    have hCS_cont : Continuous (fun z : ℝ × ℝ => (C z).comp (S z)) :=
      hC_cont.clm_comp hS_cont
    have hc2 : ContinuousAt
        (fun z : ℝ × ℝ => ‖(C z).comp (S z) - (C (t₀, z.2)).comp (S (t₀, z.2))‖) (t₀, θ) :=
      continuous_norm.continuousAt.comp
        (hCS_cont.continuousAt.sub
          (hCS_cont.continuousAt.comp (continuousAt_const.prod continuousAt_snd)))
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (t₀, θ), ‖C z - C (t₀, z.2)‖ < ε₁ :=
      hc1.eventually (Iio_mem_nhds (by simpa using hε₁_pos))
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (t₀, θ),
        ‖(C z).comp (S z) - (C (t₀, z.2)).comp (S (t₀, z.2))‖ < ε₂ :=
      hc2.eventually (Iio_mem_nhds (by simpa using hε₂_pos))
    exact h1.and h2
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hev
  set r₀ : ℝ := min r₁ 1
  have hr₀_pos : 0 < r₀ := lt_min hr₁ one_pos
  refine ⟨r₀, hr₀_pos, min (gap₀ / 3) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun t ht => ?_⟩
  have ht_r1 : t ∈ Metric.ball t₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) ht
  have ht_Icc : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    have hdist : |t - t₀| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_lt_of_le (Metric.mem_ball.1 ht) (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.1 hdist).1], by linarith [(abs_lt.1 hdist).2]⟩
  have hclose := hr₁_sub ht_r1
  intro n' G' u a hu hgraph
  have hn' : n' = n := by
    have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n')) = Module.finrank ℝ T.E :=
      (G'.frame 0).toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace_fin] at h
    exact h.trans hn.symm
  subst hn'
  obtain ⟨u0, hu0, hgr⟩ := eigen_change T.boundaryless (Fr t) G' p.smooth u a hu hgraph
  obtain ⟨w, hw, hae⟩ := hgr
  have hCt₀_cont : Continuous (fun θ => C (t₀, θ)) :=
    hC_cont.comp (continuous_const.prod_mk continuous_id)
  have hCSt₀_cont : Continuous (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) :=
    (hC_cont.clm_comp hS_cont).comp (continuous_const.prod_mk continuous_id)
  let z₀ : OrbitL2 V := mulLp (fun θ => C (t₀, θ)) hCt₀_cont w -
    mulLp (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) hCSt₀_cont u0.val
  have hz₀_graph : (Fr t₀).graph u0.val z₀ := by
    refine ⟨w, hw, ?_⟩
    filter_upwards [Lp.coeFn_sub (mulLp (fun θ => C (t₀, θ)) hCt₀_cont w)
        (mulLp (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) hCSt₀_cont u0.val),
      coe_mulLp (fun θ => C (t₀, θ)) hCt₀_cont w,
      coe_mulLp (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) hCSt₀_cont u0.val] with θ hsub hm1 hm2
    obtain ⟨v, hv⟩ := (hb₀ θ).2 (u0.val θ)
    refine ⟨v, hv, ?_⟩
    rw [hsub, Pi.sub_apply, hm1, hm2, hS_spec t₀ θ v, hv, ← hC_apply t₀ θ]
    simp [map_sub]
  have hA₀u0 : A₀ u0 = z₀ := (hA₀.2 u0 z₀).mp hz₀_graph
  have hae_Icc : ∀ᵐ θ ∂orbitMeasure, θ ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => Ioc_subset_Icc_self hθ
  have hdiff_ae : ∀ᵐ θ ∂orbitMeasure,
      ‖(z₀ - a • u0.val) θ‖ ≤ (ε₁ * (|a| + M) + ε₂) * ‖u0.val θ‖ := by
    filter_upwards [hae, hae_Icc,
      Lp.coeFn_sub z₀ (a • u0.val),
      Lp.coeFn_sub (mulLp (fun θ => C (t₀, θ)) hCt₀_cont w)
        (mulLp (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) hCSt₀_cont u0.val),
      coe_mulLp (fun θ => C (t₀, θ)) hCt₀_cont w,
      coe_mulLp (fun θ => (C (t₀, θ)).comp (S (t₀, θ))) hCSt₀_cont u0.val,
      Lp.coeFn_smul a u0.val] with θ h1 hθIcc hsub1 hsub2 hm1 hm2 hsm
    obtain ⟨v, hv, hz⟩ := h1
    rw [hsm, Pi.smul_apply] at hz
    rw [hS_spec t θ v, hv, ← hC_apply t θ] at hz
    have hw_le : ‖w θ‖ ≤ (|a| + M) * ‖u0.val θ‖ := by
      have hiso := hC_iso t θ (w θ - S (t, θ) (u0.val θ))
      rw [← hz, norm_smul, Real.norm_eq_abs] at hiso
      have htri : ‖w θ‖ ≤ ‖w θ - S (t, θ) (u0.val θ)‖ + ‖S (t, θ) (u0.val θ)‖ := by
        have := norm_add_le (w θ - S (t, θ) (u0.val θ)) (S (t, θ) (u0.val θ))
        simpa using this
      have hSθ : ‖S (t, θ) (u0.val θ)‖ ≤ M * ‖u0.val θ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hS_le t ht_Icc θ hθIcc) (norm_nonneg _))
      linarith
    have hrewrite : (z₀ - a • u0.val) θ =
        (C (t₀, θ) - C (t, θ)) (w θ) -
          ((C (t₀, θ)).comp (S (t₀, θ)) - (C (t, θ)).comp (S (t, θ))) (u0.val θ) := by
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hm1, hm2, hsm, Pi.smul_apply, hz]
      simp [map_sub]
      abel
    rw [hrewrite]
    have hc1 : ‖C (t₀, θ) - C (t, θ)‖ ≤ ε₁ := by
      rw [norm_sub_rev]
      exact (hclose θ hθIcc).1.le
    have hc2 : ‖(C (t₀, θ)).comp (S (t₀, θ)) - (C (t, θ)).comp (S (t, θ))‖ ≤ ε₂ := by
      rw [norm_sub_rev]
      exact (hclose θ hθIcc).2.le
    have hb1 : ‖(C (t₀, θ) - C (t, θ)) (w θ)‖ ≤ ε₁ * ((|a| + M) * ‖u0.val θ‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hc1 hw_le (norm_nonneg _) hε₁_pos.le)
    have hb2 : ‖((C (t₀, θ)).comp (S (t₀, θ)) - (C (t, θ)).comp (S (t, θ))) (u0.val θ)‖ ≤
        ε₂ * ‖u0.val θ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
    have htri := norm_sub_le ((C (t₀, θ) - C (t, θ)) (w θ))
      (((C (t₀, θ)).comp (S (t₀, θ)) - (C (t, θ)).comp (S (t, θ))) (u0.val θ))
    nlinarith
  have hc_nn : 0 ≤ ε₁ * (|a| + M) + ε₂ := by positivity
  have hnorm_diff : ‖z₀ - a • u0.val‖ ≤ (ε₁ * (|a| + M) + ε₂) * ‖u0.val‖ :=
    lp_norm_le_of_ae_mul hc_nn hdiff_ae
  have hlb : gap₀ * ‖u0.val‖ ≤ ‖z₀‖ := by
    rw [← hA₀u0]; exact hbound₀ u0
  have hub : ‖z₀‖ ≤ |a| * ‖u0.val‖ + (ε₁ * (|a| + M) + ε₂) * ‖u0.val‖ := by
    have h1 : ‖z₀‖ ≤ ‖a • u0.val‖ + ‖z₀ - a • u0.val‖ := by
      have := norm_add_le (a • u0.val) (z₀ - a • u0.val)
      simpa using this
    rw [norm_smul, Real.norm_eq_abs] at h1
    linarith
  have hcancel : gap₀ ≤ (1 + ε₁) * |a| + ε₁ * M + ε₂ := by
    have hu0_pos : 0 < ‖u0.val‖ := norm_pos_iff.2 hu0
    have h1 : gap₀ * ‖u0.val‖ ≤ ((1 + ε₁) * |a| + ε₁ * M + ε₂) * ‖u0.val‖ := by
      nlinarith
    exact le_of_mul_le_mul_right h1 hu0_pos
  have hε₁_le1 : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁M : ε₁ * M ≤ gap₀ / 8 := by
    have h1 : ε₁ ≤ gap₀ / (8 * (M + 1)) := min_le_right _ _
    have h2 : ε₁ * (M + 1) ≤ gap₀ / 8 := by
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      calc ε₁ * (M + 1) ≤ (gap₀ / (8 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_right h1 hM1.le
        _ = gap₀ / 8 := by field_simp; ring
    nlinarith [hε₁_pos]
  have ha_lb : gap₀ / 2 ≤ |a| := by
    have hε₂_eq : ε₂ = gap₀ / 8 := rfl
    nlinarith [abs_nonneg a]
  have hmin : min (gap₀ / 3) (1 / 2) ≤ gap₀ / 3 := min_le_left _ _
  linarith

set_option maxHeartbeats 800000 in
/-- Uniform spectral gap along a smooth `σ`-compatible family `J : ℝ → AlmostComplexStructure`
over `t ∈ [0, 1]`. -/
private theorem exists_uniform_end_gap (p : FloerEnd T)
    (J : ℝ → AlmostComplexStructure T.I T.M)
    (hJcompat : ∀ t, T.σ.IsCompatibleWith (J t))
    (hJchart : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) J x₀) (univ ×ˢ (extChartAt T.I x₀).target)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, p.avoids (J t) δ₀ := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : SecondCountableTopology T.M := by
    haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
    haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M
  set n := Module.finrank ℝ T.E
  let V := EuclideanSpace ℝ (Fin n)
  by_cases hnt : Nontrivial V
  · haveI : Nontrivial V := hnt
    obtain ⟨G⟩ := exists_germ T p
    obtain ⟨Fr₀, hFr₀⟩ := exists_frame T p (J 0) (hJcompat 0) G
    let γ : ℝ → T.M := fun θ => p.loop (θ : FloerTime)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let M : ℝ × ℝ → V →L[ℝ] V := fun z =>
      LinearMap.toContinuousLinearMap
        { toFun := fun u => ∑ i : Fin n,
            (T.σ.omega (γ z.2) (Fr₀.frame z.2 u) ((J z.1).endo (γ z.2) (Fr₀.frame z.2 (e i)))) • e i
          map_add' := fun u₁ u₂ => by
            simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
              RingHom.id_apply, Finset.smul_sum] }
    have hM_inner : ∀ (t θ : ℝ) (u v : V),
        ⟪M (t, θ) u, v⟫ = T.σ.omega (γ θ) (Fr₀.frame θ u) ((J t).endo (γ θ) (Fr₀.frame θ v)) := by
      intro t θ u v
      have hv : v = ∑ i : Fin n, ⟪e i, v⟫ • e i := by
        conv_lhs => rw [← e.sum_repr v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e.repr_apply_apply, real_inner_comm]
      change ⟪∑ i : Fin n,
          (T.σ.omega (γ θ) (Fr₀.frame θ u) ((J t).endo (γ θ) (Fr₀.frame θ (e i)))) • e i, v⟫ = _
      rw [sum_inner]
      simp_rw [real_inner_smul_left]
      conv_rhs => rw [hv]
      simp only [map_sum, _root_.map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hMsym : ∀ (t θ : ℝ) (u v : V), ⟪M (t, θ) u, v⟫ = ⟪u, M (t, θ) v⟫ := by
      intro t θ u v
      rw [hM_inner, real_inner_comm, hM_inner, compat_metric_symm (hJcompat t)]
    have hMpos : ∀ (t θ : ℝ) (u : V), u ≠ 0 → 0 < ⟪M (t, θ) u, u⟫ := by
      intro t θ u hu
      rw [hM_inner]
      exact (hJcompat t).1 (γ θ) (Fr₀.frame θ u) fun h0 =>
        hu ((Fr₀.frame θ).injective (h0.trans (map_zero _).symm))
    have hFr₀_per : ∀ (θ : ℝ) (v : V), (Fr₀.frame (θ + 1) v : T.E) = Fr₀.frame θ v := fun θ v =>
      congrArg (fun z : TangentBundle T.I T.M => (show T.E from z.2)) (Fr₀.framePeriodic θ v)
    have hγ_per : Function.Periodic γ 1 := Fr₀.periodic
    have hM_per : ∀ t θ, M (t, θ + 1) = M (t, θ) := by
      intro t θ
      apply ContinuousLinearMap.ext; intro u
      apply ext_inner_right ℝ; intro v
      rw [hM_inner, hM_inner, hγ_per θ, hFr₀_per θ u, hFr₀_per θ v]
    have hM_sm : ContDiff ℝ ∞ M := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      set x₀ := γ z₀.2
      set φ := extChartAt T.I x₀
      have hsrc : ∀ᶠ θ in 𝓝 z₀.2, γ θ ∈ φ.source :=
        (p.smooth.continuous.continuousAt (x := z₀.2)).preimage_mem_nhds
          ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
      have hΦ : ∀ v : V, ContDiffAt ℝ ∞
          (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v)) z₀.2 := fun v =>
        smooth_coord T.I γ (fun θ => Fr₀.frame θ v) z₀.2 (Fr₀.frameSmooth v z₀.2)
      have hγφ : ContDiffAt ℝ ∞ (fun θ => φ (γ θ)) z₀.2 := by
        have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ x₀ := contMDiffAt_extChartAt
        exact (h1.comp z₀.2 (p.smooth z₀.2)).contDiffAt
      have hW_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => omegaChartCLM (T := T) x₀ (φ (γ z.2))) z₀ :=
        ContDiffAt.comp (f := fun z : ℝ × ℝ => φ (γ z.2)) z₀
          ((contDiffOn_omegaChartCLM (T := T) x₀).contDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)))
          (hγφ.comp z₀ contDiffAt_snd)
      have hJ_at : ContDiffAt ℝ ∞
          (fun z : ℝ × ℝ => acChartCLM (T := T) J x₀ (z.1, φ (γ z.2))) z₀ :=
        ContDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, φ (γ z.2))) z₀
          ((hJchart x₀).contDiffAt
            ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds
              ⟨mem_univ _, mem_extChartAt_target x₀⟩))
          (contDiffAt_fst.prod (hγφ.comp z₀ contDiffAt_snd))
      have hcoeff : ∀ (u v : V), ContDiffAt ℝ ∞
          (fun z : ℝ × ℝ => T.σ.omega (γ z.2) (Fr₀.frame z.2 u)
            ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) z₀ := by
        intro u v
        have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
            omegaChartCLM (T := T) x₀ (φ (γ z.2))
              (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 u))
              (acChartCLM (T := T) J x₀ (z.1, φ (γ z.2))
                (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v)))) z₀ :=
          (hW_at.clm_apply ((hΦ u).comp z₀ contDiffAt_snd)).clm_apply
            (hJ_at.clm_apply ((hΦ v).comp z₀ contDiffAt_snd))
        refine h1.congr_of_eventuallyEq ?_
        have hsrc2 : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, γ z.2 ∈ φ.source :=
          continuousAt_snd.preimage_mem_nhds hsrc
        filter_upwards [hsrc2] with z hz
        have hback : φ.symm (φ (γ z.2)) = γ z.2 := φ.left_inv hz
        have hid : ∀ w : T.E,
            mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2)) (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) w) = w :=
          fun w => (chartEquiv T.I x₀ hz).symm_apply_apply w
        symm
        change T.σ.omega (φ.symm (φ (γ z.2)))
            (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2))
              (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 u)))
            (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2))
              (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ (γ z.2)))
                ((J z.1).endo (φ.symm (φ (γ z.2)))
                  (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2))
                    (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v)))))) = _
        rw [hid, hid, hback]
        exact congrArg _ (hid _)
      have hMeq : M = fun z => ∑ j : Fin n,
          ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j)) (M z (e j)) := by
        funext z
        apply ContinuousLinearMap.ext; intro u
        rw [ContinuousLinearMap.sum_apply]
        have hu : u = ∑ j : Fin n, ⟪e j, u⟫ • e j := by
          conv_lhs => rw [← e.sum_repr u]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [e.repr_apply_apply, real_inner_comm]
        conv_lhs => rw [hu, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [_root_.map_smul]; rfl
      rw [hMeq]
      refine ContDiffAt.sum fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))).contDiff.contDiffAt.comp z₀ ?_
      change ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ∑ i : Fin n,
        (T.σ.omega (γ z.2) (Fr₀.frame z.2 (e j))
          ((J z.1).endo (γ z.2) (Fr₀.frame z.2 (e i)))) • e i) z₀
      exact ContDiffAt.sum fun i _ => (hcoeff (e j) (e i)).smul contDiffAt_const
    let B : ℝ × ℝ → V →L[ℝ] V := fun z => invSqrt (M z)
    have hB_sm : ContDiff ℝ ∞ B := by
      rw [← contDiffOn_univ]
      exact contDiffOn_invSqrt hM_sm.contDiffOn fun z _ => isUnit_qMap_of_pos (hMpos z.1 z.2)
    have hB_props : ∀ t θ,
        (∀ u v, ⟪M (t, θ) (B (t, θ) u), B (t, θ) v⟫ = ⟪u, v⟫) ∧
          Function.Bijective (B (t, θ)) :=
      fun t θ => invSqrt_pos_props (hMsym t θ) (hMpos t θ)
    have hB_per : ∀ t θ, B (t, θ + 1) = B (t, θ) := fun t θ => by
      change invSqrt (M (t, θ + 1)) = invSqrt (M (t, θ))
      rw [hM_per t θ]
    let Beq : ℝ → ℝ → (V ≃L[ℝ] V) := fun t θ =>
      (LinearEquiv.ofBijective (B (t, θ)).toLinearMap (hB_props t θ).2).toContinuousLinearEquiv
    let Binv : ℝ × ℝ → V →L[ℝ] V := fun z => (Beq z.1 z.2).symm.toContinuousLinearMap
    have hBinv_sm : ContDiff ℝ ∞ Binv := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      have h1 : ContDiffAt ℝ ∞
          (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (B z₀) := by
        have heq : (Beq z₀.1 z₀.2 : V →L[ℝ] V) = B z₀ := by ext v; rfl
        rw [← heq]
        exact contDiffAt_map_inverse (Beq z₀.1 z₀.2)
      refine (h1.comp z₀ hB_sm.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      have heq : (Beq z.1 z.2 : V →L[ℝ] V) = B z := by ext v; rfl
      symm
      change (B z).inverse = (Beq z.1 z.2).symm.toContinuousLinearMap
      rw [← heq, ContinuousLinearMap.inverse_equiv]
    let Fr : ∀ t : ℝ, p.Frame (J t) n := fun t =>
      { compatible := hJcompat t
        hSmooth := Fr₀.hSmooth
        hPeriodic := Fr₀.hPeriodic
        periodic := Fr₀.periodic
        frame := fun θ => (Beq t θ).trans (Fr₀.frame θ)
        framePeriodic := fun θ v => by
          change (⟨γ (θ + 1), Fr₀.frame (θ + 1) (B (t, θ + 1) v)⟩ : TangentBundle T.I T.M) =
            ⟨γ θ, Fr₀.frame θ (B (t, θ) v)⟩
          rw [hB_per t θ]
          exact Fr₀.framePeriodic θ (B (t, θ) v)
        frameSmooth := fun v => by
          intro θ₀
          have hBt : ContDiff ℝ ∞ (fun θ => B (t, θ) v) :=
            (hB_sm.comp ((contDiff_const (c := t)).prod contDiff_id)).clm_apply contDiff_const
          have hsum : ∀ θ, Fr₀.frame θ (B (t, θ) v) =
              ∑ i : Fin n, ⟪e i, B (t, θ) v⟫ • Fr₀.frame θ (e i) := by
            intro θ
            have h1 : B (t, θ) v = ∑ i : Fin n, ⟪e i, B (t, θ) v⟫ • e i := by
              conv_lhs => rw [← e.sum_repr (B (t, θ) v)]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [e.repr_apply_apply, real_inner_comm]
            conv_lhs => rw [h1, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [_root_.map_smul]
          set x₀ := γ θ₀
          set φ := extChartAt T.I x₀
          rw [Bundle.contMDiffAt_totalSpace]
          refine ⟨p.smooth θ₀, ?_⟩
          have hsrc : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ φ.source :=
            (p.smooth.continuous.continuousAt (x := θ₀)).preimage_mem_nhds
              ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
          have hΦ : ∀ i : Fin n, ContDiffAt ℝ ∞
              (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (e i))) θ₀ := fun i =>
            smooth_coord T.I γ (fun θ => Fr₀.frame θ (e i)) θ₀ (Fr₀.frameSmooth (e i) θ₀)
          have hcoord : ContDiffAt ℝ ∞ (fun θ =>
              ∑ i : Fin n, ⟪e i, B (t, θ) v⟫ •
                mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (e i))) θ₀ :=
            ContDiffAt.sum fun i _ =>
              (((innerSL ℝ (e i)).contDiff.comp hBt).contDiffAt).smul (hΦ i)
          refine hcoord.contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hsrc] with θ hθ
          rw [triv_snd T.I x₀ hθ]
          change mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (B (t, θ) v)) = _
          rw [hsum θ, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [_root_.map_smul]
        metric := fun θ u w => by
          change ⟪u, w⟫ = T.σ.omega (γ θ) (Fr₀.frame θ (B (t, θ) u))
            ((J t).endo (γ θ) (Fr₀.frame θ (B (t, θ) w)))
          rw [← hM_inner t θ, (hB_props t θ).1]
        flow := Fr₀.flow
        region := Fr₀.region
        opened := Fr₀.opened
        along := Fr₀.along
        smooth := Fr₀.smooth
        start := Fr₀.start
        trajectory := Fr₀.trajectory
        ode := Fr₀.ode
        segment := Fr₀.segment }
    have hFr_nd : ∀ t, (Fr t).nonDegenerate := by
      intro t v hv
      have h01 : ((Fr t).frame 1 v : T.E) = ((Fr t).frame 0 v : T.E) := by
        have h := congrArg (fun z : TangentBundle T.I T.M => (show T.E from z.2))
          ((Fr t).framePeriodic 0 v)
        rw [zero_add] at h
        exact h
      have h2 := congrArg ((Fr t).frame 1) hv
      change (Fr t).frame 1 (((Fr t).frame 1).symm
        (mfderiv T.I T.I (Fr₀.flow 1) (p.loop ((0 : ℝ) : FloerTime)) ((Fr t).frame 0 v))) =
        (Fr t).frame 1 v at h2
      rw [((Fr t).frame 1).apply_symm_apply, hFr₀] at h2
      have h3 := G.nondeg ((Fr t).frame 0 v) (h2.trans h01)
      exact ((Fr t).frame 0).injective (h3.trans (map_zero _).symm)
    have hP₀_bij : ∀ θ, Function.Bijective (Fr₀.transport θ) :=
      transportBijective T.I T.boundaryless Fr₀
    have hP₀_sm : ContDiff ℝ ∞ (fun θ => Fr₀.transport θ) :=
      (geometryCoefficients T.I T.boundaryless Fr₀ hP₀_bij).1
    let P₀eq : ℝ → (V ≃L[ℝ] V) := fun θ =>
      (LinearEquiv.ofBijective (Fr₀.transport θ).toLinearMap (hP₀_bij θ)).toContinuousLinearEquiv
    let P₀inv : ℝ → V →L[ℝ] V := fun θ => (P₀eq θ).symm.toContinuousLinearMap
    have hP₀inv_sm : ContDiff ℝ ∞ P₀inv := by
      rw [contDiff_iff_contDiffAt]
      intro θ₀
      have h1 : ContDiffAt ℝ ∞
          (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (Fr₀.transport θ₀) := by
        have heq : (P₀eq θ₀ : V →L[ℝ] V) = Fr₀.transport θ₀ := by ext v; rfl
        rw [← heq]
        exact contDiffAt_map_inverse (P₀eq θ₀)
      refine (h1.comp θ₀ hP₀_sm.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
      have heq : (P₀eq θ : V →L[ℝ] V) = Fr₀.transport θ := by ext v; rfl
      symm
      change (Fr₀.transport θ).inverse = (P₀eq θ).symm.toContinuousLinearMap
      rw [← heq, ContinuousLinearMap.inverse_equiv]
    let C : ℝ × ℝ → V →L[ℝ] V := fun z =>
      ((Fr z.1).frame z.2).symm.toContinuousLinearMap.comp
        ((endoCLM (T := T) (J z.1) (γ z.2)).comp ((Fr z.1).frame z.2).toContinuousLinearMap)
    have hC_apply : ∀ t θ v, C (t, θ) v = (Fr t).complex θ v := fun _ _ _ => rfl
    have hC_iso : ∀ t θ v, ‖C (t, θ) v‖ = ‖v‖ := by
      intro t θ v
      have h1 : ⟪C (t, θ) v, C (t, θ) v⟫ = ⟪v, v⟫ := by
        rw [(Fr t).metric θ (C (t, θ) v) (C (t, θ) v), (Fr t).metric θ v v]
        have hfc : (Fr t).frame θ (C (t, θ) v) = (J t).endo (γ θ) ((Fr t).frame θ v) :=
          ((Fr t).frame θ).apply_symm_apply _
        rw [hfc, (J t).sq, map_neg, T.σ.skew, neg_neg]
      have h2 : ‖C (t, θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
        exact h1
      nlinarith [norm_nonneg (C (t, θ) v), norm_nonneg v]
    have hC_cont : Continuous C := by
      have hC₀_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
          (Fr₀.frame z.2).symm.toContinuousLinearMap.comp
            ((endoCLM (T := T) (J z.1) (γ z.2)).comp (Fr₀.frame z.2).toContinuousLinearMap)) := by
        rw [contDiff_iff_contDiffAt]
        intro z₀
        set x₀ := γ z₀.2
        set φ := extChartAt T.I x₀
        have hsrc : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, γ z.2 ∈ φ.source :=
          continuousAt_snd.preimage_mem_nhds
            ((p.smooth.continuous.continuousAt (x := z₀.2)).preimage_mem_nhds
              ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)))
        set Φ₀ : ℝ → V →L[ℝ] T.E := fun θ =>
          (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) : T.E →L[ℝ] T.E).comp (Fr₀.frame θ).toContinuousLinearMap
        have hΦ₀ : ContDiffAt ℝ ∞ Φ₀ z₀.2 :=
          contDiffAt_clm_of_apply Φ₀ z₀.2 fun v =>
            smooth_coord T.I γ (fun θ => Fr₀.frame θ v) z₀.2 (Fr₀.frameSmooth v z₀.2)
        have hΨ : ∀ θ, γ θ ∈ φ.source →
            ∃ Ψ : V ≃L[ℝ] T.E, (Ψ : V →L[ℝ] T.E) = Φ₀ θ := fun θ hθ =>
          let e₁ : V ≃L[ℝ] T.E := Fr₀.frame θ
          let e₂ : T.E ≃L[ℝ] T.E := chartEquiv T.I x₀ hθ
          ⟨e₁.trans e₂, by apply ContinuousLinearMap.ext; intro v; rfl⟩
        have hΦ₀inv : ContDiffAt ℝ ∞ (fun θ => (Φ₀ θ).inverse) z₀.2 := by
          obtain ⟨Ψ, hΨ0⟩ := hΨ z₀.2 (mem_extChartAt_source x₀)
          have h1 : ContDiffAt ℝ ∞
              (ContinuousLinearMap.inverse : (V →L[ℝ] T.E) → (T.E →L[ℝ] V)) (Φ₀ z₀.2) := by
            rw [← hΨ0]; exact contDiffAt_map_inverse Ψ
          exact h1.comp z₀.2 hΦ₀
        have hγφ : ContDiffAt ℝ ∞ (fun θ => φ (γ θ)) z₀.2 := by
          have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ x₀ := contMDiffAt_extChartAt
          exact (h1.comp z₀.2 (p.smooth z₀.2)).contDiffAt
        have hJ_at : ContDiffAt ℝ ∞
            (fun z : ℝ × ℝ => acChartCLM (T := T) J x₀ (z.1, φ (γ z.2))) z₀ :=
          ContDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, φ (γ z.2))) z₀
            ((hJchart x₀).contDiffAt
              ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds
                ⟨mem_univ _, mem_extChartAt_target x₀⟩))
            (contDiffAt_fst.prod (hγφ.comp z₀ contDiffAt_snd))
        refine ((hΦ₀inv.comp z₀ contDiffAt_snd).clm_comp
            (hJ_at.clm_comp (hΦ₀.comp z₀ contDiffAt_snd))).congr_of_eventuallyEq ?_
        filter_upwards [hsrc] with z hz
        obtain ⟨Ψ, hΨz⟩ := hΨ z.2 hz
        apply ContinuousLinearMap.ext; intro v
        have hback : φ.symm (φ (γ z.2)) = γ z.2 := φ.left_inv hz
        have hid : mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2))
            (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v)) = Fr₀.frame z.2 v :=
          (chartEquiv T.I x₀ hz).symm_apply_apply _
        symm
        change (Φ₀ z.2).inverse
            (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ (γ z.2)))
              ((J z.1).endo (φ.symm (φ (γ z.2)))
                (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ z.2))
                  (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v))))) =
          (Fr₀.frame z.2).symm ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))
        rw [hid, hback, ← hΨz, ContinuousLinearMap.inverse_equiv]
        have h2 : mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v)) =
            Ψ ((Fr₀.frame z.2).symm ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) := by
          have h3 : Ψ ((Fr₀.frame z.2).symm ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) =
              Φ₀ z.2 ((Fr₀.frame z.2).symm ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) :=
            congrArg (fun L : V →L[ℝ] T.E => L _) hΨz
          rw [h3]
          change _ = mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2)
            (Fr₀.frame z.2 ((Fr₀.frame z.2).symm ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))))
          rw [(Fr₀.frame z.2).apply_symm_apply]
        rw [h2]
        exact Ψ.symm_apply_apply _
      have hCeq : C = fun z => (Binv z).comp
          (((Fr₀.frame z.2).symm.toContinuousLinearMap.comp
            ((endoCLM (T := T) (J z.1) (γ z.2)).comp
              (Fr₀.frame z.2).toContinuousLinearMap)).comp (B z)) := by
        funext z; apply ContinuousLinearMap.ext; intro v; rfl
      rw [hCeq]
      exact (hBinv_sm.clm_comp (hC₀_sm.clm_comp hB_sm)).continuous
    let Q : ℝ × ℝ → V →L[ℝ] V := fun z => (Binv z).comp (Fr₀.transport z.2)
    have hQ_sm : ContDiff ℝ ∞ Q := hBinv_sm.clm_comp (hP₀_sm.comp contDiff_snd)
    let S : ℝ × ℝ → V →L[ℝ] V := fun z =>
      (fderiv ℝ Q z (0, 1)).comp ((P₀inv z.2).comp (B z))
    have hS_cont : Continuous S := by
      have hfd : Continuous (fun z : ℝ × ℝ => fderiv ℝ Q z (0, 1)) :=
        ((hQ_sm.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact hfd.clm_comp ((hP₀inv_sm.continuous.comp continuous_snd).clm_comp hB_sm.continuous)
    have hFr_tr_eq : ∀ t r, (Fr t).transport r = (Q (t, r)).comp (B (t, 0)) := by
      intro t r; apply ContinuousLinearMap.ext; intro v; rfl
    have hS_spec : ∀ t θ v,
        deriv (fun r => (Fr t).transport r v) θ = S (t, θ) ((Fr t).transport θ v) := by
      intro t θ v
      have hQ_at : HasFDerivAt Q (fderiv ℝ Q (t, θ)) (t, θ) :=
        (hQ_sm.differentiable (by simp) (t, θ)).hasFDerivAt
      have h1 : HasDerivAt (fun r : ℝ => (t, r)) (0, 1) θ :=
        (hasDerivAt_const θ t).prod (hasDerivAt_id θ)
      have h2 : HasDerivAt (fun r : ℝ => Q (t, r)) (fderiv ℝ Q (t, θ) (0, 1)) θ :=
        hQ_at.comp_hasDerivAt θ h1
      have h3 : HasDerivAt (fun r : ℝ => (Fr t).transport r v)
          (fderiv ℝ Q (t, θ) (0, 1) (B (t, 0) v)) θ := by
        have heq : (fun r => (Fr t).transport r v) = fun r => Q (t, r) (B (t, 0) v) :=
          funext fun r => by rw [hFr_tr_eq]; rfl
        rw [heq]
        simpa using h2.clm_apply (hasDerivAt_const θ (B (t, 0) v))
      rw [h3.deriv]
      change fderiv ℝ Q (t, θ) (0, 1) (B (t, 0) v) =
        fderiv ℝ Q (t, θ) (0, 1) (P₀inv θ (B (t, θ) (Binv (t, θ) (Fr₀.transport θ (B (t, 0) v)))))
      congr 1
      have hBB : B (t, θ) (Binv (t, θ) (Fr₀.transport θ (B (t, 0) v))) =
          Fr₀.transport θ (B (t, 0) v) := (Beq t θ).apply_symm_apply _
      rw [hBB]
      exact ((P₀eq θ).symm_apply_apply (B (t, 0) v)).symm
    have hlocal : ∀ t₀ : Icc (0 : ℝ) 1,
        ∃ r₀ > 0, ∃ g₀ > 0, g₀ < 1 ∧ ∀ t ∈ Metric.ball t₀.1 r₀, p.avoids (J t) g₀ :=
      fun t₀ => local_gap_of_continuous_CS J rfl Fr hFr_nd C S hC_cont hS_cont hC_apply hC_iso
        hS_spec t₀.1
    choose r₀ hr₀_pos g₀ hg₀_pos hg₀_lt1 hg₀_av using hlocal
    have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, Metric.ball t.1 (r₀ t) :=
      fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hr₀_pos ⟨t, ht⟩)⟩
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (0 : ℝ) 1 => Metric.ball t.1 (r₀ t))
      (fun _ => Metric.isOpen_ball) hcov
    have hsne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 := hs h0
      simp [hempty] at h1
    set δ₀ : ℝ := s.inf' hsne g₀
    refine ⟨δ₀, ?_, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; exact fun t _ => hg₀_pos t
    · obtain ⟨t, ht⟩ := hsne
      exact (Finset.inf'_le g₀ ht).trans_lt (hg₀_lt1 t)
    · intro t ht
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (hs ht)
      intro n' G' u a hu hgraph
      exact (Finset.inf'_le g₀ hi).trans_lt (hg₀_av i t hti n' G' u a hu hgraph)
  · haveI := not_nontrivial_iff_subsingleton.1 hnt
    refine ⟨1 / 2, by norm_num, by norm_num, fun t _ n' G' u a hu _ => ?_⟩
    have hn' : n' = n := by
      have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n')) = Module.finrank ℝ T.E :=
        (G'.frame 0).toLinearEquiv.finrank_eq
      rwa [finrank_euclideanSpace_fin] at h
    subst hn'
    exact absurd (Lp.ext (Eventually.of_forall fun θ => Subsingleton.elim _ _)) hu

/-- Uniform admissible weight `δ' > 0` (`δ' ≤ δ`) for `interpPath P₀ P₁` over `t ∈ [0, 1]`. -/
theorem exists_uniform_admissible_weight {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (P₀ P₁ : FloerCylinderPath T p q) (h₀ : P₀.admissible k δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (interpPath P₀ P₁ t).admissible k δ' := by
  have hmin₀ := floerCylinderPath_atMinus_compat P₀
  have hmin₁ := floerCylinderPath_atMinus_compat P₁
  have hpls₀ := floerCylinderPath_atPlus_compat P₀
  have hpls₁ := floerCylinderPath_atPlus_compat P₁
  have hJmin_chart : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun t => (interpPath P₀ P₁ t).minus) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h1 := contDiffOn_interpJ_chart (T := T) (D := ℝ)
      (J₀ := fun _ => P₀.minus) (J₁ := fun _ => P₁.minus)
      (fun _ => hmin₀.choose_spec.2) (fun _ => hmin₁.choose_spec.2) x₀
      (contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hmin₀.choose_spec.1 x₀)
      (contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hmin₁.choose_spec.1 x₀)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E => (z.1, (0 : ℝ), z.2))
        (univ ×ˢ (extChartAt T.I x₀).target) :=
      (contDiff_fst.prod ((contDiff_const (c := (0 : ℝ))).prod contDiff_snd)).contDiffOn
    exact h1.comp h2 fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩
  have hJpls_chart : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM (T := T) (fun t => (interpPath P₀ P₁ t).plus) x₀)
        (univ ×ˢ (extChartAt T.I x₀).target) := by
    intro x₀
    have h1 := contDiffOn_interpJ_chart (T := T) (D := ℝ)
      (J₀ := fun _ => P₀.plus) (J₁ := fun _ => P₁.plus)
      (fun _ => hpls₀.choose_spec.2) (fun _ => hpls₁.choose_spec.2) x₀
      (contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hpls₀.choose_spec.1 x₀)
      (contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hpls₁.choose_spec.1 x₀)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E => (z.1, (0 : ℝ), z.2))
        (univ ×ˢ (extChartAt T.I x₀).target) :=
      (contDiff_fst.prod ((contDiff_const (c := (0 : ℝ))).prod contDiff_snd)).contDiffOn
    exact h1.comp h2 fun z hz => ⟨mem_univ _, mem_univ _, hz.2⟩
  obtain ⟨δq, hδq_pos, _, hδq_av⟩ := exists_uniform_end_gap (T := T) q
    (fun t => (interpPath P₀ P₁ t).minus)
    (fun t => interpAC_compatible t hmin₀.choose_spec.2 hmin₁.choose_spec.2
      (contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hmin₀.choose_spec.1)
      (contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hmin₁.choose_spec.1))
    hJmin_chart
  obtain ⟨δp, hδp_pos, _, hδp_av⟩ := exists_uniform_end_gap (T := T) p
    (fun t => (interpPath P₀ P₁ t).plus)
    (fun t => interpAC_compatible t hpls₀.choose_spec.2 hpls₁.choose_spec.2
      (contDiffOn_acChartCLM_const_of_slice P₀.smoothJ hpls₀.choose_spec.1)
      (contDiffOn_acChartCLM_const_of_slice P₁.smoothJ hpls₁.choose_spec.1))
    hJpls_chart
  set δ' : ℝ := min δ (min δq δp)
  have hδ'_pos : 0 < δ' := lt_min h₀.2.1 (lt_min hδq_pos hδp_pos)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  refine ⟨δ', hδ'_pos, hδ'_le, fun t ht => ?_⟩
  refine ⟨h₀.1, hδ'_pos, hδ'_le.trans_lt h₀.2.2.1, ?_, ?_⟩
  · intro n G u a hu hgr
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (hδq_av t ht n G u a hu hgr)
  · intro n G u a hu hgr
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (hδp_av t ht n G u a hu hgr)

/-! ### Part 5: Continuity in `FloerStage.standard` -/

private theorem iteratedFDeriv_snd_eq {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : ℝ × A → B} {W : Set A} (hWo : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ W)) (j : ℕ) (t : ℝ) {y : A} (hy : y ∈ W) :
    iteratedFDeriv ℝ j (fun x => F (t, x)) y =
      (iteratedFDeriv ℝ j F (t, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ A) := by
  induction j generalizing y with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have h1 : ∀ᶠ x in 𝓝 y, iteratedFDeriv ℝ j (fun z => F (t, z)) x =
        (iteratedFDeriv ℝ j F (t, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ A) := by
      filter_upwards [hWo.mem_nhds hy] with x hx
      exact ih hx
    have hF_at : ContDiffAt ℝ ∞ F (t, y) :=
      hF.contDiffAt ((isOpen_univ.prod hWo).mem_nhds ⟨mem_univ _, hy⟩)
    have hIF_at : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) (t, y) :=
      ((hF_at.iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (le_top : (1 : ℕ∞) + j ≤ ⊤))).differentiableAt le_rfl)
    have hpair : HasFDerivAt (fun x : A => (t, x)) (ContinuousLinearMap.inr ℝ ℝ A) y :=
      (hasFDerivAt_const t y).prod (hasFDerivAt_id y)
    let hL : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × A) B →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ A)
    have hfd : fderiv ℝ (fun x => iteratedFDeriv ℝ j (fun z => F (t, z)) x) y =
        hL.comp ((fderiv ℝ (iteratedFDeriv ℝ j F) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ A)) := by
      rw [Filter.EventuallyEq.fderiv_eq h1]
      exact (hL.hasFDerivAt.comp y (hIF_at.hasFDerivAt.comp y hpair)).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfd]
    simp [hL, iteratedFDeriv_succ_apply_left, ContinuousLinearMap.comp_apply]
    rfl

private theorem continuousOn_iteratedFDeriv_of_open {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {W : Set A} (hWo : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j F) W := fun x hx =>
  ((hF.contDiffAt (hWo.mem_nhds hx)).iteratedFDeriv_right (m := 0) (i := j)
    (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤))).continuousAt.continuousWithinAt

private theorem isOpen_compact_iteratedFDeriv_lt {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : ℝ × A → B} {W : Set A} (hWo : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ W))
    {g : A → ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B}
    (hg : ContinuousOn g W)
    {K : Set A} (hKc : IsCompact K) (hKW : K ⊆ W) {ε : ℝ} :
    IsOpen {t : Icc (0 : ℝ) 1 |
      ∀ y ∈ K, ‖iteratedFDeriv ℝ j (fun x => F (t.1, x)) y - g y‖ < ε} := by
  have hIF_cont : ContinuousOn (iteratedFDeriv ℝ j F) (univ ×ˢ W) :=
    continuousOn_iteratedFDeriv_of_open (isOpen_univ.prod hWo) hF j
  let hL : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × A) B →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ A)
  have hG_cont : ContinuousOn (fun z : ℝ × A => ‖hL (iteratedFDeriv ℝ j F z) - g z.2‖)
      (univ ×ˢ W) :=
    continuous_norm.comp_continuousOn
      ((hL.continuous.comp_continuousOn hIF_cont).sub
        (hg.comp continuous_snd.continuousOn fun _ hz => hz.2))
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  have hev : ∀ᶠ t in 𝓝 t₀.1, ∀ y ∈ K, ‖hL (iteratedFDeriv ℝ j F (t, y)) - g y‖ < ε := by
    refine hKc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hyW : y ∈ W := hKW hy
    have hcont_at : ContinuousAt (fun z : ℝ × A => ‖hL (iteratedFDeriv ℝ j F z) - g z.2‖)
        (t₀.1, y) :=
      hG_cont.continuousAt ((isOpen_univ.prod hWo).mem_nhds ⟨mem_univ _, hyW⟩)
    have hlt : ‖hL (iteratedFDeriv ℝ j F (t₀.1, y)) - g y‖ < ε := by
      have h1 := ht₀ y hy
      rwa [iteratedFDeriv_snd_eq hWo hF j t₀.1 hyW] at h1
    exact hcont_at.eventually (Iio_mem_nhds hlt)
  have hev' : ∀ᶠ t : Icc (0 : ℝ) 1 in 𝓝 t₀,
      ∀ y ∈ K, ‖hL (iteratedFDeriv ℝ j F (t.1, y)) - g y‖ < ε :=
    continuous_subtype_val.continuousAt.eventually hev
  filter_upwards [hev'] with t ht y hy
  rw [iteratedFDeriv_snd_eq hWo hF j t.1 (hKW hy)]
  exact ht y hy

private theorem contDiffOn_hCoord {p q : FloerEnd T} (P : FloerCylinderPath T p q) (x : T.M) :
    ContDiffOn ℝ ∞ (P.hCoord x) (univ ×ˢ (extChartAt T.I x).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set φ := extChartAt T.I x
  intro z₀ hz₀
  have hψ : ContMDiffAt 𝓘(ℝ, T.E) T.I ∞ φ.symm z₀.2 :=
    contMDiffAt_chart_symm (I := T.I) x hz₀.2
  have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × T.E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : (ℝ × ℝ) × T.E => z.1) z₀ :=
    (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prod_mk
      (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × T.E) T.I ∞ (fun z : (ℝ × ℝ) × T.E => φ.symm z.2) z₀ :=
    hψ.comp z₀ contDiff_snd.contMDiff.contMDiffAt
  exact ((P.smoothH _).comp z₀ (h1.prod_mk h2)).contDiffAt.contDiffWithinAt

private theorem contDiffOn_jCoord {p q : FloerEnd T} (P : FloerCylinderPath T p q)
    (x : T.M) (v : T.E) :
    ContDiffOn ℝ ∞ (P.jCoord x v) (univ ×ˢ (extChartAt T.I x).target) :=
  (contDiffOn_acChartCLM_of_smoothJ P.smoothJ x).clm_apply contDiffOn_const

/-- Continuity of `t ↦ (interpPath P₀ P₁ t, U)` in `FloerStage.standard T p q k δ' R`. -/
theorem continuous_stage_of_interpPath {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R : ℕ}
    (P₀ P₁ : FloerCylinderPath T p q)
    (hleft₀ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus)
    (hright₀ : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus)
    (hleft₁ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus)
    (hright₁ : ∀ s : ℝ, (R : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1, (interpPath P₀ P₁ t).admissible k δ')
    (U : FloerCylinderMap T p q) (hUw : U.weighted k δ') :
    @Continuous (Icc (0 : ℝ) 1) (FloerStage T p q k δ' R)
      inferInstance (FloerStage.standard T p q k δ' R)
      (fun t => FloerStage.mk (interpPath P₀ P₁ t.1) (hsmall t.1 t.2) U hUw
        (interpPath_left P₀ P₁ hleft₀ hleft₁ t.1)
        (interpPath_right P₀ P₁ hright₀ hright₁ t.1)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  rw [FloerStage.standard, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h a x j K hKc hKv ε hε =>
    set W : Set ((ℝ × ℝ) × T.E) := univ ×ˢ (extChartAt T.I x).target
    have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
    have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
    let F : ℝ × ((ℝ × ℝ) × T.E) → ℝ := fun z =>
      (1 - Real.smoothTransition z.1) * P₀.hCoord x z.2 +
        Real.smoothTransition z.1 * P₁.hCoord x z.2
    have hF : ContDiffOn ℝ ∞ F (univ ×ˢ W) := by
      have hχ : ContDiffOn ℝ ∞ (fun z : ℝ × ((ℝ × ℝ) × T.E) => Real.smoothTransition z.1)
          (univ ×ˢ W) := (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
      have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × ((ℝ × ℝ) × T.E) => P₀.hCoord x z.2) (univ ×ˢ W) :=
        (contDiffOn_hCoord P₀ x).comp contDiff_snd.contDiffOn fun _ hz => hz.2
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ((ℝ × ℝ) × T.E) => P₁.hCoord x z.2) (univ ×ˢ W) :=
        (contDiffOn_hCoord P₁ x).comp contDiff_snd.contDiffOn fun _ hz => hz.2
      exact ((contDiffOn_const.sub hχ).mul h0).add (hχ.mul h1)
    have hg : ContinuousOn (iteratedFDeriv ℝ j (a.hCoord x)) W :=
      continuousOn_iteratedFDeriv_of_open hWo (contDiffOn_hCoord a x) j
    exact isOpen_compact_iteratedFDeriv_lt hWo hF hg hKc hKW
  | j a x v j K hKc hKv ε hε =>
    set W : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x).target
    have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
    have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
    let F : ℝ × (ℝ × T.E) → T.E := fun z => (interpPath P₀ P₁ z.1).jCoord x v z.2
    have hF : ContDiffOn ℝ ∞ F (univ ×ˢ W) :=
      (contDiffOn_interpJ_chart (T := T) (D := ℝ)
        (J₀ := P₀.J) (J₁ := P₁.J) P₀.compatible P₁.compatible x
        (contDiffOn_acChartCLM_of_smoothJ P₀.smoothJ x)
        (contDiffOn_acChartCLM_of_smoothJ P₁.smoothJ x)).clm_apply contDiffOn_const
    have hg : ContinuousOn (iteratedFDeriv ℝ j (a.jCoord x v)) W :=
      continuousOn_iteratedFDeriv_of_open hWo (contDiffOn_jCoord a x v) j
    exact isOpen_compact_iteratedFDeriv_lt hWo hF hg hKc hKW
  | core a ha x V ho hc h n e ε hε =>
    by_cases hcond : U.inPatch x V ∧
        ∀ i, chartSobolevENorm V k 2 (fun y => U.coord x e y i - a.coord x e y i) < ENNReal.ofReal ε
    · convert isOpen_univ; ext t; simp [FloerStage.view, hcond]
    · convert isOpen_empty; ext t; simp [FloerStage.view, hcond]
  | tail a ha b A hA N hn h ε hε =>
    by_cases hcond : U.inTube b A N ∧
        FloerTailBound k δ' N (fun y => U.logAt b A y - a.logAt b A y) (ENNReal.ofReal (ε ^ 2))
    · convert isOpen_univ; ext t; simp [FloerStage.view, hcond]
    · convert isOpen_empty; ext t; simp [FloerStage.view, hcond]

end InterpJ

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
