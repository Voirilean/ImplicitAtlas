import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Fixed
import ImplicitAtlas.Specs.Full.GW.GromovRegularitySteps
import Mathlib.Data.Complex.Module
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Interior smoothness of `C¹` solutions of `∂ₜv = A(v) ∂ₛv`
-/

noncomputable section
open Set Metric Complex Filter Topology
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

/-- Complex coordinates for a linear complex structure. -/
theorem exists_complex_coords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ : ∀ w, J (J w) = -w) :
    ∃ n : ℕ, ∃ e : E ≃L[ℝ] Cn n, ∀ y, e (J y) = I • e y := by
  have hJ' : J.toLinearMap * J.toLinearMap = -1 := by
    refine LinearMap.ext fun w => ?_
    exact hJ w
  let φ : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.lift ⟨J.toLinearMap, hJ'⟩
  letI : Module ℂ E := Module.compHom E φ.toRingHom
  have hsmul : ∀ (z : ℂ) (x : E), z • x = φ z x := fun z x => rfl
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r z x => by
    rw [hsmul, hsmul, map_smul]; rfl⟩
  haveI : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  let b := Module.finBasis ℂ E
  let e0 : E ≃ₗ[ℂ] Cn (Module.finrank ℂ E) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ E) → ℂ)).symm
  refine ⟨_, (e0.restrictScalars ℝ).toContinuousLinearEquiv, fun y => ?_⟩
  have h1 : J y = I • y := by
    rw [hsmul]
    simp [φ, Complex.lift, Complex.liftAux_apply]
  show e0 (J y) = I • e0 y
  rw [h1, map_smul]

variable {n : ℕ}

/-- Multiplication by `i` as a real linear map. -/
def mulI (n : ℕ) : Cn n →L[ℝ] Cn n := I • ContinuousLinearMap.id ℝ (Cn n)

theorem mulI_apply (x : Cn n) : mulI n x = I • x := rfl

/-- Cutting off a map smooth on a neighbourhood of `y₀` near `y₀`. -/
theorem exists_cutoff_translate {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : X → Y} {V : Set X} (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V) {y₀ : X} (hy : y₀ ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Φ : X → Y, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      ∀ y, ‖y‖ ≤ δ → Φ y = B (y₀ + y) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hy)
  let β : ContDiffBump (0 : X) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨δ/2, half_pos hδ, fun y => β y • B (y₀ + y), ?_, β.hasCompactSupport.smul_right,
    fun y hy' => by
      have h2 : β y = 1 := β.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])
      show β y • B (y₀ + y) = _
      rw [h2, one_smul]⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ closedBall (0 : X) δ
  · have h1 : y₀ + x ∈ V := by
      refine hsub ?_
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      rwa [mem_closedBall_iff_norm, sub_zero] at hx
    have h2 : ContDiffAt ℝ ∞ (fun y => B (y₀ + y)) x :=
      (hB.contDiffAt (hV.mem_nhds h1)).comp x (contDiffAt_const.add contDiffAt_id)
    exact β.contDiffAt.smul h2
  · have h1 : (β : X → ℝ) =ᶠ[𝓝 x] 0 := by
      rw [← not_mem_tsupport_iff_eventuallyEq, β.tsupport_eq]
      exact hx
    refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy
    show β y • B (y₀ + y) = 0
    rw [show β y = 0 from hy, zero_smul]

/-- The coefficient `(1 + i A) / 2`. -/
def coeff (A : Cn n → Cn n →L[ℝ] Cn n) (y : Cn n) : Cn n →L[ℝ] Cn n :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Cn n) + (mulI n).comp (A y))

theorem coeff_apply (A : Cn n → Cn n →L[ℝ] Cn n) (y x : Cn n) :
    coeff A y x = (2:ℝ)⁻¹ • (x + I • A y x) := rfl

theorem contDiffOn_coeff {A : Cn n → Cn n →L[ℝ] Cn n} {V : Set (Cn n)}
    (hA : ContDiffOn ℝ ∞ A V) : ContDiffOn ℝ ∞ (coeff A) V := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (mulI n).comp (A y)) V :=
    (ContinuousLinearMap.compL ℝ (Cn n) (Cn n) (Cn n) (mulI n)).contDiff.comp_contDiffOn hA
  exact (contDiffOn_const.add h1).const_smul _

theorem coeff_eq_zero {A : Cn n → Cn n →L[ℝ] Cn n} {y : Cn n} (hJ : ∀ x, A y x = I • x) :
    coeff A y = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]
  rw [coeff_apply, hJ, h2, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]

/-- A compactly supported smooth extension of the coefficient `(1 + i A) / 2` near `y₀`. -/
theorem exists_coefficient (A : Cn n → Cn n →L[ℝ] Cn n) (V : Set (Cn n)) (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V) (y₀ : Cn n) (hy : y₀ ∈ V) (hJ : ∀ x, A y₀ x = I • x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Φ : Cn n → Cn n →L[ℝ] Cn n, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      Φ 0 = 0 ∧ ∀ y : Cn n, ‖y‖ ≤ δ → ∀ x, Φ y x = (2:ℝ)⁻¹ • (x + I • A (y₀ + y) x) := by
  obtain ⟨δ, hδ, Φ, hs, hc, hΦ⟩ := exists_cutoff_translate hV (contDiffOn_coeff hA) hy
  refine ⟨δ, hδ, Φ, hs, hc, ?_, fun y hy' x => ?_⟩
  · rw [hΦ 0 (by rw [norm_zero]; exact hδ.le), add_zero, coeff_eq_zero hJ]
  · rw [hΦ y hy', coeff_apply]

/-- Scalar multiplication, fixing one instance path on operator spaces. -/
def scal {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : ℝ) (x : G) : G := a • x

theorem scal_zero {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (x : G) : scal 0 x = 0 :=
  zero_smul ℝ x

theorem scal_one {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (x : G) : scal 1 x = x :=
  one_smul ℝ x

theorem HC.scalar {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ} {m : ℕ}
    {f : ℂ → ℝ} {g : ℂ → G} {a b : ℝ} (hf : HC α m f a) (hg : HC α m g b) :
    HC α m (fun z => scal (f z) (g z)) (2 ^ (m + 1) * a * b) := by
  set B : ℝ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℝ with hBdef
  have hB : ‖B‖ ≤ 1 := by
    refine B.opNorm_le_bound zero_le_one fun c => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [one_mul]
    exact (norm_smul c v).le
  refine (HC.bilin B hf hg).mono ?_
  have ha := hf.holBd.nonneg
  have hb := hg.holBd.nonneg
  have h2 : (2:ℝ) ^ (m + 1) * ‖B‖ ≤ 2 ^ (m + 1) * 1 :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  rw [mul_one] at h2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha) hb

theorem exists_scale (c₁ c₂ c₃ ρ δ ε : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < ρ/4 ∧ c₁ * r ^ (1/2 : ℝ) < min 1 δ ∧
      c₂ * (c₃ * (c₁ * r ^ (1/2 : ℝ))) < ε := by
  have hg : Tendsto (fun r : ℝ => c₁ * r ^ (1/2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const (0:ℝ) (1/2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h1
    have h2 := (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul c₁
    rwa [mul_zero] at h2
  have hg2 : Tendsto (fun r : ℝ => c₂ * (c₃ * (c₁ * r ^ (1/2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hg.const_mul c₃).const_mul c₂
    rwa [mul_zero, mul_zero] at h1
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ r : ℝ in 𝓝[>] 0, r < c := fun c hc =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  exact (h0.and ((hsmall 1 one_pos).and ((hsmall (ρ/4) (by positivity)).and
    ((hg.eventually_lt_const (lt_min one_pos hδ)).and (hg2.eventually_lt_const hε))))).exists

/-- The equation satisfied by the cut off increment. -/
theorem cutoff_equation {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ0 : ∀ z : ℂ, 2 < ‖z‖ → χ =ᶠ[𝓝 z] fun _ => 0) {f Vr : ℂ → Cn n}
    (hfd : Differentiable ℝ f) (hfV : ∀ z : ℂ, ‖z‖ < 3 → Vr =ᶠ[𝓝 z] f)
    (b : ℂ → Cn n →L[ℝ] Cn n)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → b z (pd 1 f z) = (2:ℝ)⁻¹ • (pd 1 f z + I • pd I f z)) (z : ℂ) :
    dbar (fun x => χ x • Vr x) z =
      ((2:ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - b z (pd 1 χ z • Vr z)) +
        b z (dbar (fun x => χ x • Vr x) z + dz (fun x => χ x • Vr x) z) := by
  set u : ℂ → Cn n := fun x => χ x • Vr x with hu
  have hsum : dbar u z + dz u z = pd 1 u z := by
    simp only [dbar, dz]
    module
  rw [hsum]
  by_cases hz : ‖z‖ ≤ 2
  swap
  · have hz' : 2 < ‖z‖ := not_le.1 hz
    have h0 : u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hχ0 z hz'] with x hx
      show χ x • Vr x = 0
      rw [hx, zero_smul]
    have hpu : ∀ e : ℂ, pd e u z = 0 := fun e => by simp [pd, h0.fderiv_eq]
    have hpc : ∀ e : ℂ, pd e χ z = 0 := fun e => by simp [pd, (hχ0 z hz').fderiv_eq]
    simp only [dbar, hpu, hpc, zero_smul, map_zero, smul_zero, add_zero, sub_zero]
  have hz3 : ‖z‖ < 3 := by linarith
  have hVf : Vr z = f z := (hfV z hz3).eq_of_nhds
  have hpu : ∀ e : ℂ, pd e u z = pd e χ z • f z + χ z • pd e f z := by
    intro e
    have h1 : u =ᶠ[𝓝 z] fun x => χ x • f x := by
      filter_upwards [hfV z hz3] with x hx
      show χ x • Vr x = χ x • f x
      rw [hx]
    have h4 := (hχ.differentiable le_rfl z).hasFDerivAt.smul (hfd z).hasFDerivAt
    simp only [pd]
    rw [h1.fderiv_eq, h4.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    abel
  simp only [dbar]
  rw [hVf, hpu, hpu, map_add (b z), ContinuousLinearMap.map_smul (b z) (χ z), hb z hz]
  simp only [smul_add]
  rw [smul_comm (χ z) ((2:ℝ)⁻¹), smul_comm (χ z) ((2:ℝ)⁻¹), smul_comm (χ z) I]
  abel

/-- Returning to the original scale. -/
theorem exists_back (m : ℕ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → χ z = 1) (hχ2 : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 0)
    {W Vr : ℂ → Cn n} {z₀ : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : 4 * r < ρ) {y₀ : Cn n}
    (hfV : ∀ z : ℂ, ‖z‖ < 3 → Vr z = W (z₀ + r • z) - y₀) {C : ℝ}
    (hu : HC (1/2) (m + 1) (fun z => χ z • Vr z) C) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ =ᶠ[𝓝 z₀] (fun _ => 1) ∧
      tsupport φ ⊆ ball z₀ ρ ∧ ∃ C', HC (1/2) (m + 1) (fun z => φ z • W z) C' := by
  set φ : ℂ → ℝ := fun y => χ (r⁻¹ • (y - z₀)) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    hχ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hsc : ∀ y : ℂ, ‖r⁻¹ • (y - z₀)‖ = ‖y - z₀‖ / r := fun y => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  have hφ0 : ∀ y : ℂ, y ∉ closedBall z₀ (2 * r) → φ y = 0 := by
    intro y hy
    rw [mem_closedBall_iff_norm, not_le] at hy
    refine hχ2 _ ?_
    rw [hsc, le_div_iff₀ hr]
    exact hy.le
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall _ _) hφ0
  have hφsub : tsupport φ ⊆ closedBall z₀ (2 * r) := by
    refine closure_minimal (fun y hy => ?_) isClosed_ball
    by_contra h
    exact hy (hφ0 y h)
  have hφ1 : φ =ᶠ[𝓝 z₀] fun _ => 1 := by
    refine Filter.mem_of_superset (ball_mem_nhds z₀ hr) fun y hy => ?_
    refine hχ1 _ ?_
    rw [hsc, div_le_one hr]
    rw [mem_ball_iff_norm] at hy
    exact hy.le
  refine ⟨φ, hφs, hφc, hφ1, hφsub.trans (closedBall_subset_ball (by linarith)), ?_⟩
  set u : ℂ → Cn n := fun z => χ z • Vr z with hu'
  have e : (fun z => φ z • W z) = fun z => u (r⁻¹ • z + -(r⁻¹ • z₀)) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight y₀) (φ z) := by
    funext z
    have hs : r⁻¹ • z + -(r⁻¹ • z₀) = r⁻¹ • (z - z₀) := by
      rw [smul_sub, ← sub_eq_add_neg]
    rw [hs]
    show φ z • W z = φ z • Vr (r⁻¹ • (z - z₀)) + φ z • y₀
    by_cases h0 : φ z = 0
    · simp only [h0, zero_smul, add_zero]
    have h2 : ‖r⁻¹ • (z - z₀)‖ < 3 := by
      by_contra h
      exact h0 (hχ2 _ (by linarith [not_lt.1 h]))
    have h3 : z₀ + r • (r⁻¹ • (z - z₀)) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    rw [hfV _ h2, h3, ← smul_add, sub_add_cancel]
  obtain ⟨Cφ, _, hφHC⟩ := exists_HC_of_compact (α := 1/2) (by norm_num) (by norm_num) (m + 1)
    hφs hφc
  rw [e]
  exact ⟨_, (hu.comp_affine (by norm_num) (by norm_num) r⁻¹ (-(r⁻¹ • z₀))).add
    (hφHC.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight y₀))⟩

theorem exists_step_coords (ops : CauchyOps n) (m : ℕ) (A : Cn n → Cn n →L[ℝ] Cn n)
    (V : Set (Cn n)) (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V) (W : ℂ → Cn n)
    (hW : ContDiff ℝ 1 W) (C : ℝ) (hWC : HC (1/2) m W C) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hWV : W z₀ ∈ V) (hJ : ∀ x, A (W z₀) x = I • x)
    (heq : ∀ z ∈ ball z₀ ρ, pd I W z = A (W z) (pd 1 W z)) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ =ᶠ[𝓝 z₀] (fun _ => 1) ∧
      tsupport φ ⊆ ball z₀ ρ ∧ ∃ C', HC (1/2) (m + 1) (fun z => φ z • W z) C' := by
  set y₀ := W z₀ with hy₀
  obtain ⟨δ, hδ, Φ, hΦs, hΦc, hΦ0, hΦa⟩ := exists_coefficient A V hV hA y₀ hWV hJ
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩
  let ψ₂ : ContDiffBump (0 : ℂ) := ⟨3, 4, three_pos, by norm_num⟩
  obtain ⟨KΦ, hKΦ, hcomp⟩ := exists_HC_comp (F := Cn n) (α := 1/2) (by norm_num) m Φ hΦs hΦc
  obtain ⟨Cψ, hCψ, hψ⟩ := exists_HC_of_compact (α := 1/2) (by norm_num) (by norm_num) m
    (f := ψ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨KV, hKV, hresc⟩ := exists_HC_rescale (α := 1/2) (by norm_num) (by norm_num) m
    ψ₂ ψ₂.contDiff ψ₂.hasCompactSupport
  obtain ⟨ε, hε, hstep⟩ := exists_step ops m
  obtain ⟨r, hr0, hr1, hrρ, hrη, hrε⟩ := exists_scale (KV * C) (2 ^ (m + 1) * Cψ) KΦ ρ δ ε
    hρ hδ hε
  set η := KV * C * r ^ (1/2 : ℝ) with hη
  set Vr : ℂ → Cn n := fun z => ψ₂ z • (W (z₀ + r • z) - y₀) with hVr
  have hVHC : HC (1/2) m Vr η := hresc W C z₀ r hr0 hr1.le hWC
  set b : ℂ → Cn n →L[ℝ] Cn n := fun z => scal (ψ z) (Φ (Vr z)) with hb
  set k : ℂ → Cn n := fun z => (2:ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) -
    b z (pd 1 χ z • Vr z) with hk
  have hbHC : HC (1/2) m b ε := by
    have h1 := hcomp Vr η (le_of_lt (lt_of_lt_of_le hrη (min_le_left _ _))) hVHC
    have e : (fun z => Φ (Vr z) - Φ 0) = fun z => Φ (Vr z) := by
      funext z; rw [hΦ0, sub_zero]
    rw [e] at h1
    exact HC.mono (D := ε) (HC.scalar hψ h1) hrε.le
  have hχs : ∀ e : ℂ, ∃ C₁, 0 ≤ C₁ ∧ HC (1/2) m (pd e χ) C₁ := fun e =>
    exists_HC_of_compact (by norm_num) (by norm_num) m (contDiff_pd χ.contDiff e)
      (hasCompactSupport_pd χ.hasCompactSupport e)
  have hkHC : ∃ Ck, HC (1/2) m k Ck := by
    obtain ⟨C₁, _, h1⟩ := hχs 1
    obtain ⟨C₂, _, h2⟩ := hχs I
    have t1 := HC.scalar h1 hVHC
    have t2 := HC.scalar h2 hVHC
    have t4 := (t1.add (t2.clm (mulI n))).clm ((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Cn n))
    have t5 := HC.bilin (ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)) hbHC t1
    have t6 := t4.add (t5.clm (-ContinuousLinearMap.id ℝ (Cn n)))
    have e : k = fun z => ((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Cn n))
        (scal (pd 1 χ z) (Vr z) + mulI n (scal (pd I χ z) (Vr z))) +
        (-ContinuousLinearMap.id ℝ (Cn n))
          (ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n) (b z) (scal (pd 1 χ z) (Vr z))) := by
      funext z
      exact sub_eq_add_neg _ _
    rw [e]
    exact ⟨_, t6⟩
  obtain ⟨Ck, hkHC⟩ := hkHC
  have hχ0 : ∀ z : ℂ, 2 < ‖z‖ → (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    refine Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
      fun x (hx : 2 < ‖x‖) => ?_
    exact χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  have hχz : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  have hχ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)
  have hks : ∀ z, 3 < ‖z‖ → k z = 0 := by
    intro z hz
    have h : ∀ e : ℂ, pd e χ z = 0 := fun e => by
      simp [pd, (hχ0 z (by linarith)).fderiv_eq]
    show (2:ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - b z (pd 1 χ z • Vr z) = 0
    rw [h, h, zero_smul, smul_zero, add_zero, smul_zero, map_zero, sub_zero]
  have hbs : ∀ z, 3 < ‖z‖ → b z = 0 := by
    intro z hz
    have : ψ z = 0 := ψ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    show scal (ψ z) (Φ (Vr z)) = 0
    rw [this]
    exact scal_zero _
  have hVc : ContDiff ℝ 1 Vr :=
    ψ₂.contDiff.smul ((hW.comp (contDiff_const.add (contDiff_const_smul r))).sub contDiff_const)
  set u : ℂ → Cn n := fun z => χ z • Vr z with hu
  have huc : ContDiff ℝ 1 u := χ.contDiff.smul hVc
  have hus : ∀ z, 3 < ‖z‖ → u z = 0 := by
    intro z hz
    show χ z • Vr z = 0
    rw [hχz z (by linarith), zero_smul]
  set f : ℂ → Cn n := fun z => W (z₀ + r • z) - y₀ with hf
  have hfV : ∀ z : ℂ, ‖z‖ < 3 → Vr =ᶠ[𝓝 z] f := by
    intro z hz
    refine Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
      fun x (hx : ‖x‖ < 3) => ?_
    have : ψ₂ x = 1 :=
      ψ₂.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx.le)
    show ψ₂ x • (W (z₀ + r • x) - y₀) = W (z₀ + r • x) - y₀
    rw [this, one_smul]
  have hball : ∀ z : ℂ, ‖z‖ < 3 → z₀ + r • z ∈ ball z₀ ρ := by
    intro z hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith
  have hWd := hW.differentiable le_rfl
  have hfd : ∀ z, HasFDerivAt f ((fderiv ℝ W (z₀ + r • z)).comp
      (r • ContinuousLinearMap.id ℝ ℂ)) z := fun z =>
    ((hWd _).hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul r).const_add z₀)).sub_const _
  have hpf : ∀ e z : ℂ, pd e f z = r • pd e W (z₀ + r • z) := by
    intro e z
    simp only [pd]
    rw [(hfd z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul]
  have hbf : ∀ z : ℂ, ‖z‖ ≤ 2 →
      b z (pd 1 f z) = (2:ℝ)⁻¹ • (pd 1 f z + I • pd I f z) := by
    intro z hz
    have hz3 : ‖z‖ < 3 := by linarith
    have h1 : ψ z = 1 :=
      ψ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)
    have h2 : ‖Vr z‖ ≤ δ :=
      (hVHC.holBd.bound z).trans (le_of_lt (lt_of_lt_of_le hrη (min_le_right _ _)))
    have h3 : y₀ + Vr z = W (z₀ + r • z) := by
      rw [(hfV z hz3).eq_of_nhds]
      simp only [hf]
      abel
    have h4 : pd I f z = A (W (z₀ + r • z)) (pd 1 f z) := by
      rw [hpf, hpf, heq _ (hball z hz3), ContinuousLinearMap.map_smul]
    have e : b z = Φ (Vr z) := by
      show scal (ψ z) (Φ (Vr z)) = _
      rw [h1]
      exact scal_one _
    rw [e, hΦa _ h2, h3, h4]
  have hequ : ∀ z, dbar u z = k z + b z (dbar u z + dz u z) := fun z =>
    cutoff_equation (χ := χ) χ.contDiff hχ0 (fun z => (hfd z).differentiableAt) hfV b hbf z
  obtain ⟨Cu, hu'⟩ := hstep b k u Ck hbHC hbs hkHC hks huc hus hequ
  exact exists_back m (χ := χ) χ.contDiff hχ1 hχz hr0 (by linarith)
    (fun z hz => (hfV z hz).eq_of_nhds) hu'

theorem contDiff_smul_of_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsup : tsupport φ ⊆ ball 0 1) {v : ℂ → E}
    (hv : ContDiffOn ℝ 1 v (ball 0 1)) : ContDiff ℝ 1 (fun z => φ z • v z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ ball (0:ℂ) 1
  · exact (hφ.of_le (by exact_mod_cast le_top)).contDiffAt.smul
      (hv.contDiffAt (isOpen_ball.mem_nhds hz))
  · have h1 : φ =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hz (hsup h)
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy
    show φ y • v y = 0
    rw [show φ y = 0 from hy]
    exact zero_smul ℝ _

/-- Interior smoothness, given the Cauchy and Beurling transforms. -/
theorem smooth_of_ops (ops : ∀ n, CauchyOps n) : ImplicitAtlas.Full.GW.C1SolutionSmooth := by
  intro E _ _ _ A V hV hA hA2 v hvV hv heq
  have P : ∀ m : ℕ, ∀ z₀ ∈ ball (0:ℂ) 1, ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      φ =ᶠ[𝓝 z₀] (fun _ => 1) ∧ tsupport φ ⊆ ball 0 1 ∧
      ∃ C, HC (1/2) m (fun z => φ z • v z) C := by
    intro m
    induction m with
    | zero =>
      intro z₀ hz₀
      have h1 : ‖z₀‖ < 1 := by rwa [mem_ball, dist_zero_right] at hz₀
      let φ : ContDiffBump z₀ := ⟨(1 - ‖z₀‖)/4, (1 - ‖z₀‖)/2, by linarith, by linarith⟩
      have hsub : tsupport φ ⊆ ball 0 1 := by
        rw [φ.tsupport_eq]
        refine closedBall_subset_ball' ?_
        rw [dist_zero_right]
        show (1 - ‖z₀‖)/2 + ‖z₀‖ < 1
        linarith
      have hc := contDiff_smul_of_tsupport φ.contDiff hsub hv
      have hs : HasCompactSupport (fun z => φ z • v z) := φ.hasCompactSupport.smul_right
      obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact hc hs
      exact ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.eventuallyEq_one, hsub, _,
        holBd_of_lip (by norm_num) (by norm_num) hM hL hb hl⟩
    | succ m ih =>
      intro z₀ hz₀
      obtain ⟨φ₀, hφ₀, hφ₀c, hφ₀1, hφ₀s, C₀, hC₀⟩ := ih z₀ hz₀
      obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
        (hφ₀1.and (isOpen_ball.eventually_mem hz₀))
      have hz₀ρ : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
      have hy : v z₀ ∈ V := hvV hz₀
      obtain ⟨n, e, he⟩ := exists_complex_coords (A (v z₀)) (hA2 _ hy)
      set W₀ : ℂ → E := fun z => φ₀ z • v z with hW₀
      have hW₀c := contDiff_smul_of_tsupport hφ₀ hφ₀s hv
      set eL : E →L[ℝ] Cn n := (e : E →L[ℝ] Cn n) with heL
      set eS : Cn n →L[ℝ] E := (e.symm : Cn n →L[ℝ] E) with heS
      set W : ℂ → Cn n := fun z => eL (W₀ z) with hW
      have hWc : ContDiff ℝ 1 W := eL.contDiff.comp hW₀c
      have hWC : HC (1/2) m W (‖eL‖ * C₀) := hC₀.clm eL
      set A' : Cn n → Cn n →L[ℝ] Cn n := fun y => eL.comp ((A (e.symm y)).comp eS) with hA'
      set V' : Set (Cn n) := e.symm ⁻¹' V with hV'
      have hV'o : IsOpen V' := hV.preimage e.symm.continuous
      have hA's : ContDiffOn ℝ ∞ A' V' :=
        contDiffOn_const.clm_comp ((hA.comp e.symm.contDiff.contDiffOn
          (fun _ h => h)).clm_comp contDiffOn_const)
      have hWv : ∀ z ∈ ball z₀ ρ, W z = e (v z) := by
        intro z hz
        show e (φ₀ z • v z) = e (v z)
        rw [(hρ' z hz).1, one_smul]
      have hsW : ∀ z ∈ ball z₀ ρ, e.symm (W z) = v z := fun z hz => by
        rw [hWv z hz, e.symm_apply_apply]
      have hWV : W z₀ ∈ V' := by
        show e.symm (W z₀) ∈ V
        rw [hsW z₀ hz₀ρ]; exact hy
      have hJ : ∀ x, A' (W z₀) x = I • x := by
        intro x
        show e (A (e.symm (W z₀)) (e.symm x)) = I • x
        rw [hsW z₀ hz₀ρ, he, e.apply_symm_apply]
      have heq' : ∀ z ∈ ball z₀ ρ, pd I W z = A' (W z) (pd 1 W z) := by
        intro z hz
        have hz1 := (hρ' z hz).2
        have hvd : DifferentiableAt ℝ v z :=
          (hv.contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt le_rfl
        have h1 : W =ᶠ[𝓝 z] fun x => eL (v x) :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun x hx => hWv x hx
        have h2 : ∀ a : ℂ, pd a W z = e (fderiv ℝ v z a) := by
          intro a
          simp only [pd]
          have h3 : HasFDerivAt (fun x => eL (v x)) (eL.comp (fderiv ℝ v z)) z :=
            eL.hasFDerivAt.comp z hvd.hasFDerivAt
          rw [h1.fderiv_eq, h3.fderiv]
          rfl
        show pd I W z = e (A (e.symm (W z)) (e.symm (pd 1 W z)))
        rw [h2, h2, hsW z hz, e.symm_apply_apply, heq z hz1]
      obtain ⟨φ, hφ, hφc, hφ1, hφs, C', hC'⟩ := exists_step_coords (ops n) m A' V' hV'o hA's W hWc
        _ hWC z₀ ρ hρ hWV hJ heq'
      refine ⟨φ, hφ, hφc, hφ1, hφs.trans fun z hz => (hρ' z hz).2, ‖eS‖ * C', ?_⟩
      have e1 : (fun z => φ z • v z) = fun z => eS (φ z • W z) := by
        funext z
        rw [ContinuousLinearMap.map_smul]
        by_cases h0 : φ z = 0
        · rw [h0, zero_smul, zero_smul]
        have hz : z ∈ ball z₀ ρ := hφs (subset_tsupport _ h0)
        show φ z • v z = φ z • e.symm (W z)
        rw [hsW z hz]
      rw [e1]
      exact hC'.clm eS
  refine ⟨1, one_pos, contDiffOn_infty.2 fun m z hz => ?_⟩
  obtain ⟨φ, _, _, hφ1, _, C, hC⟩ := P m z hz
  have h1 := hC.contDiff (by norm_num)
  refine (h1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hφ1] with y hy
  show v y = φ y • v y
  rw [hy, one_smul]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
