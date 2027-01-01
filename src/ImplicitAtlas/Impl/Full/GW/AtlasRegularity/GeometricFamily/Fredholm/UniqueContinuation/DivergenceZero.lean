import Mathlib

/-!
# Partial-Derivative Interfaces, 2D Divergence Vanishing, and Gaussian Weight

Defines `HasMixedPartials`, `HasSecondPartials`, proves `∫ ∂_x H = 0` and `∫ ∂_y K = 0`
for compactly supported `C¹` functions on `ℝ × ℝ`, and verifies the exact Laplacian of
the globally smooth Gaussian Carleman weight `gaussWeight τ lam (x, y) = τ exp(-λ(x² + y²))`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Filter Topology

/-- A function `f : ℝ × ℝ → ℂ` with continuous first partials and common mixed partial. -/
structure HasMixedPartials (f f_x f_y f_xy : ℝ × ℝ → ℂ) : Prop where
  cont_f : Continuous f
  cont_x : Continuous f_x
  cont_y : Continuous f_y
  cont_xy : Continuous f_xy
  deriv_x : ∀ x y, HasDerivAt (fun s => f (s, y)) (f_x (x, y)) x
  deriv_y : ∀ x y, HasDerivAt (fun t => f (x, t)) (f_y (x, y)) y
  deriv_xy : ∀ x y, HasDerivAt (fun s => f_y (s, y)) (f_xy (x, y)) x
  deriv_yx : ∀ x y, HasDerivAt (fun t => f_x (x, t)) (f_xy (x, y)) y

/-- A real weight `ψ : ℝ × ℝ → ℝ` with continuous partial derivatives through order 2. -/
structure HasSecondPartials (ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ) : Prop where
  cont_ψ : Continuous ψ
  cont_x : Continuous ψ_x
  cont_y : Continuous ψ_y
  cont_xx : Continuous ψ_xx
  cont_xy : Continuous ψ_xy
  cont_yy : Continuous ψ_yy
  deriv_x : ∀ x y, HasDerivAt (fun s => ψ (s, y)) (ψ_x (x, y)) x
  deriv_y : ∀ x y, HasDerivAt (fun t => ψ (x, t)) (ψ_y (x, y)) y
  deriv_xx : ∀ x y, HasDerivAt (fun s => ψ_x (s, y)) (ψ_xx (x, y)) x
  deriv_xy : ∀ x y, HasDerivAt (fun s => ψ_y (s, y)) (ψ_xy (x, y)) x
  deriv_yx : ∀ x y, HasDerivAt (fun t => ψ_x (x, t)) (ψ_xy (x, y)) y
  deriv_yy : ∀ x y, HasDerivAt (fun t => ψ_y (x, t)) (ψ_yy (x, y)) y

/-! ### Vanishing of integrals of compactly supported partial derivatives -/

private theorem integral_deriv_zero_of_compactSupport_1d {h h' : ℝ → ℝ}
    (h_supp : HasCompactSupport h) (hh' : Continuous h')
    (hderiv : ∀ x, HasDerivAt h (h' x) x) : ∫ x : ℝ, h' x = 0 := by
  obtain ⟨R, hR⟩ := h_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hzero_out : ∀ x, M ≤ |x| → h x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    dsimp only [M] at hx; linarith [le_max_left R 0]
  have h'zero_out : ∀ x, M < |x| → h' x = 0 := by
    intro x hx
    have hopen : IsOpen {t : ℝ | M < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : h =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun t ht => hzero_out t ht.le
    exact (hderiv x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
  let a : ℝ := -(M + 1)
  let b : ℝ := M + 1
  have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [le_max_right R 0]
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hcompl : ∀ x ∉ Ioc a b, h' x = 0 := by
    intro x hx
    apply h'zero_out
    by_contra hle; push_neg at hle; rw [abs_le] at hle
    exact hx ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hh'.intervalIntegrable a b)]
  have hb : h b = 0 := hzero_out b (by dsimp only [b]; rw [abs_of_pos (by linarith)]; linarith)
  have ha : h a = 0 := hzero_out a (by dsimp only [a]; rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hb, ha, sub_self]

theorem integral_partial_x_eq_zero {H H_x : ℝ × ℝ → ℝ}
    (h_supp : HasCompactSupport H) (hHx : Continuous H_x)
    (hderiv : ∀ x y, HasDerivAt (fun s => H (s, y)) (H_x (x, y)) x) :
    ∫ p : ℝ × ℝ, H_x p = 0 := by
  have hHx_supp : HasCompactSupport H_x :=
    HasCompactSupport.of_support_subset_isCompact h_supp.isCompact fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport H)ᶜ := (isClosed_tsupport H).isOpen_compl
      have hev : (fun s => H (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        Filter.eventually_of_mem
          ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun s hs => image_eq_zero_of_nmem_tsupport hs
      exact hp ((hderiv p.1 p.2).unique ((hasDerivAt_const p.1 0).congr_of_eventuallyEq hev))
  have hHx_int : Integrable H_x (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hHx.integrable_of_hasCompactSupport hHx_supp
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm H_x hHx_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have hslice_supp : HasCompactSupport (fun s => H (s, y)) := by
    obtain ⟨R, hR⟩ := h_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun s hs => ?_
    have hmem := hR (subset_tsupport H hs)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    exact (le_max_left ‖s‖ ‖y‖).trans hmem
  exact integral_deriv_zero_of_compactSupport_1d hslice_supp
    (hHx.comp (continuous_id.prod_mk continuous_const)) (fun x => hderiv x y)

theorem integral_partial_y_eq_zero {K K_y : ℝ × ℝ → ℝ}
    (h_supp : HasCompactSupport K) (hKy : Continuous K_y)
    (hderiv : ∀ x y, HasDerivAt (fun t => K (x, t)) (K_y (x, y)) y) :
    ∫ p : ℝ × ℝ, K_y p = 0 := by
  have hKy_supp : HasCompactSupport K_y :=
    HasCompactSupport.of_support_subset_isCompact h_supp.isCompact fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport K)ᶜ := (isClosed_tsupport K).isOpen_compl
      have hev : (fun t => K (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        Filter.eventually_of_mem
          ((continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun t ht => image_eq_zero_of_nmem_tsupport ht
      exact hp ((hderiv p.1 p.2).unique ((hasDerivAt_const p.2 0).congr_of_eventuallyEq hev))
  have hKy_int : Integrable K_y (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hKy.integrable_of_hasCompactSupport hKy_supp
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod K_y hKy_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  have hslice_supp : HasCompactSupport (fun t => K (x, t)) := by
    obtain ⟨R, hR⟩ := h_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun t ht => ?_
    have hmem := hR (subset_tsupport K ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    exact (le_max_right ‖x‖ ‖t‖).trans hmem
  exact integral_deriv_zero_of_compactSupport_1d hslice_supp
    (hKy.comp (continuous_const.prod_mk continuous_id)) (fun y => hderiv x y)

/-! ### Globally smooth Gaussian Carleman weight -/

/-- `ψ_{τ,λ}(x, y) = τ * exp (-λ * (x² + y²))`. -/
def gaussWeight (τ lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  τ * Real.exp (-lam * (p.1 ^ 2 + p.2 ^ 2))

theorem gaussWeight_continuous (τ lam : ℝ) : Continuous (gaussWeight τ lam) :=
  continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))))

theorem gaussWeight_hasSecondPartials (τ lam : ℝ) :
    HasSecondPartials
      (gaussWeight τ lam)
      (fun p => -2 * lam * p.1 * gaussWeight τ lam p)
      (fun p => -2 * lam * p.2 * gaussWeight τ lam p)
      (fun p => (-2 * lam + 4 * lam ^ 2 * p.1 ^ 2) * gaussWeight τ lam p)
      (fun p => (4 * lam ^ 2 * p.1 * p.2) * gaussWeight τ lam p)
      (fun p => (-2 * lam + 4 * lam ^ 2 * p.2 ^ 2) * gaussWeight τ lam p) := by
  have hc := gaussWeight_continuous τ lam
  have hdx : ∀ x y, HasDerivAt (fun s => gaussWeight τ lam (s, y))
      (-2 * lam * x * gaussWeight τ lam (x, y)) x := fun x y => by
    have hq : HasDerivAt (fun s : ℝ => -lam * (s ^ 2 + y ^ 2)) (-2 * lam * x) x := by
      convert (((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (-lam)) using 1; ring
    convert (hq.exp.const_mul τ) using 1; dsimp only [gaussWeight]; ring
  have hdy : ∀ x y, HasDerivAt (fun t => gaussWeight τ lam (x, t))
      (-2 * lam * y * gaussWeight τ lam (x, y)) y := fun x y => by
    have hq : HasDerivAt (fun t : ℝ => -lam * (x ^ 2 + t ^ 2)) (-2 * lam * y) y := by
      convert (((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (-lam)) using 1; ring
    convert (hq.exp.const_mul τ) using 1; dsimp only [gaussWeight]; ring
  exact
    { cont_ψ := hc
      cont_x := (continuous_const.mul continuous_fst).mul hc
      cont_y := (continuous_const.mul continuous_snd).mul hc
      cont_xx := (continuous_const.add (continuous_const.mul (continuous_fst.pow 2))).mul hc
      cont_xy := ((continuous_const.mul continuous_fst).mul continuous_snd).mul hc
      cont_yy := (continuous_const.add (continuous_const.mul (continuous_snd.pow 2))).mul hc
      deriv_x := hdx
      deriv_y := hdy
      deriv_xx := fun x y => by convert ((hasDerivAt_id x).const_mul (-2 * lam)).mul (hdx x y) using 1; simp only [id_eq]; ring
      deriv_xy := fun x y => by convert (hdx x y).const_mul (-2 * lam * y) using 1; ring
      deriv_yx := fun x y => by convert (hdy x y).const_mul (-2 * lam * x) using 1; ring
      deriv_yy := fun x y => by convert ((hasDerivAt_id y).const_mul (-2 * lam)).mul (hdy x y) using 1; simp only [id_eq]; ring }

theorem gaussWeight_laplacian_eq (τ lam : ℝ) (p : ℝ × ℝ) :
    (-2 * lam + 4 * lam ^ 2 * p.1 ^ 2) * gaussWeight τ lam p +
    (-2 * lam + 4 * lam ^ 2 * p.2 ^ 2) * gaussWeight τ lam p =
    4 * τ * lam * (lam * (p.1 ^ 2 + p.2 ^ 2) - 1) * Real.exp (-lam * (p.1 ^ 2 + p.2 ^ 2)) := by
  dsimp only [gaussWeight]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
