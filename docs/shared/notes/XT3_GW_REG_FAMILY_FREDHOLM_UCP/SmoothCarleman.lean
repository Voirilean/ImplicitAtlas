import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.DivergenceZero

/-!
# Smooth 2D Carleman Estimate for `∂_x + i ∂_y`

Proves the exact 2D Carleman inequality
`∫ p, (ψ_xx p + ψ_yy p) * ‖f p‖² * exp (2 * ψ p) ≤ ∫ p, ‖f_x p + I * f_y p‖² * exp (2 * ψ p)`
for compactly supported `f : ℝ × ℝ → ℂ` satisfying `HasMixedPartials` and real weight `ψ`
satisfying `HasSecondPartials`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Filter Topology

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring

private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => (f s).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => (f s).im) f'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem carleman_pointwise_alg (gr gi gxr gxi gyr gyi gxyr gxyi ψx ψy ψxx ψyy : ℝ) :
    ((gxr - gyi - ψx * gr + ψy * gi) ^ 2 + (gxi + gyr - ψx * gi - ψy * gr) ^ 2) =
    ((-gyi - ψx * gr) ^ 2 + (gyr - ψx * gi) ^ 2) +
    ((gxr + ψy * gi) ^ 2 + (gxi - ψy * gr) ^ 2) +
    ((ψxx + ψyy) * (gr ^ 2 + gi ^ 2) +
      ((gxi * gyr + gi * gxyr - gxr * gyi - gr * gxyi) -
        (ψxx * (gr ^ 2 + gi ^ 2) + ψx * (2 * (gr * gxr + gi * gxi)))) +
      ((gyr * gxi + gr * gxyi - gyi * gxr - gi * gxyr) -
        (ψyy * (gr ^ 2 + gi ^ 2) + ψy * (2 * (gr * gyr + gi * gyi))))) := by
  ring

private def carlemanH (g g_y : ℝ × ℝ → ℂ) (ψ_x : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((g p).im * (g_y p).re - (g p).re * (g_y p).im) - ψ_x p * ‖g p‖ ^ 2

private def carlemanK (g g_x : ℝ × ℝ → ℂ) (ψ_y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((g p).re * (g_x p).im - (g p).im * (g_x p).re) - ψ_y p * ‖g p‖ ^ 2

private def carlemanHx (g g_x g_y g_xy : ℝ × ℝ → ℂ) (ψ_x ψ_xx : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((g_x p).im * (g_y p).re + (g p).im * (g_xy p).re -
    (g_x p).re * (g_y p).im - (g p).re * (g_xy p).im) -
  (ψ_xx p * ‖g p‖ ^ 2 + ψ_x p * (2 * ((g p).re * (g_x p).re + (g p).im * (g_x p).im)))

private def carlemanKy (g g_x g_y g_xy : ℝ × ℝ → ℂ) (ψ_y ψ_yy : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((g_y p).re * (g_x p).im + (g p).re * (g_xy p).im -
    (g_y p).im * (g_x p).re - (g p).im * (g_xy p).re) -
  (ψ_yy p * ‖g p‖ ^ 2 + ψ_y p * (2 * ((g p).re * (g_y p).re + (g p).im * (g_y p).im)))

private theorem carlemanHx_props {g g_x g_y g_xy : ℝ × ℝ → ℂ} {ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ}
    (hg : HasMixedPartials g g_x g_y g_xy) (hg_supp : HasCompactSupport g)
    (hψ : HasSecondPartials ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy) :
    Integrable (carlemanHx g g_x g_y g_xy ψ_x ψ_xx) volume ∧
    ∫ p : ℝ × ℝ, carlemanHx g g_x g_y g_xy ψ_x ψ_xx p = 0 := by
  have hH_supp : HasCompactSupport (carlemanH g g_y ψ_x) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot; exact hp (by simp [carlemanH, image_eq_zero_of_nmem_tsupport hnot])
  have hderiv_H : ∀ x y, HasDerivAt (fun s => carlemanH g g_y ψ_x (s, y))
      (carlemanHx g g_x g_y g_xy ψ_x ψ_xx (x, y)) x := fun x y => by
    have hgre := hasDerivAt_re (hg.deriv_x x y)
    have hgim := hasDerivAt_im (hg.deriv_x x y)
    have hgyre := hasDerivAt_re (hg.deriv_xy x y)
    have hgyim := hasDerivAt_im (hg.deriv_xy x y)
    have hnorm : HasDerivAt (fun s => ‖g (s, y)‖ ^ 2)
        (2 * ((g (x, y)).re * (g_x (x, y)).re + (g (x, y)).im * (g_x (x, y)).im)) x := by
      have hsq : (fun s => ‖g (s, y)‖ ^ 2) = fun s => (g (s, y)).re ^ 2 + (g (s, y)).im ^ 2 :=
        funext fun s => complex_norm_sq_eq _
      rw [hsq]
      exact ((hgre.pow 2).add (hgim.pow 2)).congr_deriv (by ring)
    exact (((hgim.mul hgyre).sub (hgre.mul hgyim)).sub ((hψ.deriv_xx x y).mul hnorm)).congr_deriv
      (by dsimp only [carlemanHx]; ring)
  have hgre_c := Complex.continuous_re.comp hg.cont_f
  have hgim_c := Complex.continuous_im.comp hg.cont_f
  have hgxre_c := Complex.continuous_re.comp hg.cont_x
  have hgxim_c := Complex.continuous_im.comp hg.cont_x
  have hgyre_c := Complex.continuous_re.comp hg.cont_y
  have hgyim_c := Complex.continuous_im.comp hg.cont_y
  have hgxyre_c := Complex.continuous_re.comp hg.cont_xy
  have hgxyim_c := Complex.continuous_im.comp hg.cont_xy
  have hcont_Hx : Continuous (carlemanHx g g_x g_y g_xy ψ_x ψ_xx) :=
    ((((hgxim_c.mul hgyre_c).add (hgim_c.mul hgxyre_c)).sub (hgxre_c.mul hgyim_c)).sub
      (hgre_c.mul hgxyim_c)).sub
    ((hψ.cont_xx.mul (hg.cont_f.norm.pow 2)).add
      (hψ.cont_x.mul (continuous_const.mul ((hgre_c.mul hgxre_c).add (hgim_c.mul hgxim_c)))))
  have hcs_Hx : HasCompactSupport (carlemanHx g g_x g_y g_xy ψ_x ψ_xx) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hev : (fun s => carlemanH g g_y ψ_x (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        Filter.eventually_of_mem
          ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun s hs => by
            have hg0 : g (s, p.2) = 0 := image_eq_zero_of_nmem_tsupport (show (s, p.2) ∉ tsupport g from hs)
            simp [carlemanH, hg0]
      exact hp ((hderiv_H p.1 p.2).unique ((hasDerivAt_const p.1 0).congr_of_eventuallyEq hev))
  exact ⟨hcont_Hx.integrable_of_hasCompactSupport hcs_Hx,
    integral_partial_x_eq_zero hH_supp hcont_Hx hderiv_H⟩

private theorem carlemanKy_props {g g_x g_y g_xy : ℝ × ℝ → ℂ} {ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ}
    (hg : HasMixedPartials g g_x g_y g_xy) (hg_supp : HasCompactSupport g)
    (hψ : HasSecondPartials ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy) :
    Integrable (carlemanKy g g_x g_y g_xy ψ_y ψ_yy) volume ∧
    ∫ p : ℝ × ℝ, carlemanKy g g_x g_y g_xy ψ_y ψ_yy p = 0 := by
  have hK_supp : HasCompactSupport (carlemanK g g_x ψ_y) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot; exact hp (by simp [carlemanK, image_eq_zero_of_nmem_tsupport hnot])
  have hderiv_K : ∀ x y, HasDerivAt (fun t => carlemanK g g_x ψ_y (x, t))
      (carlemanKy g g_x g_y g_xy ψ_y ψ_yy (x, y)) y := fun x y => by
    have hgre := hasDerivAt_re (hg.deriv_y x y)
    have hgim := hasDerivAt_im (hg.deriv_y x y)
    have hgxre := hasDerivAt_re (hg.deriv_yx x y)
    have hgxim := hasDerivAt_im (hg.deriv_yx x y)
    have hnorm : HasDerivAt (fun t => ‖g (x, t)‖ ^ 2)
        (2 * ((g (x, y)).re * (g_y (x, y)).re + (g (x, y)).im * (g_y (x, y)).im)) y := by
      have hsq : (fun t => ‖g (x, t)‖ ^ 2) = fun t => (g (x, t)).re ^ 2 + (g (x, t)).im ^ 2 :=
        funext fun t => complex_norm_sq_eq _
      rw [hsq]
      exact ((hgre.pow 2).add (hgim.pow 2)).congr_deriv (by ring)
    exact (((hgre.mul hgxim).sub (hgim.mul hgxre)).sub ((hψ.deriv_yy x y).mul hnorm)).congr_deriv
      (by dsimp only [carlemanKy]; ring)
  have hgre_c := Complex.continuous_re.comp hg.cont_f
  have hgim_c := Complex.continuous_im.comp hg.cont_f
  have hgxre_c := Complex.continuous_re.comp hg.cont_x
  have hgxim_c := Complex.continuous_im.comp hg.cont_x
  have hgyre_c := Complex.continuous_re.comp hg.cont_y
  have hgyim_c := Complex.continuous_im.comp hg.cont_y
  have hgxyre_c := Complex.continuous_re.comp hg.cont_xy
  have hgxyim_c := Complex.continuous_im.comp hg.cont_xy
  have hcont_Ky : Continuous (carlemanKy g g_x g_y g_xy ψ_y ψ_yy) :=
    ((((hgyre_c.mul hgxim_c).add (hgre_c.mul hgxyim_c)).sub (hgyim_c.mul hgxre_c)).sub
      (hgim_c.mul hgxyre_c)).sub
    ((hψ.cont_yy.mul (hg.cont_f.norm.pow 2)).add
      (hψ.cont_y.mul (continuous_const.mul ((hgre_c.mul hgyre_c).add (hgim_c.mul hgyim_c)))))
  have hcs_Ky : HasCompactSupport (carlemanKy g g_x g_y g_xy ψ_y ψ_yy) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hev : (fun t => carlemanK g g_x ψ_y (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        Filter.eventually_of_mem
          ((continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun t ht => by
            have hg0 : g (p.1, t) = 0 := image_eq_zero_of_nmem_tsupport (show (p.1, t) ∉ tsupport g from ht)
            simp [carlemanK, hg0]
      exact hp ((hderiv_K p.1 p.2).unique ((hasDerivAt_const p.2 0).congr_of_eventuallyEq hev))
  exact ⟨hcont_Ky.integrable_of_hasCompactSupport hcs_Ky,
    integral_partial_y_eq_zero hK_supp hcont_Ky hderiv_K⟩

private theorem carleman_pointwise_le (g g_x g_y g_xy : ℝ × ℝ → ℂ)
    (ψ_x ψ_y ψ_xx ψ_yy : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 + carlemanHx g g_x g_y g_xy ψ_x ψ_xx p +
      carlemanKy g g_x g_y g_xy ψ_y ψ_yy p ≤
      ‖(g_x p + Complex.I * g_y p) - ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2 := by
  have hnonneg : 0 ≤ ((-((g_y p).im) - ψ_x p * (g p).re) ^ 2 + ((g_y p).re - ψ_x p * (g p).im) ^ 2) +
      (((g_x p).re + ψ_y p * (g p).im) ^ 2 + ((g_x p).im - ψ_y p * (g p).re) ^ 2) := by positivity
  have halg := carleman_pointwise_alg (g p).re (g p).im (g_x p).re (g_x p).im
    (g_y p).re (g_y p).im (g_xy p).re (g_xy p).im (ψ_x p) (ψ_y p) (ψ_xx p) (ψ_yy p)
  have hlhs_rw : ‖(g_x p + Complex.I * g_y p) - ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2 =
      ((g_x p).re - (g_y p).im - ψ_x p * (g p).re + ψ_y p * (g p).im) ^ 2 +
      ((g_x p).im + (g_y p).re - ψ_x p * (g p).im - ψ_y p * (g p).re) ^ 2 := by
    rw [complex_norm_sq_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrhs_rw : (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 + carlemanHx g g_x g_y g_xy ψ_x ψ_xx p +
      carlemanKy g g_x g_y g_xy ψ_y ψ_yy p =
      (ψ_xx p + ψ_yy p) * ((g p).re ^ 2 + (g p).im ^ 2) +
      (((g_x p).im * (g_y p).re + (g p).im * (g_xy p).re - (g_x p).re * (g_y p).im - (g p).re * (g_xy p).im) -
        (ψ_xx p * ((g p).re ^ 2 + (g p).im ^ 2) + ψ_x p * (2 * ((g p).re * (g_x p).re + (g p).im * (g_x p).im)))) +
      (((g_y p).re * (g_x p).im + (g p).re * (g_xy p).im - (g_y p).im * (g_x p).re - (g p).im * (g_xy p).re) -
        (ψ_yy p * ((g p).re ^ 2 + (g p).im ^ 2) + ψ_y p * (2 * ((g p).re * (g_y p).re + (g p).im * (g_y p).im)))) := by
    dsimp only [carlemanHx, carlemanKy]; simp only [complex_norm_sq_eq]
  rw [hlhs_rw, hrhs_rw]; linarith only [hnonneg, halg]

/-- Core algebraic Carleman identity for `g` with mixed partials and real weight `ψ`. -/
theorem carleman_conjugated {g g_x g_y g_xy : ℝ × ℝ → ℂ} {ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ}
    (hg : HasMixedPartials g g_x g_y g_xy) (hg_supp : HasCompactSupport g)
    (hψ : HasSecondPartials ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy) :
    ∫ p : ℝ × ℝ, (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 ≤
      ∫ p : ℝ × ℝ, ‖(g_x p + Complex.I * g_y p) -
        ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2 := by
  obtain ⟨hi_Hx, hInt_Hx⟩ := carlemanHx_props hg hg_supp hψ
  obtain ⟨hi_Ky, hInt_Ky⟩ := carlemanKy_props hg hg_supp hψ
  have hcs_rhs : HasCompactSupport (fun p => ‖(g_x p + Complex.I * g_y p) -
      ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hg0 : g p = 0 := image_eq_zero_of_nmem_tsupport hnot
      have hgx0 : g_x p = 0 :=
        (hg.deriv_x p.1 p.2).unique ((hasDerivAt_const p.1 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem
            ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
            fun s hs => image_eq_zero_of_nmem_tsupport hs))
      have hgy0 : g_y p = 0 :=
        (hg.deriv_y p.1 p.2).unique ((hasDerivAt_const p.2 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem
            ((continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
            fun t ht => image_eq_zero_of_nmem_tsupport ht))
      exact hp (by simp [hg0, hgx0, hgy0])
  have hcs_lhs : HasCompactSupport (fun p => (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun p hp => by
      by_contra hnot; exact hp (by simp [image_eq_zero_of_nmem_tsupport hnot])
  have hi_lhs : Integrable (fun p => (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2) volume :=
    ((hψ.cont_xx.add hψ.cont_yy).mul (hg.cont_f.norm.pow 2)).integrable_of_hasCompactSupport hcs_lhs
  have hcont_rhs : Continuous (fun p => ‖(g_x p + Complex.I * g_y p) -
      ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2) :=
    (((hg.cont_x.add (continuous_const.mul hg.cont_y)).sub
      (((Complex.continuous_ofReal.comp hψ.cont_x).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hψ.cont_y))).mul hg.cont_f)).norm).pow 2
  have hi_rhs : Integrable _ volume := hcont_rhs.integrable_of_hasCompactSupport hcs_rhs
  have hi_12 : Integrable (fun p => (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 + carlemanHx g g_x g_y g_xy ψ_x ψ_xx p) volume :=
    hi_lhs.add hi_Hx
  have hi_sum : Integrable (fun p => (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 +
      carlemanHx g g_x g_y g_xy ψ_x ψ_xx p + carlemanKy g g_x g_y g_xy ψ_y ψ_yy p) volume :=
    hi_12.add hi_Ky
  have hle := MeasureTheory.integral_mono hi_sum hi_rhs (carleman_pointwise_le g g_x g_y g_xy ψ_x ψ_y ψ_xx ψ_yy)
  calc ∫ p, (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2
      = (∫ p, (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2) + (∫ p, carlemanHx g g_x g_y g_xy ψ_x ψ_xx p) +
          (∫ p, carlemanKy g g_x g_y g_xy ψ_y ψ_yy p) := by rw [hInt_Hx, hInt_Ky, add_zero, add_zero]
    _ = (∫ p, ((ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 + carlemanHx g g_x g_y g_xy ψ_x ψ_xx p)) +
          (∫ p, carlemanKy g g_x g_y g_xy ψ_y ψ_yy p) := by rw [← MeasureTheory.integral_add hi_lhs hi_Hx]
    _ = ∫ p, (((ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 + carlemanHx g g_x g_y g_xy ψ_x ψ_xx p) +
          carlemanKy g g_x g_y g_xy ψ_y ψ_yy p) := by rw [← MeasureTheory.integral_add hi_12 hi_Ky]
    _ ≤ ∫ p, ‖(g_x p + Complex.I * g_y p) - ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2 := hle

/-- Smooth 2D Carleman inequality for `f` with mixed partials and compact support. -/
theorem carleman_smooth {f f_x f_y f_xy : ℝ × ℝ → ℂ} {ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ}
    (hf : HasMixedPartials f f_x f_y f_xy) (hf_supp : HasCompactSupport f)
    (hψ : HasSecondPartials ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy) :
    ∫ p : ℝ × ℝ, (ψ_xx p + ψ_yy p) * ‖f p‖ ^ 2 * Real.exp (2 * ψ p) ≤
      ∫ p : ℝ × ℝ, ‖f_x p + Complex.I * f_y p‖ ^ 2 * Real.exp (2 * ψ p) := by
  let e (p : ℝ × ℝ) : ℂ := ((Real.exp (ψ p) : ℝ) : ℂ)
  let g (p : ℝ × ℝ) : ℂ := e p * f p
  let g_x (p : ℝ × ℝ) : ℂ := e p * (f_x p + (ψ_x p : ℂ) * f p)
  let g_y (p : ℝ × ℝ) : ℂ := e p * (f_y p + (ψ_y p : ℂ) * f p)
  let g_xy (p : ℝ × ℝ) : ℂ :=
    e p * (f_xy p + (ψ_x p : ℂ) * f_y p + (ψ_y p : ℂ) * f_x p +
      ((ψ_xy p + ψ_x p * ψ_y p : ℝ) : ℂ) * f p)
  have he_c : Continuous e := Complex.continuous_ofReal.comp (Real.continuous_exp.comp hψ.cont_ψ)
  have he_x : ∀ x y, HasDerivAt (fun s => e (s, y)) (e (x, y) * (ψ_x (x, y) : ℂ)) x := fun x y => by
    convert ((hψ.deriv_x x y).exp).ofReal_comp using 1; dsimp only [e]; push_cast; ring
  have he_y : ∀ x y, HasDerivAt (fun t => e (x, t)) (e (x, y) * (ψ_y (x, y) : ℂ)) y := fun x y => by
    convert ((hψ.deriv_y x y).exp).ofReal_comp using 1; dsimp only [e]; push_cast; ring
  have hg : HasMixedPartials g g_x g_y g_xy :=
    { cont_f := he_c.mul hf.cont_f
      cont_x := he_c.mul (hf.cont_x.add ((Complex.continuous_ofReal.comp hψ.cont_x).mul hf.cont_f))
      cont_y := he_c.mul (hf.cont_y.add ((Complex.continuous_ofReal.comp hψ.cont_y).mul hf.cont_f))
      cont_xy := he_c.mul ((((hf.cont_xy.add
        ((Complex.continuous_ofReal.comp hψ.cont_x).mul hf.cont_y)).add
        ((Complex.continuous_ofReal.comp hψ.cont_y).mul hf.cont_x)).add
        ((Complex.continuous_ofReal.comp (hψ.cont_xy.add (hψ.cont_x.mul hψ.cont_y))).mul hf.cont_f)))
      deriv_x := fun x y => by
        convert (he_x x y).mul (hf.deriv_x x y) using 1; dsimp only [g_x]; ring
      deriv_y := fun x y => by
        convert (he_y x y).mul (hf.deriv_y x y) using 1; dsimp only [g_y]; ring
      deriv_xy := fun x y => by
        have hinner := (hf.deriv_xy x y).add (((hψ.deriv_xy x y).ofReal_comp).mul (hf.deriv_x x y))
        convert (he_x x y).mul hinner using 1; dsimp only [g_xy]; push_cast; ring
      deriv_yx := fun x y => by
        have hinner := (hf.deriv_yx x y).add (((hψ.deriv_yx x y).ofReal_comp).mul (hf.deriv_y x y))
        convert (he_y x y).mul hinner using 1; dsimp only [g_xy]; push_cast; ring }
  have hexp_sq : ∀ p, ‖e p‖ ^ 2 = Real.exp (2 * ψ p) := fun p => by
    dsimp only [e]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; norm_num
  have hcar := carleman_conjugated hg hf_supp.mul_left hψ
  have hlhs_eq : ∀ p, (ψ_xx p + ψ_yy p) * ‖g p‖ ^ 2 =
      (ψ_xx p + ψ_yy p) * ‖f p‖ ^ 2 * Real.exp (2 * ψ p) := fun p => by
    dsimp only [g]; rw [norm_mul, mul_pow, hexp_sq]; ring
  have hrhs_eq : ∀ p, ‖(g_x p + Complex.I * g_y p) -
        ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p‖ ^ 2 =
      ‖f_x p + Complex.I * f_y p‖ ^ 2 * Real.exp (2 * ψ p) := fun p => by
    have hsimp : (g_x p + Complex.I * g_y p) -
        ((ψ_x p : ℂ) + Complex.I * (ψ_y p : ℂ)) * g p = e p * (f_x p + Complex.I * f_y p) := by
      dsimp only [g, g_x, g_y]; ring
    rw [hsimp, norm_mul, mul_pow, hexp_sq]; ring
  simpa only [hlhs_eq, hrhs_eq] using hcar

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
