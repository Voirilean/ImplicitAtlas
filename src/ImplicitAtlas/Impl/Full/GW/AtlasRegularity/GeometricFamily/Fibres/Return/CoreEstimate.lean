import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeightedBounds
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.Pointwise

/-!
# Core-Patch `W^{k-1,2}` Estimate for `returnForm`

On each core chart `disk 2`, `g.coreForm 0 (returnForm g hg p h) i` is a smooth matrix multiple
of `g.coreForm p h i` whose coefficient matrix depends only on `g.c.patch 0 i` and `g.c.patch p i`
(independent of `g.frame`, `I.J`, `g.u`, and `h`). Using holomorphic chart transitions on the
`NormalizingSurface`, the complex scaling factors cancel identically in the `(0,1)`-projection,
yielding `ContDiffOn ℝ ∞` on `disk 2` and a uniform `CompactSq (g.D.k - 1)` bound on `disk 1`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open MeasureTheory Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

section CoreEstimate

variable {I : Context} (g : G I)

/-! ### Explicit `2 × 2` real inverse for `PlaneCoord ≃ₗ[ℝ] ℂ` -/

private def det2 (w₀ w₁ : ℂ) : ℝ :=
  w₀.re * w₁.im - w₁.re * w₀.im

private def solve2 (w₀ w₁ w : ℂ) : PlaneCoord :=
  !₂[(w.re * w₁.im - w₁.re * w.im) / det2 w₀ w₁,
     (w₀.re * w.im - w.re * w₀.im) / det2 w₀ w₁]

private lemma det2_ne_zero (e : PlaneCoord ≃ₗ[ℝ] ℂ) :
    det2 (e (planeDir 0)) (e (planeDir 1)) ≠ 0 := by
  set w₀ := e (planeDir 0)
  set w₁ := e (planeDir 1)
  have hev : ∀ v : PlaneCoord, e v = v 0 • w₀ + v 1 • w₁ := fun v => by
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
    conv_lhs => rw [hv]
    rw [map_add, _root_.map_smul, _root_.map_smul]
  set v₀ := e.symm 1
  set v₁ := e.symm Complex.I
  have h0 : v₀ 0 • w₀ + v₀ 1 • w₁ = 1 := by rw [← hev, e.apply_symm_apply]
  have h1 : v₁ 0 • w₀ + v₁ 1 • w₁ = Complex.I := by rw [← hev, e.apply_symm_apply]
  have h0r := congrArg Complex.re h0
  have h0i := congrArg Complex.im h0
  have h1r := congrArg Complex.re h1
  have h1i := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at h0r h0i h1r h1i
  intro hdet
  unfold det2 at hdet
  have hprod : (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) * (w₀.re * w₁.im - w₁.re * w₀.im) = 1 := by
    calc (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) * (w₀.re * w₁.im - w₁.re * w₀.im)
        = (v₀ 0 * w₀.re + v₀ 1 * w₁.re) * (v₁ 0 * w₀.im + v₁ 1 * w₁.im) -
          (v₀ 0 * w₀.im + v₀ 1 * w₁.im) * (v₁ 0 * w₀.re + v₁ 1 * w₁.re) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [h0r, h1i, h0i, h1r]
      _ = 1 := by ring
  rw [hdet, mul_zero] at hprod
  norm_num at hprod

private lemma symm_eq_solve2 (e : PlaneCoord ≃ₗ[ℝ] ℂ) (w : ℂ) :
    e.symm w = solve2 (e (planeDir 0)) (e (planeDir 1)) w := by
  set w₀ := e (planeDir 0)
  set w₁ := e (planeDir 1)
  have hdet : det2 w₀ w₁ ≠ 0 := det2_ne_zero e
  apply e.injective
  rw [e.apply_symm_apply]
  have hv : solve2 w₀ w₁ w =
      (solve2 w₀ w₁ w 0) • planeDir 0 + (solve2 w₀ w₁ w 1) • planeDir 1 := by
    ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
  conv_rhs => rw [hv, map_add, _root_.map_smul, _root_.map_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, solve2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    unfold det2 at hdet ⊢
    field_simp [hdet]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, solve2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    unfold det2 at hdet ⊢
    field_simp [hdet]; ring

/-! ### Derivative equivalences on core patches and coefficient matrix -/

/-- The derivative `g.deriv p (g.c.patch p i) z` as an `ℝ`-linear equivalence `PlaneCoord ≃ₗ[ℝ] ℂ`. -/
def patchDerivEquivAt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    (z : PlaneCoord) (hz : z ∈ disk 2) : PlaneCoord ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z).toLinearMap
    (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).2

-- The `2 × 2` core coefficient matrix relating `g.coreForm 0 (returnForm p h) i` to
-- `g.coreForm p h i`.
open Classical in
def coreCoeff (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    (z : PlaneCoord) (a b : Fin 2) : ℝ :=
  if hz : z ∈ disk 2 then
    let e₀ := patchDerivEquiv g hg i z hz
    let ep := patchDerivEquivAt g hg hp i z hz
    let u := e₀.symm (Complex.I * e₀ (planeDir a))
    ep.symm ((ep (planeDir a) - Complex.I * ep u) / 2) b
  else 0

/-- Block-diagonal lift of `coreCoeff` to `Fin 2 × G.UnitFrame`. -/
def coreMat (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    (z : PlaneCoord) (l₁ l₂ : Fin 2 × G.UnitFrame (I := I)) : ℝ :=
  if l₁.2 = l₂.2 then coreCoeff g hg hp i z l₁.1 l₂.1 else 0

lemma coreForm_return_eq_matMul (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : g.Form p} (hh : IsZeroOneForm g p h) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (l : Fin 2 × G.UnitFrame (I := I)) :
    g.coreForm 0 (returnForm g hg p h) i z l =
      ∑ l' : Fin 2 × G.UnitFrame (I := I), coreMat g hg hp i z l l' * g.coreForm p h i z l' := by
  set e₀ := patchDerivEquiv g hg i z hz
  set ep := patchDerivEquivAt g hg hp i z hz
  set u := e₀.symm (Complex.I * e₀ (planeDir l.1))
  set v := ep.symm ((ep (planeDir l.1) - Complex.I * ep u) / 2)
  have hv_eq : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
  have harg : (ep (planeDir l.1) - Complex.I * ep u) / 2 =
      v 0 • ep (planeDir 0) + v 1 • ep (planeDir 1) := by
    calc (ep (planeDir l.1) - Complex.I * ep u) / 2 = ep v := (ep.apply_symm_apply _).symm
      _ = v 0 • ep (planeDir 0) + v 1 • ep (planeDir 1) := by
          conv_lhs => rw [hv_eq]
          rw [map_add, _root_.map_smul, _root_.map_smul]
  have hce : coreEval g hg p h i z hz (e₀ (planeDir l.1)) =
      h (g.c.patch p i z) ((ep (planeDir l.1) - Complex.I * ep u) / 2) := by
    simp only [coreEval]
    change h (g.c.patch p i z)
      ((ep (e₀.symm (e₀ (planeDir l.1))) -
        Complex.I * ep (e₀.symm (Complex.I * e₀ (planeDir l.1)))) / 2) = _
    rw [e₀.symm_apply_apply]
  have hlhs : g.coreForm 0 (returnForm g hg p h) i z l =
      v 0 * g.coreForm p h i z (0, l.2) + v 1 * g.coreForm p h i z (1, l.2) := by
    simp only [G.coreForm]
    rw [returnForm_core g hg hp h i z hz]
    have hd0 : g.deriv 0 (g.c.patch 0 i) z (planeDir l.1) = e₀ (planeDir l.1) := rfl
    rw [hd0, hce, harg, hh.map_add, hh.map_smul, hh.map_smul, map_add, _root_.map_smul,
      _root_.map_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
  rw [hlhs, Fintype.sum_prod_type]
  have hsum_inner : ∀ a' : Fin 2,
      (∑ μ : G.UnitFrame (I := I), coreMat g hg hp i z l (a', μ) * g.coreForm p h i z (a', μ)) =
        coreCoeff g hg hp i z l.1 a' * g.coreForm p h i z (a', l.2) := fun a' => by
    simp only [coreMat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hsum_inner]
  rw [Fin.sum_univ_two]
  have hc : ∀ b : Fin 2, coreCoeff g hg hp i z l.1 b = v b := fun b => by
    simp only [coreCoeff, dif_pos hz]; rfl
  rw [hc 0, hc 1]

/-! ### Smoothness of `coreCoeff` via holomorphic chart transitions -/

/-- Near `z₀ ∈ disk 2`, `mfderiv (patch q i) z` is a nonzero complex scalar multiple of
`fderiv (chartAt ℂ (patch q i z₀) ∘ patch q i) z`. -/
private lemma patch_deriv_eq_smul_chart_fderiv (hg : g.Good) {q : g.D.P} (hq : q ∈ g.D.Ω)
    (i : Fin g.c.m) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ disk 2) :
    let F : PlaneCoord → ℂ := fun z => chartAt ℂ (g.c.patch q i z₀) (g.c.patch q i z)
    ContDiffAt ℝ ∞ F z₀ ∧
    ∀ᶠ z in 𝓝 z₀, ∃ lam : ℂ, lam ≠ 0 ∧ ∀ v : PlaneCoord,
      g.deriv q (g.c.patch q i) z v = lam * fderiv ℝ F z v := by
  letI := (g.D.norm q).surface.charts
  letI := (g.D.norm q).surface.analytic
  letI := (g.D.norm q).surface.smooth
  set f := g.c.patch q i
  set e₀ := chartAt ℂ (f z₀)
  set F : PlaneCoord → ℂ := fun z => e₀ (f z)
  have hf_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f (disk 2) :=
    ((hg.2.1.2 q hq).2.2.2.1 i).1
  have hf_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f z₀ :=
    hf_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := by
    have h1 := (contMDiffAt_iff.mp hf_at).2
    simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ, F, e₀, Function.comp_def] using h1
  refine ⟨hF_cd, ?_⟩
  have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ disk 2 ∧ f z ∈ e₀.source :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz₀)
      (hf_at.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (mem_chart_source ℂ (f z₀))))
  filter_upwards [hnhds] with z ⟨hz, hfz⟩
  set ez := chartAt ℂ (f z)
  set ψ : ℂ → ℂ := fun w => ez (e₀.symm w)
  have hψ_mem : e₀.symm.trans ez ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
    StructureGroupoid.compatible (contDiffGroupoid ω 𝓘(ℂ, ℂ))
      (chart_mem_atlas ℂ (f z₀)) (chart_mem_atlas ℂ (f z))
  have hFz_src : F z ∈ (e₀.symm.trans ez).source := by
    refine ⟨e₀.map_source hfz, ?_⟩
    show e₀.symm (F z) ∈ ez.source
    rw [show e₀.symm (F z) = f z from e₀.left_inv hfz]
    exact mem_chart_source ℂ (f z)
  have hψ_diffC : DifferentiableAt ℂ ψ (F z) := by
    have hcd_on : ContDiffOn ℂ ω ψ (e₀.symm.trans ez).source := by
      simpa [ψ, contDiffPregroupoid, PartialHomeomorph.trans_source,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
        Function.comp_def] using hψ_mem.1
    exact (hcd_on.contDiffAt ((e₀.symm.trans ez).open_source.mem_nhds hFz_src)).differentiableAt
      (by simp)
  have hψ_fderiv : fderiv ℝ ψ (F z) = (fderiv ℂ ψ (F z)).restrictScalars ℝ :=
    (hψ_diffC.hasFDerivAt.restrictScalars ℝ).fderiv
  have hF_at_z : DifferentiableAt ℝ F z := by
    have hf_z := hf_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have he₀_z : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e₀ (f z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z₀)) hfz
    have hcomp := (he₀_z.comp z hf_z).contDiffAt
    exact hcomp.differentiableAt (by simp)
  have hcomp_ev : (fun x => ez (f x)) =ᶠ[𝓝 z] (fun x => ψ (F x)) := by
    have hf_cont_z : ContinuousAt f z :=
      (hf_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt
    filter_upwards [hf_cont_z.preimage_mem_nhds (e₀.open_source.mem_nhds hfz)] with x hfx
    simp only [ψ, F, e₀.left_inv hfx]
  have hmd_eq : g.deriv q f z = fun v => fderiv ℝ (fun x => ez (f x)) z v := by
    ext v
    have hmd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z :=
      (hf_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    simp only [G.deriv, mfderiv, hmd, ite_true, writtenInExtChartAt, extChartAt,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, PartialEquiv.trans_refl, PartialEquiv.refl_trans,
      PartialHomeomorph.coe_coe, Function.comp_id, id_eq, range_id, fderivWithin_univ, ez]
    rfl
  have hchain : fderiv ℝ (fun x => ez (f x)) z =
      ((fderiv ℂ ψ (F z)).restrictScalars ℝ).comp (fderiv ℝ F z) := by
    rw [hcomp_ev.fderiv_eq]
    change fderiv ℝ (ψ ∘ F) z = _
    rw [fderiv_comp z (hψ_diffC.restrictScalars ℝ) hF_at_z, hψ_fderiv]
  set lam : ℂ := fderiv ℂ ψ (F z) 1
  have hlam_eq : ∀ v : PlaneCoord, g.deriv q f z v = lam * fderiv ℝ F z v := fun v => by
    rw [hmd_eq, hchain]
    change (fderiv ℂ ψ (F z)) ((fderiv ℝ F z) v) = lam * (fderiv ℝ F z) v
    have h1 := (fderiv ℂ ψ (F z)).map_smul (fderiv ℝ F z v) (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1, mul_comm]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hbij := (((hg.2.1.2 q hq).2.2.2.1 i).2 z hz).2
    have h1 := hbij.2 (1 : ℂ)
    obtain ⟨v, hv⟩ := h1
    have hv' : g.deriv q f z v = 1 := hv
    rw [hlam_eq v, h0, zero_mul] at hv'
    exact zero_ne_one hv'
  exact ⟨lam, hlam_ne, hlam_eq⟩

private lemma coreCoeff_contDiffOn (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => coreCoeff g hg hp i z a b) (disk 2) := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hF0_cd, hF0_ev⟩ := patch_deriv_eq_smul_chart_fderiv g hg h0_mem i hz₀
  obtain ⟨hFp_cd, hFp_ev⟩ := patch_deriv_eq_smul_chart_fderiv g hg hp i hz₀
  set F₀ : PlaneCoord → ℂ := fun z => chartAt ℂ (g.c.patch 0 i z₀) (g.c.patch 0 i z)
  set Fp : PlaneCoord → ℂ := fun z => chartAt ℂ (g.c.patch p i z₀) (g.c.patch p i z)
  set w00 : PlaneCoord → ℂ := fun z => fderiv ℝ F₀ z (planeDir 0)
  set w01 : PlaneCoord → ℂ := fun z => fderiv ℝ F₀ z (planeDir 1)
  set wp0 : PlaneCoord → ℂ := fun z => fderiv ℝ Fp z (planeDir 0)
  set wp1 : PlaneCoord → ℂ := fun z => fderiv ℝ Fp z (planeDir 1)
  set u_loc : PlaneCoord → PlaneCoord := fun z =>
    solve2 (w00 z) (w01 z) (Complex.I * fderiv ℝ F₀ z (planeDir a))
  set rhs_loc : PlaneCoord → ℂ := fun z =>
    (fderiv ℝ Fp z (planeDir a) -
      Complex.I * (u_loc z 0 • wp0 z + u_loc z 1 • wp1 z)) / 2
  set val_loc : PlaneCoord → ℝ := fun z =>
    solve2 (wp0 z) (wp1 z) (rhs_loc z) b
  -- Show `coreCoeff ... a b` agrees with `val_loc` on a neighborhood of `z₀`
  have hagree : (fun z => coreCoeff g hg hp i z a b) =ᶠ[𝓝 z₀] val_loc := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀, hF0_ev, hFp_ev] with z hz
      ⟨lam0, hlam0, h0eq⟩ ⟨lamp, hlamp, hpeq⟩
    simp only [coreCoeff, dif_pos hz]
    set e₀ := patchDerivEquiv g hg i z hz
    set ep := patchDerivEquivAt g hg hp i z hz
    -- Build the scaled-down linear equivalences `A₀ := lam0⁻¹ • e₀` and `Ap := lamp⁻¹ • ep`
    have hA0_bij : Function.Bijective (fderiv ℝ F₀ z).toLinearMap := by
      constructor
      · intro v₁ v₂ h
        dsimp only [ContinuousLinearMap.coe_coe] at h
        apply e₀.injective
        change g.deriv 0 (g.c.patch 0 i) z v₁ = g.deriv 0 (g.c.patch 0 i) z v₂
        rw [h0eq v₁, h0eq v₂, h]
      · intro w
        obtain ⟨v, hv⟩ := e₀.surjective (lam0 * w)
        refine ⟨v, ?_⟩
        have hv' : lam0 * fderiv ℝ F₀ z v = lam0 * w := by
          rw [← h0eq v]; exact hv
        exact mul_left_cancel₀ hlam0 hv'
    have hAp_bij : Function.Bijective (fderiv ℝ Fp z).toLinearMap := by
      constructor
      · intro v₁ v₂ h
        dsimp only [ContinuousLinearMap.coe_coe] at h
        apply ep.injective
        change g.deriv p (g.c.patch p i) z v₁ = g.deriv p (g.c.patch p i) z v₂
        rw [hpeq v₁, hpeq v₂, h]
      · intro w
        obtain ⟨v, hv⟩ := ep.surjective (lamp * w)
        refine ⟨v, ?_⟩
        have hv' : lamp * fderiv ℝ Fp z v = lamp * w := by
          rw [← hpeq v]; exact hv
        exact mul_left_cancel₀ hlamp hv'
    set A₀ : PlaneCoord ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (fderiv ℝ F₀ z).toLinearMap hA0_bij
    set Ap : PlaneCoord ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (fderiv ℝ Fp z).toLinearMap hAp_bij
    have hu_eq : e₀.symm (Complex.I * e₀ (planeDir a)) = u_loc z := by
      have h1 : e₀.symm (Complex.I * e₀ (planeDir a)) =
          A₀.symm (Complex.I * A₀ (planeDir a)) := by
        apply e₀.injective
        rw [e₀.apply_symm_apply]
        change Complex.I * g.deriv 0 (g.c.patch 0 i) z (planeDir a) =
          g.deriv 0 (g.c.patch 0 i) z (A₀.symm (Complex.I * A₀ (planeDir a)))
        rw [h0eq, h0eq]
        have h2 : fderiv ℝ F₀ z (A₀.symm (Complex.I * A₀ (planeDir a))) =
            Complex.I * fderiv ℝ F₀ z (planeDir a) := A₀.apply_symm_apply _
        rw [h2]; ring
      rw [h1, symm_eq_solve2 A₀]
      rfl
    have hv_eq : ep.symm ((ep (planeDir a) - Complex.I * ep (u_loc z)) / 2) =
        solve2 (wp0 z) (wp1 z) (rhs_loc z) := by
      have hu_decomp : u_loc z = u_loc z 0 • planeDir 0 + u_loc z 1 • planeDir 1 := by
        ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
      have hAp_u : fderiv ℝ Fp z (u_loc z) = u_loc z 0 • wp0 z + u_loc z 1 • wp1 z := by
        conv_lhs => rw [hu_decomp]
        rw [map_add, _root_.map_smul, _root_.map_smul]
      have h1 : ep.symm ((ep (planeDir a) - Complex.I * ep (u_loc z)) / 2) =
          Ap.symm (rhs_loc z) := by
        apply ep.injective
        rw [ep.apply_symm_apply]
        change (g.deriv p (g.c.patch p i) z (planeDir a) -
            Complex.I * g.deriv p (g.c.patch p i) z (u_loc z)) / 2 =
          g.deriv p (g.c.patch p i) z (Ap.symm (rhs_loc z))
        rw [hpeq, hpeq, hpeq]
        have h2 : fderiv ℝ Fp z (Ap.symm (rhs_loc z)) = rhs_loc z := Ap.apply_symm_apply _
        rw [h2, hAp_u]
        simp only [rhs_loc]; ring
      rw [h1, symm_eq_solve2 Ap]
      rfl
    rw [dif_pos (show z ∈ disk 2 from hz)]
    change ep.symm ((ep (planeDir a) - Complex.I * ep (e₀.symm (Complex.I * e₀ (planeDir a)))) / 2) b =
      val_loc z
    rw [hu_eq, hv_eq]
  -- Smoothness of `val_loc` at `z₀`
  have hdet0_ne : det2 (w00 z₀) (w01 z₀) ≠ 0 := by
    obtain ⟨lam0, hlam0, h0eq⟩ := hF0_ev.self_of_nhds
    set e₀ := patchDerivEquiv g hg i z₀ hz₀
    have hA0_bij : Function.Bijective (fderiv ℝ F₀ z₀).toLinearMap := by
      constructor
      · intro v₁ v₂ h
        dsimp only [ContinuousLinearMap.coe_coe] at h
        apply e₀.injective
        change g.deriv 0 (g.c.patch 0 i) z₀ v₁ = g.deriv 0 (g.c.patch 0 i) z₀ v₂
        rw [h0eq v₁, h0eq v₂, h]
      · intro w; obtain ⟨v, hv⟩ := e₀.surjective (lam0 * w)
        exact ⟨v, mul_left_cancel₀ hlam0 (by dsimp only [ContinuousLinearMap.coe_coe]; rw [← h0eq v]; exact hv)⟩
    exact det2_ne_zero (LinearEquiv.ofBijective (fderiv ℝ F₀ z₀).toLinearMap hA0_bij)
  have hdetp_ne : det2 (wp0 z₀) (wp1 z₀) ≠ 0 := by
    obtain ⟨lamp, hlamp, hpeq⟩ := hFp_ev.self_of_nhds
    set ep := patchDerivEquivAt g hg hp i z₀ hz₀
    have hAp_bij : Function.Bijective (fderiv ℝ Fp z₀).toLinearMap := by
      constructor
      · intro v₁ v₂ h
        dsimp only [ContinuousLinearMap.coe_coe] at h
        apply ep.injective
        change g.deriv p (g.c.patch p i) z₀ v₁ = g.deriv p (g.c.patch p i) z₀ v₂
        rw [hpeq v₁, hpeq v₂, h]
      · intro w; obtain ⟨v, hv⟩ := ep.surjective (lamp * w)
        exact ⟨v, mul_left_cancel₀ hlamp (by dsimp only [ContinuousLinearMap.coe_coe]; rw [← hpeq v]; exact hv)⟩
    exact det2_ne_zero (LinearEquiv.ofBijective (fderiv ℝ Fp z₀).toLinearMap hAp_bij)
  have hw0_cd : ∀ d : Fin 2, ContDiffAt ℝ ∞ (fun z => fderiv ℝ F₀ z (planeDir d)) z₀ := fun d =>
    (hF0_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hwp_cd : ∀ d : Fin 2, ContDiffAt ℝ ∞ (fun z => fderiv ℝ Fp z (planeDir d)) z₀ := fun d =>
    (hFp_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hsolve_cd : ∀ {f₀ f₁ g₁ : PlaneCoord → ℂ},
      ContDiffAt ℝ ∞ f₀ z₀ → ContDiffAt ℝ ∞ f₁ z₀ → ContDiffAt ℝ ∞ g₁ z₀ →
      det2 (f₀ z₀) (f₁ z₀) ≠ 0 →
      ∀ c : Fin 2, ContDiffAt ℝ ∞ (fun z => solve2 (f₀ z) (f₁ z) (g₁ z) c) z₀ := by
    intro f₀ f₁ g₁ hf₀ hf₁ hg₁ hdn c
    have hre0 := Complex.reCLM.contDiff.contDiffAt.comp z₀ hf₀
    have him0 := Complex.imCLM.contDiff.contDiffAt.comp z₀ hf₀
    have hre1 := Complex.reCLM.contDiff.contDiffAt.comp z₀ hf₁
    have him1 := Complex.imCLM.contDiff.contDiffAt.comp z₀ hf₁
    have hreg := Complex.reCLM.contDiff.contDiffAt.comp z₀ hg₁
    have himg := Complex.imCLM.contDiff.contDiffAt.comp z₀ hg₁
    have hdet_cd : ContDiffAt ℝ ∞ (fun z => det2 (f₀ z) (f₁ z)) z₀ :=
      (hre0.mul him1).sub (hre1.mul him0)
    fin_cases c
    · change ContDiffAt ℝ ∞ (fun z => ((g₁ z).re * (f₁ z).im - (f₁ z).re * (g₁ z).im) /
          det2 (f₀ z) (f₁ z)) z₀
      exact ((hreg.mul him1).sub (hre1.mul himg)).div hdet_cd hdn
    · change ContDiffAt ℝ ∞ (fun z => ((f₀ z).re * (g₁ z).im - (g₁ z).re * (f₀ z).im) /
          det2 (f₀ z) (f₁ z)) z₀
      exact ((hre0.mul himg).sub (hreg.mul him0)).div hdet_cd hdn
  have hu_cd : ∀ c : Fin 2, ContDiffAt ℝ ∞ (fun z => u_loc z c) z₀ := fun c =>
    hsolve_cd (hw0_cd 0) (hw0_cd 1) (contDiffAt_const.mul (hw0_cd a)) hdet0_ne c
  have hrhs_cd : ContDiffAt ℝ ∞ rhs_loc z₀ :=
    ((hwp_cd a).sub (contDiffAt_const.mul
      (((hu_cd 0).smul (hwp_cd 0)).add ((hu_cd 1).smul (hwp_cd 1))))).div_const 2
  have hval_cd : ContDiffAt ℝ ∞ val_loc z₀ :=
    hsolve_cd (hwp_cd 0) (hwp_cd 1) hrhs_cd hdetp_ne b
  exact hval_cd.congr_of_eventuallyEq hagree

/-! ### Main core-patch `CompactSq` estimate -/

/-- Uniform `CompactSq (g.D.k - 1)` bound on each core patch `i : Fin g.c.m`. -/
theorem coreForm_return_compactSq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (i : Fin g.c.m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : g.Form p} (hh : IsZeroOneForm g p h) {a : ℝ},
      CompactSq (g.D.k - 1) (g.coreForm p h i) a →
      ∃ a₀, CompactSq (g.D.k - 1) (g.coreForm 0 (returnForm g hg p h) i) a₀ ∧ a₀ ≤ C * a := by
  letI := I.J.ac.finite
  set M := coreMat g hg hp i
  set k := g.D.k - 1
  have hM_cd : ∀ l₁ l₂, ContDiffOn ℝ ∞ (fun z => M z l₁ l₂) (disk 2) := fun l₁ l₂ => by
    simp only [M, coreMat]
    by_cases heq : l₁.2 = l₂.2
    · simp only [heq, ite_true]; exact coreCoeff_contDiffOn g hg hp i l₁.1 l₂.1
    · simp only [heq, ite_false]; exact contDiffOn_const
  -- Uniform bound `B` on `closedBall 0 1 ⊆ disk 2` for all `w` of length `≤ k`
  have hsub_cb : Metric.closedBall (0 : PlaneCoord) 1 ⊆ disk 2 := fun z hz => by
    simp only [disk, Metric.mem_ball, Metric.mem_closedBall] at hz ⊢; linarith
  have hsub_1 : disk 1 ⊆ Metric.closedBall (0 : PlaneCoord) 1 := Metric.ball_subset_closedBall
  have hbound_single : ∀ l₁ l₂ (w : List (Fin 2)),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 1,
        |iterDir w (fun y => M y l₁ l₂) z| ≤ B := fun l₁ l₂ w => by
    have hcont : ContinuousOn (fun z => |iterDir w (fun y => M y l₁ l₂) z|)
        (Metric.closedBall (0 : PlaneCoord) 1) :=
      ((iterDir_contDiffOn Metric.isOpen_ball (hM_cd l₁ l₂) w).continuousOn.mono hsub_cb).abs
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : PlaneCoord) 1).exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
    have := hB z hz
    rw [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_right _ _)
  -- Collect a single uniform `B` over all `(l₁, l₂, m ≤ k, w : Fin m → Fin 2)`
  let idxType := (Fin 2 × G.UnitFrame (I := I)) × (Fin 2 × G.UnitFrame (I := I)) ×
    Σ m : Fin (k + 1), (Fin m.1 → Fin 2)
  have hB_all : ∃ B : ℝ, 0 ≤ B ∧ ∀ l₁ l₂ (w : List (Fin 2)), w.length ≤ k →
      ∀ z ∈ disk 1, |iterDir w (fun y => M y l₁ l₂) z| ≤ B := by
    choose B_fn hB_nn hB_le using fun (q : idxType) =>
      hbound_single q.1 q.2.1 (List.ofFn q.2.2.2)
    refine ⟨∑ q : idxType, B_fn q, Finset.sum_nonneg fun q _ => hB_nn q, fun l₁ l₂ w hw z hz => ?_⟩
    let q : idxType := (l₁, l₂, ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun idx => w[idx.1]⟩)
    have hofFn : List.ofFn q.2.2.2 = w := by
      apply List.ext_getElem (by simp [q])
      intro n hn1 hn2; simp [q]
    calc |iterDir w (fun y => M y l₁ l₂) z|
        = |iterDir (List.ofFn q.2.2.2) (fun y => M y l₁ l₂) z| := by rw [hofFn]
      _ ≤ B_fn q := hB_le q z (hsub_1 hz)
      _ ≤ ∑ q' : idxType, B_fn q' :=
        Finset.single_le_sum (fun q' _ => hB_nn q') (Finset.mem_univ q)
  obtain ⟨B, hB_nn, hMB⟩ := hB_all
  refine ⟨matMulConst (Fintype.card (Fin 2 × G.UnitFrame (I := I))) k B,
    matMulConst_nonneg _ _ _, fun {h} hh {a} hcomp => ?_⟩
  rcases hcomp with ⟨hf_cont, J, hJ, hwn⟩
  set f_p := g.coreForm p h i
  set f_0 := g.coreForm 0 (returnForm g hg p h) i
  set Mf : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ :=
    fun z l => ∑ l', M z l l' * f_p z l'
  have hMf_eq : ∀ z ∈ disk 2, f_0 z = Mf z := fun z hz => by
    ext l; exact coreForm_return_eq_matMul g hg hp hh i hz l
  have hMf_cont : ContinuousOn Mf (disk 2) := by
    refine continuousOn_pi.mpr fun l =>
      continuousOn_finset_sum Finset.univ fun l' _ =>
        (hM_cd l l').continuousOn.mul ((continuous_apply l').comp_continuousOn hf_cont)
  have hf0_cont : ContinuousOn f_0 (disk 2) := hMf_cont.congr hMf_eq
  have hJ' : HasCovJet (disk 2) 0 k Mf (matJet M J) :=
    hasCovJet_mat_mul Metric.isOpen_ball hM_cd hJ
  have hJ'_f0 : HasCovJet (disk 2) 0 k f_0 (matJet M J) := by
    have hcw : ∀ (w : List (Fin 2)) (g' : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ),
        chartWeakCovWord (disk 2) 0 w Mf g' → chartWeakCovWord (disk 2) 0 w f_0 g' := by
      intro w
      induction w with
      | nil =>
        intro g' h0
        filter_upwards [h0, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzd
        simpa [hMf_eq z hzd] using hz
      | cons d w' ih =>
        rintro g' ⟨h', hw', hd'⟩
        exact ⟨h', ih h' hw', hd'⟩
    exact fun w hw => hcw w _ (hJ' w hw)
  have hdisk1_sub : disk 1 ⊆ disk 2 := fun z hz => hsub_cb (hsub_1 hz)
  obtain ⟨a₀, hwn', hle⟩ := hasWeightedNormSq_mat_mul Metric.isOpen_ball hM_cd hf_cont hJ
    hdisk1_sub Metric.isOpen_ball.measurableSet hB_nn hMB continuous_const hwn
  have hwn_f0 : HasWeightedNormSq (volume.restrict (disk 1)) k 0 (fun _ => 0) 0
      (pieceJets 0 f_0 (matJet M J)) a₀ := by
    have hpj_eq : ∀ z ∈ disk 1,
        pieceJets 0 (fun x a => ∑ b, M x a b * f_p x b) (matJet M J) z =
        pieceJets 0 f_0 (matJet M J) z := fun z hz => by
      ext m; cases m with
      | zero => simp [pieceJets, hMf_eq z (hdisk1_sub hz), Mf]
      | succ m => rfl
    refine ⟨hwn'.1.congr ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      simp [weightedIntegrand, hpj_eq z hz]), ?_⟩
    rw [hwn'.2]
    congr 1
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by
      simp [weightedIntegrand, hpj_eq z hz]
  exact ⟨a₀, ⟨hf0_cont, matJet M J, hJ'_f0, hwn_f0⟩, hle⟩

end CoreEstimate

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
