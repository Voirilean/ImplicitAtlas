import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Energy
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic

/-! The surface side: the energy density in holomorphic charts, and primitives of compactly
supported two-forms in the plane. -/

set_option maxSynthPendingDepth 3

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open Complex

/-! ### Two-forms in the plane -/

def det2L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := reCLM.smulRight imCLM - imCLM.smulRight reCLM

theorem det2L_apply (u v : ℂ) : det2L u v = det2 u v := rfl

theorem skew_det2 {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hB : ∀ u v, B u v = -B v u) (u v : ℂ) :
    B u v = det2 u v * B 1 I := by
  have h11 : B 1 1 = 0 := by have := hB 1 1; linarith
  have hII : B I I = 0 := by have := hB I I; linarith
  have hI1 : B I 1 = -B 1 I := hB I 1
  have hd : ∀ a : ℂ, a = a.re • (1 : ℂ) + a.im • I := fun a => by simp [Complex.real_smul]
  have h : B u v = B (u.re • (1 : ℂ) + u.im • I) (v.re • (1 : ℂ) + v.im • I) := by
    rw [← hd u, ← hd v]
  rw [h]
  simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, h11, hII, hI1, det2]
  ring

theorem det2_self_I (z : ℂ) : det2 z (z * I) = normSq z := by
  simp only [det2, normSq_apply, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, mul_im, add_zero]
  ring

theorem det2_mul (z u v : ℂ) : det2 (z * u) (z * v) = normSq z * det2 u v := by
  simp only [det2, normSq_apply, mul_re, mul_im]
  ring

def wg (h : ℂ → ℝ) (y : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := h y • det2L

theorem wg_closed {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) : Closed2 (wg h) univ := by
  refine ⟨fun x _ => (hh.smul contDiff_const).contDiffAt, fun x _ u v => ?_,
    fun x _ a b c => ?_⟩
  · simp only [wg, ContinuousLinearMap.smul_apply, det2L_apply, det2, smul_eq_mul]
    ring
  · have hd : ∀ r s t : ℂ, fderiv ℝ (wg h) x r s t = fderiv ℝ h x r * det2 s t := by
      intro r s t
      have h1 : HasFDerivAt (wg h) ((fderiv ℝ h x).smulRight det2L) x :=
        ((hh.differentiable le_rfl) x).hasFDerivAt.smul_const det2L
      rw [h1.fderiv]
      rfl
    have hl : ∀ r : ℂ, fderiv ℝ h x r = r.re * fderiv ℝ h x 1 + r.im * fderiv ℝ h x I := by
      intro r
      have h1 : r = r.re • (1 : ℂ) + r.im • I := by simp [Complex.real_smul]
      conv_lhs => rw [h1]
      rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    rw [hd, hd, hd, hl a, hl b, hl c]
    unfold det2
    ring

/-- A primitive of `h · dx ∧ dy`. -/
def beta (h : ℂ → ℝ) : ℂ → ℂ →L[ℝ] ℝ := prim (wg h) 0

theorem beta_smooth {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) : ContDiff ℝ 1 (beta h) :=
  contDiff_iff_contDiffAt.2 fun x =>
    prim_smooth (wg_closed hh) convex_univ isOpen_univ (mem_univ (0 : ℂ)) (mem_univ x)

theorem beta_d {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (x u v : ℂ) :
    fderiv ℝ (beta h) x u v - fderiv ℝ (beta h) x v u = h x * det2 u v :=
  prim_d (wg_closed hh) convex_univ isOpen_univ (mem_univ (0 : ℂ)) (mem_univ x) u v

/-! ### The energy density of a holomorphic map -/

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  {M : ClosedSymplectic E X} (J : TameJ M)
variable (S : AN.NormalizingSurface) (f : S.carrier → X)

/-- The coordinate representation of `f` in the surface chart at `p` and the target chart at `x`. -/
def rep (E : Type) {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (S : AN.NormalizingSurface) (f : S.carrier → X) (x : X) (p : S.carrier)
    (w : ℂ) : E := chartAt E x (f ((chartAt ℂ p).symm w))

def en (p : S.carrier) (w : ℂ) : ℝ := energyDensity J (f ∘ (chartAt ℂ p).symm) w

variable (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z)
include hf hcr

theorem chart_holo (p : S.carrier) :
    HolomorphicOn J (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p).target :=
  holomorphicOn_surface J S hf hcr (chartAt ℂ p).open_target
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := p))

theorem rep_smooth (x : X) (p : S.carrier) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target)
    (hx : f ((chartAt ℂ p).symm w) ∈ (chartAt E x).source) :
    ContDiffAt ℝ ∞ (rep E S f x p) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (f ∘ (chartAt ℂ p).symm) w :=
    (chart_holo J S f hf hcr p).1.contMDiffAt ((chartAt ℂ p).open_target.mem_nhds hw)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x)
      ((f ∘ (chartAt ℂ p).symm) w) := contMDiffAt_extChartAt' hx
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (rep E S f x p) w := h2.comp w h1
  exact h.contDiffAt

theorem near_source (x : X) (p : S.carrier) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target)
    (hx : f ((chartAt ℂ p).symm w) ∈ (chartAt E x).source) :
    ∀ᶠ y in 𝓝 w, y ∈ (chartAt ℂ p).target ∧
      f ((chartAt ℂ p).symm y) ∈ (chartAt E x).source := by
  have h : ContinuousAt (fun y => f ((chartAt ℂ p).symm y)) w :=
    hf.continuous.continuousAt.comp ((chartAt ℂ p).continuousAt_symm hw)
  exact Filter.Eventually.and ((chartAt ℂ p).open_target.mem_nhds hw)
    (h.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds hx))

theorem energy_form (x : X) (p : S.carrier) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target)
    (hx : f ((chartAt ℂ p).symm w) ∈ (chartAt E x).source) :
    en J S f p w = form M x (rep E S f x p w) (fderiv ℝ (rep E S f x p) w 1)
      (fderiv ℝ (rep E S f x p) w I) := by
  set F := f ∘ (chartAt ℂ p).symm with hF
  set U := rep E S f x p with hU
  have hUd : DifferentiableAt ℝ U w :=
    (rep_smooth J S f hf hcr x p hw hx).differentiableAt (by simp)
  have hUt : U w ∈ (chartAt E x).target := (chartAt E x).map_source hx
  have hpt : (chartAt E x).symm (U w) = F w := (chartAt E x).left_inv hx
  have hev : F =ᶠ[𝓝 w] (chartAt E x).symm ∘ U := by
    filter_upwards [near_source J S f hf hcr x p hw hx] with y hy
    exact ((chartAt E x).left_inv hy.2).symm
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E x).symm ∘ U) w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (U w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U w) :=
    mfderiv_comp w (symm_mdiff x hUt) hUd.mdifferentiableAt
  have hD : ∀ s : ℂ, (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w s) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (U w) (fderiv ℝ U w s)) := by
    intro s
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
    rw [hcomp, mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 s
  have key : ∀ (y y' : X), y = y' → ∀ s t : E, M.symp.omega y s t = M.symp.omega y' s t := by
    intro y y' h s t
    subst h
    rfl
  have hJ := (chart_holo J S f hf hcr p).2 w hw
  rw [form_apply, chart_form M x hUt]
  refine Eq.trans ?_ (key _ _ hpt.symm _ _)
  show M.symp.omega (F w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (1 : ℂ))
    (J.ac.endo (F w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w (1 : ℂ))) = _
  rw [← hJ]
  exact congrArg₂ (fun s t : E => M.symp.omega (F w) s t) (hD 1) (hD I)

theorem en_smooth (p : S.carrier) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target) :
    ContDiffAt ℝ 1 (en J S f p) w := by
  set x := f ((chartAt ℂ p).symm w) with hx
  have hxs : x ∈ (chartAt E x).source := mem_chart_source E x
  have hU : ContDiffAt ℝ 2 (rep E S f x p) w :=
    (rep_smooth J S f hf hcr x p hw hxs).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hDU : ContDiffAt ℝ 1 (fderiv ℝ (rep E S f x p)) w := hU.fderiv_right (m := 1) (by norm_num)
  have hA : ContDiffAt ℝ 1 (fun y => form M x (rep E S f x p y)) w :=
    ContDiffAt.comp w (g := form M x) ((form_contDiffAt M x ((chartAt E x).map_source hxs)).of_le
      (by exact_mod_cast le_top)) (hU.of_le (by norm_num))
  have h : ContDiffAt ℝ 1 (fun y => form M x (rep E S f x p y) (fderiv ℝ (rep E S f x p) y 1)
      (fderiv ℝ (rep E S f x p) y I)) w :=
    (hA.clm_apply (hDU.clm_apply contDiffAt_const)).clm_apply (hDU.clm_apply contDiffAt_const)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [near_source J S f hf hcr x p hw hxs] with y hy
  exact energy_form J S f hf hcr x p hy.1 hy.2

theorem en_nonneg (p : S.carrier) (w : ℂ) : 0 ≤ en J S f p w := by
  unfold en energyDensity
  by_cases h : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (chartAt ℂ p).symm) w (1 : ℂ)) = 0
  · have h' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (chartAt ℂ p).symm) w (1 : ℂ) = 0 := h
    rw [h']
    simp
  · exact (J.tame _ _ h).le

theorem en_transition (p q : S.carrier) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target)
    (hq : (chartAt ℂ p).symm w ∈ (chartAt ℂ q).source) :
    en J S f p w =
      normSq (deriv (chartAt ℂ q ∘ (chartAt ℂ p).symm) w) *
        en J S f q ((chartAt ℂ q ∘ (chartAt ℂ p).symm) w) := by
  set τ : ℂ → ℂ := chartAt ℂ q ∘ (chartAt ℂ p).symm with hτ
  have ho : IsOpen ((chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (chartAt ℂ q).source) :=
    (chartAt ℂ p).isOpen_inter_preimage_symm (chartAt ℂ q).open_source
  have hτd : DifferentiableAt ℂ τ w :=
    (ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.holo_trans S p q).differentiableAt
      (ho.mem_nhds ⟨hw, hq⟩)
  have hτw : τ w ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hq
  have hev : f ∘ (chartAt ℂ p).symm =ᶠ[𝓝 w] (f ∘ (chartAt ℂ q).symm) ∘ τ := by
    filter_upwards [ho.mem_nhds ⟨hw, hq⟩] with y hy
    show f ((chartAt ℂ p).symm y) = f ((chartAt ℂ q).symm (τ y))
    rw [hτ, Function.comp_apply, (chartAt ℂ q).left_inv hy.2]
  have h1 : en J S f p w = energyDensity J ((f ∘ (chartAt ℂ q).symm) ∘ τ) w := by
    unfold en energyDensity
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (chartAt ℂ q).symm) (τ w) :=
    ((chart_holo J S f hf hcr q).1.contMDiffAt
      ((chartAt ℂ q).open_target.mem_nhds hτw)).mdifferentiableAt (by simp)
  have hc : CR J (f ∘ (chartAt ℂ q).symm) (τ w) :=
    cr_of_one J ((chart_holo J S f hf hcr q).2 _ hτw)
  rw [h1, energyDensity_comp J hτd.hasDerivAt hg hc, normSq_eq_abs, ← norm_eq_abs]
  rfl

theorem pull_rep_d (x : X) (p : S.carrier) (a : E → E →L[ℝ] ℝ) {w : ℂ}
    (hw : w ∈ (chartAt ℂ p).target) (hx : f ((chartAt ℂ p).symm w) ∈ (chartAt E x).source)
    (ha : ContDiffAt ℝ 1 a (rep E S f x p w))
    (had : ∀ s t, fderiv ℝ a (rep E S f x p w) s t - fderiv ℝ a (rep E S f x p w) t s =
      form M x (rep E S f x p w) s t) (u v : ℂ) :
    fderiv ℝ (pull (rep E S f x p) a) w u v - fderiv ℝ (pull (rep E S f x p) a) w v u =
      det2 u v * en J S f p w := by
  set U := rep E S f x p with hU
  have hUs : ContDiffAt ℝ 2 U w :=
    (rep_smooth J S f hf hcr x p hw hx).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [pull_d hUs ha, had]
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    ((form M x (U w)).bilinearComp (fderiv ℝ U w) (fderiv ℝ U w)) with hB
  have hBa : ∀ s t, B s t = form M x (U w) (fderiv ℝ U w s) (fderiv ℝ U w t) := fun _ _ => rfl
  have hskew : ∀ s t, B s t = -B t s := fun s t =>
    form_skew M x ((chartAt E x).map_source hx) _ _
  rw [← hBa, skew_det2 hskew, hBa, energy_form J S f hf hcr x p hw hx]

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
