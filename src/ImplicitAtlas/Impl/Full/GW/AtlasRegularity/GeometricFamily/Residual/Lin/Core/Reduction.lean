import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Analytic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Germ

/-! Differentiate a smooth representative of the full nonlinear equation on
each p-line. No uniform t-radius is needed. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I} {w : W g}

theorem line_deriv (hg : g.Good) (x : w.K) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (he : w.EquationAt p) (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2)
    (l : Fin 2 × G.UnitFrame (I := I)) :
    HasDerivAt (fun t : ℝ =>
      g.coreForm p (w.form p ((w.f p).F (t • w.pre p x))) i z l)
      (g.coreForm p (kernelDefect w p x) i z l) 0 := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let L : I.V →L[ℝ] ℝ := (ContinuousLinearMap.proj l.2).comp
    (g.frame i z).toLinearMap.toContinuousLinearMap
  have hreg := (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  have h := he.2.2.2 (w.pre p x) (g.c.patch p i z) hreg (g.deriv p (g.c.patch p i) z (planeDir l.1))
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

private theorem smooth_derivative {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {R : P × ℝ → ℝ} {D : P → ℝ} {U : Set P} (hR : ∀ a ∈ U, ContDiffAt ℝ ∞ R (a,0) ∧
      HasDerivAt (fun t : ℝ => R (a,t)) (D a) 0) :
    ContDiffOn ℝ ∞ D U := by
  let H := fun a : P => fderiv ℝ R (a,0) ((0:P), (1:ℝ))
  have hH : ContDiffOn ℝ ∞ H U := by
    intro a ha
    have h : ContDiffAt ℝ ∞ (fderiv ℝ R) (a,0) :=
      (hR a ha).1.fderiv_right (by simp)
    exact ((h.comp a (contDiffAt_id.prod contDiffAt_const)).clm_apply contDiffAt_const).contDiffWithinAt
  refine hH.congr ?_
  intro a ha
  have h : HasDerivAt (fun t : ℝ => (a,t)) ((0:P), (1:ℝ)) 0 :=
    (hasDerivAt_const (0:ℝ) a).prod (hasDerivAt_id _)
  exact (hR a ha).2.unique
    (((hR a ha).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h)

/-- Conditional assembly. Both geometric inputs precede differentiation. -/
theorem reduce (hm : MovingPoints) (hr : DiskExpression) : LinearCoreBound := by
  intro I g w σ hg hw hi x i
  obtain ⟨m,hm'⟩ := hm I g w σ hg hw hi x
  choose R hR using hr I g w σ hg hw hi x i m hm'
  have hall := (Filter.eventually_all.mpr hR).and
    (Filter.Eventually.and (show ∀ᶠ p in 𝓝 (0:g.D.P), p ∈ g.D.Ω from omega_nhds hg)
      (hw.2.2.2.2.2.and (line_domains hw)))
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp hall
  let F := fun p => g.coreForm p (kernelDefect w p x) i
  have hf : ∀ l, ContDiffOn ℝ ∞ (fun a : g.D.P × PlaneCoord => F a.1 a.2 l) (U ×ˢ disk 2) := by
    intro l
    apply smooth_derivative (R := R l)
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain ⟨ha,hp',he,hd⟩ := hU hp
    obtain ⟨hs,heq⟩ := ha l z hz
    refine ⟨hs, (line_deriv hg x hp' he.2.1 i z hz l).congr_of_eventuallyEq ?_⟩
    filter_upwards [heq, hd (w.pre p x)] with t ht ht'
    exact ht _ ht'.2
  obtain ⟨C,hC,h⟩ := compact_estimate ho h0 hf (defect_zero hg hw x i) (g.D.k - 1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,omega_nhds hg] with p hp hp'
  intro a ha
  exact (hp a ha).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_rate hg σ hp') 2) hC)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
