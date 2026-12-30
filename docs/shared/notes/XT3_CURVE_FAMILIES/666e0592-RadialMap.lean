import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Radial
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothingCost

/-! Radial restrictions are stable under the two rational unit
changes and under the equation for the smoothing parameters. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m : ℕ} {r : ℝ} {a b : V → ℕ → ℂ → ℂ}
    {x y : V → ℂ → ℂ} {z z' : ℂ}

theorem radial.disc (ha : ∀ k < m, regularField (k+1) r (fun v => a v k))
    (hx : radial x z) (hz : z ∈ ball (0 : ℂ) r) :
    radial (fun v t => displaced m (a v) (x v t) t) z := by
  simpa only [sub_zero,displaced] using hx.sub (radial.field ha hx hz)

theorem radial.axis (ha : ∀ k < m, regularField (k+1) r (fun v => dslope (a v k) 0))
    (hb : ∀ k < m, regularField (k+1) r (fun v => dslope (b v k) 0))
    (hx : radial x z) (hy : radial y z')
    (hr : 0 < r) (hz : z ∈ ball (0 : ℂ) r) (hz' : z' ∈ ball (0 : ℂ) r) :
    radial (fun v t => BranchUnit.X (fun w => slopeSum m (a v) w t)
      (fun w => slopeSum m (b v) w t) (x v t) (y v t)) z := by
  have h₁ := radial.field (a := fun v k => dslope (a v k) 0) ha hx hz
  have h₂ := radial.field (a := fun v k => dslope (b v k) 0) hb
    (radial.const (V := V) 0) (mem_ball_self hr)
  have h₃ := radial.field (a := fun v k => dslope (b v k) 0) hb hy hz'
  have hh := (hx.pair (h₁.pair (h₂.pair h₃))).comp (unitMap_an z)
  rw [show unitMap (z,0,0,0) = z by simp [unitMap]] at hh
  exact hh

theorem radial.smoothing (ha : ∀ k < m, regularField (k+1) r (fun v => dslope (a v k) 0))
    (hb : ∀ k < m, regularField (k+1) r (fun v => dslope (b v k) 0))
    (hx : radial x 0) (hr : 0 < r) :
    radial (fun v t => x v t * ((1 - slopeSum m (a v) 0 t) *
      (1 - slopeSum m (b v) 0 t))) 0 := by
  have h₁ := radial.field (a := fun v k => dslope (a v k) 0) ha
    (radial.const (V := V) 0) (mem_ball_self hr)
  have h₂ := radial.field (a := fun v k => dslope (b v k) 0) hb
    (radial.const (V := V) 0) (mem_ball_self hr)
  have hh := (hx.pair (h₁.pair h₂)).comp (f := cross) (show AnalyticAt ℂ cross (0,0,0) from cross_an)
  rw [show cross (0,0,0) = 0 by simp [cross]] at hh
  exact hh

theorem radial.negative (hx : radial x z) (d : ℕ) (c : ℂ) :
    homogeneous d (fun v => -cf d (x v) / c) := by
  obtain ⟨A,hA⟩ := hx.hol d
  refine ⟨(-c⁻¹) • A,fun v => ?_⟩
  simp only [hA,ContinuousMultilinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
