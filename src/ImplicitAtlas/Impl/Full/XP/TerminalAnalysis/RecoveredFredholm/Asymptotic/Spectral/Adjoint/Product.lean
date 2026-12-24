import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Graph.Basic

/-!
# The weak product rule for periodic skew coefficients (Pardon, (C.11.1))

For a smooth one-periodic field `C` of skew endomorphisms and a weakly differentiable
`u` on the period orbit, `C u` is weakly differentiable with derivative `C u' + C' u`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A pointwise skew coefficient is skew adjoint against continuous functions. -/
theorem inner_mulLp_toL_of_skew {K : ℝ → V →L[ℝ] V} (hK : Continuous K)
    (hsk : ∀ t x y, ⟪K t x, y⟫ = -⟪x, K t y⟫) (z : OrbitL2 V) {g : ℝ → V} (hg : Continuous g)
    (hKg : Continuous fun t => K t (g t)) :
    ⟪mulLp K hK z, Angular.toL hg⟫ = -⟪z, Angular.toL hKg⟫ := by
  rw [Angular.inner_toL, Angular.inner_toL, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coe_mulLp K hK z] with t ht
  rw [ht, hsk]

omit [FiniteDimensional ℝ V] in
/-- The derivative of a smooth skew coefficient is again skew. -/
theorem skew_deriv {C : ℝ → V →L[ℝ] V} (hC : ContDiff ℝ ∞ C)
    (hsk : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫) (t : ℝ) (x y : V) :
    ⟪deriv C t x, y⟫ = -⟪x, deriv C t y⟫ := by
  have hd := (hC.differentiable Angular.one_le_smooth t).hasDerivAt
  have h1 : HasDerivAt (fun s => ⟪C s x, y⟫) ⟪deriv C t x, y⟫ t := by
    have h := (hd.clm_apply (hasDerivAt_const t x)).inner ℝ (hasDerivAt_const t y)
    simpa using h
  have h2 : HasDerivAt (fun s => -⟪x, C s y⟫) (-⟪x, deriv C t y⟫) t := by
    have h := (hasDerivAt_const t x).inner ℝ (hd.clm_apply (hasDerivAt_const t y))
    simpa using h.neg
  have he : (fun s => ⟪C s x, y⟫) = fun s => -⟪x, C s y⟫ := funext fun s => hsk s x y
  rw [he] at h1
  exact h1.unique h2

/-- The weak product rule for a smooth one-periodic skew coefficient. -/
theorem weakSkewProduct (C : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C 1) (hsk : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫) :
    ∀ (u w : OrbitL2 V), IsOrbitDerivative u w →
      IsOrbitDerivative (mulLp C hC.continuous u)
        (mulLp C hC.continuous w +
          mulLp (deriv C) (hC.continuous_deriv Angular.one_le_smooth) u) := by
  intro u w huw
  rw [Angular.isOrbitDerivative_iff]
  intro g hg
  have hCd : Continuous (deriv C) := hC.continuous_deriv Angular.one_le_smooth
  have hg' : Continuous (deriv g) := Angular.continuous_deriv_test hg
  have hf : Angular.IsPeriodicTest (fun t => C t (g t)) :=
    ⟨hC.clm_apply hg.1, fun t => by
      show C (t + 1) (g (t + 1)) = C t (g t)
      rw [hp t, hg.2 t]⟩
  have h1 : Continuous fun t => deriv C t (g t) := hCd.clm_apply hg.1.continuous
  have h2 : Continuous fun t => C t (deriv g t) := hC.continuous.clm_apply hg'
  have hderiv : ∀ t, deriv (fun s => C s (g s)) t = deriv C t (g t) + C t (deriv g t) := fun t =>
    ((hC.differentiable Angular.one_le_smooth t).hasDerivAt.clm_apply
      (hg.1.differentiable Angular.one_le_smooth t).hasDerivAt).deriv
  have hsplit : Angular.toL (Angular.continuous_deriv_test hf) =
      Angular.toL h1 + Angular.toL h2 := by
    refine Lp.ext ?_
    filter_upwards [Angular.coe_toL (Angular.continuous_deriv_test hf), Angular.coe_toL h1,
      Angular.coe_toL h2, Lp.coeFn_add (Angular.toL h1) (Angular.toL h2)] with t a b c d
    rw [a, d, Pi.add_apply, b, c, hderiv]
  have hw := (Angular.isOrbitDerivative_iff u w).mp huw _ hf
  rw [hsplit, inner_add_right] at hw
  rw [inner_add_left,
    inner_mulLp_toL_of_skew hC.continuous hsk w hg.1.continuous hf.1.continuous,
    inner_mulLp_toL_of_skew hCd (skew_deriv hC hsk) u hg.1.continuous h1,
    inner_mulLp_toL_of_skew hC.continuous hsk u hg' h2, hw]
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
