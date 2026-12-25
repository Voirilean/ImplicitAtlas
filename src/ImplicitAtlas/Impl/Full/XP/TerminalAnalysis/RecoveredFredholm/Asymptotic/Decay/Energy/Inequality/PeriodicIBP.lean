import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# Periodic integration by parts on the orbit circle (Pardon (C.11.9), p. 189)

For smooth period-one `f, g` and a smooth period-one operator field `B` near the zero section,
the derivative of `t ↦ ⟪f t, B (t, f t) (g t)⟫` integrates to zero over one period.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

/-- Integration by parts moving the derivative from `g` onto `f`, `B (t, f t)` and the inner
product. -/
theorem periodic_integrationByParts {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : ℝ × V → V →L[ℝ] V) (r₀ : ℝ) (_hr₀ : 0 < r₀)
    (hB : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1)
    (f g : ℝ → V) (hf : ContDiff ℝ ∞ f ∧ Function.Periodic f 1)
    (hg : ContDiff ℝ ∞ g ∧ Function.Periodic g 1) (hsmall : ∀ t : ℝ, ‖f t‖ < r₀) :
    (∫ t : ℝ, ⟪f t, B (t, f t) (deriv g t)⟫ ∂orbitMeasure) =
      -(∫ t : ℝ, ⟪deriv f t, B (t, f t) (g t)⟫ ∂orbitMeasure) -
        ∫ t : ℝ, ⟪f t, fderiv ℝ B (t, f t) (1, deriv f t) (g t)⟫ ∂orbitMeasure := by
  have hopen : IsOpen {p : ℝ × V | ‖p.2‖ < r₀} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfd : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.1.differentiable h1 t).hasDerivAt
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.1.differentiable h1 t).hasDerivAt
  have hfc : Continuous (deriv f) := hf.1.continuous_deriv h1
  have hgc : Continuous (deriv g) := hg.1.continuous_deriv h1
  have hpath : Continuous fun t : ℝ => (t, f t) := continuous_id.prod_mk hf.1.continuous
  have hBc : Continuous fun t => B (t, f t) :=
    hB.1.continuousOn.comp_continuous hpath fun t => hsmall t
  have hB'c : Continuous fun t => fderiv ℝ B (t, f t) :=
    (hB.1.continuousOn_fderiv_of_isOpen hopen h1).comp_continuous hpath fun t => hsmall t
  have hBd : ∀ t, HasDerivAt (fun t => B (t, f t)) (fderiv ℝ B (t, f t) (1, deriv f t)) t := by
    intro t
    have hd : DifferentiableAt ℝ B (t, f t) :=
      (hB.1.contDiffAt (hopen.mem_nhds (hsmall t))).differentiableAt h1
    exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prod (hfd t))
  set A : ℝ → ℝ := fun t => ⟪f t, fderiv ℝ B (t, f t) (1, deriv f t) (g t)⟫ with hA
  set C : ℝ → ℝ := fun t => ⟪deriv f t, B (t, f t) (g t)⟫ with hC
  set D : ℝ → ℝ := fun t => ⟪f t, B (t, f t) (deriv g t)⟫ with hD
  have hAc : Continuous A :=
    hf.1.continuous.inner ((hB'c.clm_apply (continuous_const.prod_mk hfc)).clm_apply
      hg.1.continuous)
  have hCc : Continuous C := hfc.inner (hBc.clm_apply hg.1.continuous)
  have hDc : Continuous D := hf.1.continuous.inner (hBc.clm_apply hgc)
  set F : ℝ → ℝ := fun t => ⟪f t, B (t, f t) (g t)⟫ with hF
  have hFd : ∀ t, HasDerivAt F (A t + D t + C t) t := by
    intro t
    have h := (hfd t).inner ℝ ((hBd t).clm_apply (hgd t))
    rw [inner_add_right] at h
    exact h
  have hint : ∫ t in (0:ℝ)..1, (A t + D t + C t) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFd t)
      (((hAc.add hDc).add hCc).intervalIntegrable _ _)
  have hper : F 1 = F 0 := by
    have hf1 : f 1 = f 0 := by simpa using hf.2 0
    have hg1 : g 1 = g 0 := by simpa using hg.2 0
    have hB1 : B (1, f 0) = B (0, f 0) := by simpa using hB.2 (f 0) (hsmall 0) 0
    simp only [hF, hf1, hg1, hB1]
  rw [hper, sub_self, intervalIntegral.integral_add ((hAc.add hDc).intervalIntegrable _ _)
    (hCc.intervalIntegrable _ _), intervalIntegral.integral_add (hAc.intervalIntegrable _ _)
    (hDc.intervalIntegrable _ _)] at hint
  have hm : ∀ u : ℝ → ℝ, ∫ t, u t ∂orbitMeasure = ∫ t in (0:ℝ)..1, u t := fun u => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rfl
  show ∫ t, D t ∂orbitMeasure = -(∫ t, C t ∂orbitMeasure) - ∫ t, A t ∂orbitMeasure
  rw [hm, hm, hm]
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

end
