import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Inverse
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.NormEigen

/-!
# Spectral gap of a nondegenerate self-adjoint orbit operator (card PR_ANALYSIS_EL2-ASY-GAP-ASSEMBLE)

Pardon, arXiv:1309.2370v6, (C.11.7) and C.1.6.  Let `T` be the compact self-adjoint inverse of `A`
and `μ` an eigenvalue of `T` with `|μ| = ‖T‖`.  Then `‖T‖⁻¹` is the least absolute value of an
eigenvalue of `A`, attained by `μ⁻¹`, and `‖T‖⁻¹ ‖u‖ ≤ ‖A u‖` on the domain.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A self-adjoint injective orbit operator with compact graph embedding has a positive least
absolute eigenvalue, which is also its coercivity constant. -/
theorem gapOfCompactGraph [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    ∃ gap : ℝ, isEndGap (orbitH1 V) A gap ∧
      ∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖ := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨T, hsurj, hTA, hsym, hT, hcpt⟩ := compactInverseOfGraph A hs hi hcompact
  obtain ⟨μ, v, hv, hTv, hμ⟩ := compactSymmetricNormEigen T hsym hT hcpt
  have hM : 0 < ‖T‖ :=
    (norm_nonneg T).lt_of_ne' fun h => hT ((ContinuousLinearMap.opNorm_zero_iff T).1 h)
  have hμ0 : μ ≠ 0 := abs_pos.1 (hμ ▸ hM)
  have hco : ∀ u : ↥(orbitH1 V), ‖T‖⁻¹ * ‖u.val‖ ≤ ‖A u‖ := by
    intro u
    rw [inv_mul_le_iff₀ hM]
    calc ‖u.val‖ = ‖T (A u)‖ := by rw [hTA]
      _ ≤ ‖T‖ * ‖A u‖ := T.le_opNorm _
  refine ⟨‖T‖⁻¹, ⟨inv_pos.2 hM, ?_, ?_⟩, hco⟩
  · obtain ⟨w, hw, hwv⟩ := hsurj v
    have hu : (μ⁻¹ • w).val = v := by
      rw [Submodule.coe_smul, hwv, hTv, inv_smul_smul₀ hμ0]
    refine ⟨μ⁻¹, ⟨μ⁻¹ • w, ?_, ?_⟩, ?_⟩
    · rw [hu]
      exact hv
    · rw [LinearMap.map_smul, hw, hu]
    · simp only [abs_inv, hμ]
  · rintro a ⟨l, ⟨w, hw, hAw⟩, rfl⟩
    have h := hco w
    rw [hAw, norm_smul, Real.norm_eq_abs] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hw)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
end
