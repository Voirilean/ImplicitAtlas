import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps

/-! Passing from two almost everywhere identities to the estimate of the difference. -/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ENNReal

/-- The extended chart norm only depends on the function almost everywhere. -/
theorem enorm_congr_ae {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 g = chartSobolevENorm U k 2 f := by
  obtain ⟨hg, hfne, hnorm⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 two_exp2 f g h hf
  have hgne : chartSobolevENorm U k 2 g ≠ ⊤ :=
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 two_exp2 g f
      h.symm hg).2.1
  exact (ENNReal.toReal_eq_toReal_iff' hgne hfne).1 hnorm.symm

theorem transfer_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {W : Set PlaneCoord} (hW : IsOpen W) (Φ Ψ : PlaneCoord → Fin n → ℝ)
    (L : PlaneCoord → E →L[ℝ] (Fin n → ℝ)) (u0 u1 : PlaneCoord → E)
    (h1 : ∀ᵐ y ∂(volume.restrict W), Φ y = L y (u0 y))
    (h2 : ∀ᵐ y ∂(volume.restrict W), Ψ y = L y (u1 y))
    (hs : ∀ i, IsChartSobolev W m 2 (fun y => (Φ y - Ψ y) i)) {C : ℝ≥0∞}
    (hn : (∑ i, chartSobolevENorm W m 2 (fun y => (Φ y - Ψ y) i)) ≤ C) :
    (∀ i, IsChartSobolev W m 2 (fun y => L y (u0 y - u1 y) i)) ∧
      (∑ i, chartSobolevENorm W m 2 (fun y => L y (u0 y - u1 y) i)) ≤ C := by
  have hae : ∀ i : Fin n, (fun y => (Φ y - Ψ y) i) =ᵐ[volume.restrict W]
      fun y => L y (u0 y - u1 y) i := by
    intro i
    filter_upwards [h1, h2] with y a b
    rw [a, b, map_sub]
  have htr := fun i => ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant W hW m 2
    two_exp2 _ _ (hae i) (hs i)
  refine ⟨fun i => (htr i).1, ?_⟩
  have e : (∑ i, chartSobolevENorm W m 2 (fun y => L y (u0 y - u1 y) i)) =
      ∑ i, chartSobolevENorm W m 2 (fun y => (Φ y - Ψ y) i) :=
    Finset.sum_congr rfl fun i _ => enorm_congr_ae hW (hae i) (hs i)
  rw [e]
  exact hn

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
