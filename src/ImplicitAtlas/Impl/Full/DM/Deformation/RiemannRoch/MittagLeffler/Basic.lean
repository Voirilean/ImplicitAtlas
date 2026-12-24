import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Local
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Pairing
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Solve

/-!
# Mittag-Leffler half of the dimension jump

Knöppel, *Riemann surfaces*, Theorem 9.2.2, Lemma 9.2.14 and Theorem 9.2.15.  Either every
holomorphic section of the dual bundle is one order better at `p`, and then the `∂̄` equation is
solvable and produces a function with a pole of order exactly `D p + 1`, or some dual section is
not.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch

open MittagLeffler

theorem jump_or_jump (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) :
    (∃ q ∈ diffSpace M 0 E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
              (z - chartAt ℂ p p) ^ (-D p) * h z) ∨
      (∃ q ∈ diffSpace M 1 (fun x => -D x), ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
              (z - chartAt ℂ p p) ^ (E p) * h z) := by
  by_cases hV : DualVanishing D E p
  · left
    obtain ⟨A⟩ := exists_poleChart D hD p
    obtain ⟨u, hu⟩ := solve_correction M D E p hD hp hne A
      (pairing_zero M D E p hD hp hne A hV)
    exact correction_gives_jump D E p hp hne A u hu
  · right
    unfold DualVanishing at hV
    push_neg at hV
    obtain ⟨g, hg, h⟩ := hV
    exact ⟨g, hg, fun ⟨H, hH, e⟩ => h H hH e⟩

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
end
