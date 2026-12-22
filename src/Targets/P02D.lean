import ImplicitAtlas.Specs.ChartData
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ZeroSetChart.Main

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne


theorem verify_p02d {M Q R : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {U : Set M} (hU : IsOpen U) {G : M → R} (hG : ContDiffOn ℝ ∞ G U)
    {z₀ : M} (hz₀ : z₀ ∈ U) (h₀ : G z₀ = 0)
    (q : M →L[ℝ] Q) (hq : Function.Surjective q)
    (hsurj : ∀ w : R, ∃ v : M, q v = 0 ∧ fderiv ℝ G z₀ v = w)
    (m : ℕ)
    (hm : (m : ℤ) = (Module.finrank ℝ M : ℤ) - Module.finrank ℝ R - Module.finrank ℝ Q) :
    ∃ e : PartialHomeomorph {z : M // G z = 0} (VFC.Rn m × Q),
      (⟨z₀, h₀⟩ : {z : M // G z = 0}) ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = q z.val :=
  zero_set_homeo hU hG hz₀ h₀ q hq hsurj m hm

end ImplicitAtlas.PhaseOne
end
