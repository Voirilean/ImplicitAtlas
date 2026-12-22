import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Specs.Full.EL.EndSpectrum

noncomputable section
namespace ImplicitAtlas.Full.EL

example {Ω V : Type} [AddCommGroup V] [Module ℝ V] (D : (Ω → V) → Ω → V)
    (ρ : Ω → ℝ) (δ : ℝ) (u : Ω → V) (x : Ω) :
    weightedConjugate D ρ δ u x =
      Real.exp (δ * ρ x) • D (fun z => Real.exp (-δ * ρ z) • u z) x := rfl
example {H : Type} [AddCommGroup H] [Module ℝ H]
    (dom : Submodule ℝ H) (A : ↥dom →ₗ[ℝ] H) (δ : ℝ) :
    isEndGap dom A δ ↔ 0 < δ ∧
      IsLeast ((fun a : ℝ => |a|) '' {a : ℝ | ∃ v : ↥dom, v.val ≠ 0 ∧ A v = a • v.val}) δ :=
  Iff.rfl

end ImplicitAtlas.Full.EL
end
