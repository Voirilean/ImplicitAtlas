import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.LocalEquations
import ImplicitAtlas.Specs.Full.GW.TameGeometry

noncomputable section
namespace ImplicitAtlas.Full.GW

variable {V : Type} [AddCommGroup V] [Module ℝ V]
example {U : Type} (j : U → U) (J : V →ₗ[ℝ] V) (du : U → V) (v : U) :
    curveDbar j J du v = (1 / 2 : ℝ) • (du v + J (du (j v))) := rfl
example (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : symplecticFiber ω ↔
    (∀ v : V, ω v v = 0) ∧ (∀ v : V, (∀ w : V, ω v w = 0) → v = 0) := Iff.rfl
example (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) : tameFiber ω J ↔
    (∀ v : V, J (J v) = -v) ∧ ∀ v : V, v ≠ 0 → 0 < ω v (J v) := Iff.rfl

end ImplicitAtlas.Full.GW
end
