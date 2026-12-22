import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum
import ImplicitAtlas.Specs.Full.GW.ThickenedEquation

noncomputable section
namespace ImplicitAtlas.Full.GW

variable {I : Type} [Fintype I] {E : I → Type}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  {Y : Type} [AddCommGroup Y] [Module ℝ Y]
example (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) :
    residual b L e = b + ∑ i, L i (e i) := rfl
example (b : Y) (L L' : ∀ i, E i →ₗ[ℝ] Y) (e e' : ∀ i, E i)
    (h : ∀ i, L' i (e' i) = L i (e i)) : residual b L' e' = residual b L e :=
  residual_congr b L L' e e' h

end ImplicitAtlas.Full.GW
end
