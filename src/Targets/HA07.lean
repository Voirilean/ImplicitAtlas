import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

noncomputable section
namespace ImplicitAtlas.Full.HA

open scoped DirectSum
variable {R S : Type} [CommRing R] [PartialOrder S] [Fintype S]
example (F : Diagram R S) {p : ℕ} (σ : BarFlag S p) :
    flagValue F σ = F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) := rfl
example (F : Diagram R S) (q : ℤ) :
    flagSum F q = (⨁ p : ℕ, ⨁ σ : BarFlag S p, ↥((flagValue F σ).X (q + (p : ℤ)))) := rfl
example (F : Diagram R S) (q : ℤ) :
    (totalDiagram F).X q = ModuleCat.of R (flagSum F q) := totalDiagram_obj F q

end ImplicitAtlas.Full.HA
end
