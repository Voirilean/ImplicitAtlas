import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum
import ImplicitAtlas.Specs.Full.HF.StableTrajectories

noncomputable section
namespace ImplicitAtlas.Full.HF

example {n k : ℕ} (b : BrokenVertices n k) :
    0 < k ∧ Monotone b.vertex ∧ b.vertex 0 = 0 ∧ b.vertex (Fin.last k) = Fin.last n :=
  ⟨b.positive, b.ordered, b.start, b.finish⟩
example {V W : Type} [Add V] (J : V → V) (A : W → V) (j : W → W) (v : V) (w : W) :
    cylinderJ J A j (v,w) = (J v + A w, j w) := rfl

end ImplicitAtlas.Full.HF
end
