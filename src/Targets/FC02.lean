import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FC.SphereCoefficients
import ImplicitAtlas.Specs.Full.FC.FloerVertex

noncomputable section
namespace ImplicitAtlas.Full.FC

variable (X : WT.ClosedTarget) (v : Vertex X)
example : AT.solvesHamilton (VFC.Rn X.dim) (omegaCharts X) v.H v.flow := v.solves
example : HF.timeOneRegular (VFC.Rn X.dim) v.flow := v.regular
example (l : liftData X v) [Fintype (orbits X v)] (c : chains X v) (q : orbits X v) :
    differential X v l c q = ∑ p, c p * countEntry X v l p q := differential_eval X v l c q

end ImplicitAtlas.Full.FC
end
