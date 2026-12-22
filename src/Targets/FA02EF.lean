import Mathlib
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift

noncomputable section
namespace ImplicitAtlas.Full.FA
variable {Z : SemiBase} {P : Generators Z}
example (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (a : FlowFactors (t.omit k h0 hn)) : FlowFactors t :=
  FlowFactors.insertVertex t k h0 hn a

example (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (a : FlowFactors (t.omit k h0 hn)) :
    (FlowFactors.insertVertex t k h0 hn a).m = a.m ∧
    (FlowFactors.insertVertex t k h0 hn a).ell = a.ell :=
  FlowFactors.insertVertex_size t k h0 hn a

example (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (a : FlowFactors (t.omit k h0 hn))
    (i : Fin (FlowFactors.insertVertex t k h0 hn a).m) :
    ∃ j : Fin a.m, i.val = j.val ∧ (FlowFactors.insertVertex t k h0 hn a).factor i = a.factor j :=
  FlowFactors.insertVertex_factor t k h0 hn a i


end ImplicitAtlas.Full.FA
end
