import Mathlib
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat

noncomputable section
namespace ImplicitAtlas.Full.FA
variable {Z : SemiBase} {P : Generators Z}
example (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) : FlowFactors t :=
  FlowFactors.concat t k q hl hr a b

example (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    (FlowFactors.concat t k q hl hr a b).m = a.m + b.m ∧
    (FlowFactors.concat t k q hl hr a b).ell = a.ell + b.ell :=
  FlowFactors.concat_size t k q hl hr a b

example (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (i : Fin (FlowFactors.concat t k q hl hr a b).m) :
    (∃ j : Fin a.m, i.val = j.val ∧ (FlowFactors.concat t k q hl hr a b).factor i = a.factor j) ∨
    (∃ j : Fin b.m, i.val = a.m + j.val ∧ (FlowFactors.concat t k q hl hr a b).factor i = b.factor j) :=
  FlowFactors.concat_factor t k q hl hr a b i


end ImplicitAtlas.Full.FA
end
