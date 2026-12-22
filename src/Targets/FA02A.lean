import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.FModuleDef

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]

example (W : FModule C P) (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    W.obj (t.left k q hl) ⊗ W.obj (t.right k q hr) ⟶ W.obj t := W.prod t k q hl hr

example (W : FModule C P) (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) : W.obj (t.omit k h0 hn) ⟶ W.obj t := W.face t k h0 hn

example (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    (t.left k q hl).n = k.val ∧ (t.right k q hr).n = t.n - k.val ∧
      precedes (t.left k q hl) t ∧ precedes (t.right k q hr) t :=
  ⟨t.left_n k q hl, t.right_n k q hr, t.left_precedes k q hl hr, t.right_precedes k q hl hr⟩

example (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    (t.omit k h0 hn).n = t.n - 1 ∧ precedes (t.omit k h0 hn) t :=
  ⟨t.omit_n k h0 hn, t.omit_precedes k h0 hn⟩

example : Category (FModule C P) := inferInstance

example {Y : SemiBase} (f : SemiBase.Hom Y Z) (W : FModule C P)
    (t : FlowTriple (Generators.pullback f P)) :
    (W.pullback f).obj t = W.obj (t.along f) := W.pullback_obj f t

end ImplicitAtlas.Full.FA
end
