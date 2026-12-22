import Mathlib
import ImplicitAtlas.Impl.Full.FA.StrataPosetMaps.Monotone

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {t : FlowTriple P} {k : Fin (t.n + 1)}
    {q : P.gen (Z.vertexAt t.σ k)} {hl : 0 < k.val ∨ P.action _ t.p < P.action _ q}
    {hr : k.val < t.n ∨ P.action _ q < P.action _ t.q}
    {a a' : FlowFactors (t.left k q hl)} {b b' : FlowFactors (t.right k q hr)}
    (ha : a ≤ a') (hb : b ≤ b') :
    FlowFactors.concat t k q hl hr a b ≤ FlowFactors.concat t k q hl hr a' b' :=
  FlowFactors.concat_mono ha hb

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {t : FlowTriple P} {k : Fin (t.n + 1)}
    {h0 : 0 < k.val} {hn : k.val < t.n} {a a' : FlowFactors (t.omit k h0 hn)} (h : a ≤ a') :
    FlowFactors.insertVertex t k h0 hn a ≤ FlowFactors.insertVertex t k h0 hn a' :=
  FlowFactors.insertVertex_mono h
