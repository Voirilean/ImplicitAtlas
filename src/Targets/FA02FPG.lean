import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.LocalWord.Main
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000
example (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i) (i : Fin d.m) :
    (((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val) ∧
      (A i).word = (B i).word) ∨
    (∃ q : Coarsens (A i).word (B i).word, ∃ hq : q.IsProd,
      c.cut i.val + (q.productPosition hq).slot.val = (e.productPosition he).slot.val) :=
  FlowFactors.Coarsens.product_block_word e he c B A i

end ImplicitAtlas.Full.FA
end
