import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Intervals.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

example (c : Coarsens a b) (i : Fin b.m) : Nonempty (c.Block i) :=
  FlowFactors.Coarsens.block_exists c i

example (c : Coarsens a b) (i : Fin b.m) (B B' : c.Block i) : B.word = B'.word :=
  FlowFactors.Coarsens.block_word_unique c i B B'

end ImplicitAtlas.Full.FA
end
