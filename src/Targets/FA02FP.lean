import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

example (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i) :
    W.elemStep e (Or.inl he) ≫ W.byBlocks c B = W.byBlocks (e.trans c) A :=
  FModule.byBlocks_prod W e he c B A

end ImplicitAtlas.Full.FA
end
