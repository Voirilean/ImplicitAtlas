import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Identity.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

example (x : FlowFactors t) (B : ∀ i, (Coarsens.refl x).Block i) :
    W.byBlocks (Coarsens.refl x) B = 𝟙 (W.tensorFactors x) :=
  FModule.byBlocks_refl W x B

end ImplicitAtlas.Full.FA
end
