import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.TensorFamily
import ImplicitAtlas.Impl.Full.FA.ElementaryWitness

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

example (c d : Coarsens a b) (hc : c.IsProd ∨ c.IsFace) (hd : d.IsProd ∨ d.IsFace) :
    c = d :=
  c.elementary_unique d hc hd

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
