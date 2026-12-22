import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleModels
import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe v u w w'

variable {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [HasInitial C]

example (W : FModule C P) : FModule PartOrd.{w'} P := W.strataModule

example (W : FModule C P) (t : FlowTriple P) :
    ↥((W.strataModule).obj t) = FModule.Strata W t := W.strataModule_obj t

end ImplicitAtlas.Full.FA
end
