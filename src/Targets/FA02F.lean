import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleCompose
import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Specs.Full.FA.FModuleDiagram

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasInitial C]

example (W : FModule C P) {t : FlowTriple P} (s : FModule.Strata W t) :
    s.obj = W.tensorFactors s.1 := rfl

example (W : FModule C P) {t : FlowTriple P} {s s' : FModule.Strata W t} (h : s ≤ s') :
    s.obj ⟶ s'.obj := FModule.Strata.map h

example (W : FModule C P) {t : FlowTriple P} {s s' : FModule.Strata W t} (h : s ≤ s') :
    FModule.Strata.map h ≫ W.compose s'.1 = W.compose s.1 := FModule.Strata.map_compose h

example (W : FModule C P) {t : FlowTriple P} {s s' s'' : FModule.Strata W t} (h : s ≤ s')
    (h' : s' ≤ s'') :
    FModule.Strata.map h ≫ FModule.Strata.map h' = FModule.Strata.map (h.trans h') :=
  FModule.Strata.map_comp h h'

example (W : FModule C P) {t : FlowTriple P} {s s' : FModule.Strata W t}
    (c : FlowFactors.Coarsens s.1 s'.1) (hc : c.IsProd ∨ c.IsFace) (h : s ≤ s') :
    FModule.Strata.map h = W.elemStep c hc := FModule.Strata.map_elem c hc h

example (W : FModule C P) (t : FlowTriple P) : FModule.Strata W t ⥤ C := W.strataDiagram t

example (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) :
    FModule.Strata.Boundary W t h ⥤ C := W.boundaryDiagram t h

example (W : FModule C P) (t : FlowTriple P) (h : W.Supp t)
    [HasColimit (W.boundaryDiagram t h)] : colimit (W.boundaryDiagram t h) ⟶ W.obj t :=
  W.boundaryMap t h

end ImplicitAtlas.Full.FA
end
