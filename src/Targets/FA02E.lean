import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleStrata

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasInitial C]

example (W : FModule C P) (t : FlowTriple P) (h : ¬ IsInitialObj (W.obj t)) : W.Supp t :=
  FModule.Supp.nonzero t h

example (W : FModule C P) (t : FlowTriple P) :
    W.Supp t ↔ ∃ u : FlowFactors t, ∀ i : Fin u.m, ¬ IsInitialObj (W.obj (u.factor i)) :=
  W.supp_iff_exists t

example (W : FModule C P) (t : FlowTriple P) :
    FModule.Strata W t = {u : FlowFactors t // ∀ i : Fin u.m, W.Supp (u.factor i)} := rfl

example (W : FModule C P) (t : FlowTriple P) : PartialOrder (FModule.Strata W t) := inferInstance

example (W : FModule C P) {t : FlowTriple P} (s s' : FModule.Strata W t) :
    s ≤ s' ↔ FlowFactors.Le s.1 s'.1 := FModule.Strata.le_iff W s s'

example (W : FModule C P) {t : FlowTriple P} (s : FModule.Strata W t) :
    s.codim = s.1.codim := rfl

example (W : FModule C P) {t : FlowTriple P} {s s' : FModule.Strata W t} (h : s ≤ s') :
    s'.codim ≤ s.codim := FModule.Strata.codim_antitone h

example (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) (s : FModule.Strata W t) :
    s ≤ FModule.Strata.top W t h := FModule.Strata.le_top W t h s

example (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) :
    (FModule.Strata.top W t h).1 = FlowFactors.top t := FModule.Strata.top_val W t h

example (W : FModule C P) (t : FlowTriple P) :
    Nonempty (FModule.Strata W t) ↔ W.Supp t := FModule.Strata.nonempty_iff W t

end ImplicitAtlas.Full.FA
end
