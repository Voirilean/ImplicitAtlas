import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Impl.Full.FA.DecompositionPrecedence

/-!
# Factors of the strata strictly precede the target (Pardon, p. 53, Definition 7.1.7)

Every element `s` of `S_W(σ,p,q)` (a choice (7.1.3)–(7.1.5) all of whose factors lie in the
support) is, through `FlowFactors.toDecomposition`, a position-based `Decomposition` of the triple
`t = (σ,p,q)` in the sense of FA01.  The theorem `decomposition_factors_precede` of FA01
(`Decomposition.factors_precede`, Pardon p. 53: "the triples indexing the domain strictly precede
the triple indexing the target") therefore applies: when `s` has at least two factors, every factor
strictly precedes `t` (`FlowIndex.precedes`).  This is the input for the factor-order well-founded
induction over `S_W` used later; the global well-foundedness statement is not part of this card.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every factor of an element of `S_W(σ,p,q)` with at least two factors strictly precedes
`(σ,p,q)` (Definition 7.1.3). -/
theorem FModule.Strata.factor_precedes (W : FModule C P) {t : FlowTriple P}
    (s : FModule.Strata W t) (hm : 2 ≤ s.1.m) (i : Fin s.1.m) :
    precedes (s.1.factor i) t :=
  Decomposition.factors_precede Z P t s.1.toDecomposition hm i

/-- The same statement through the bridge `toDecomposition` to the position-based encoding: the
`i`-th factor of the decomposition of `t` underlying `s` is the `i`-th factor of `s`. -/
theorem FModule.Strata.toDecomposition_fac (W : FModule C P) {t : FlowTriple P}
    (s : FModule.Strata W t) (i : Fin s.1.m) :
    s.1.toDecomposition.fac i = s.1.factor i := rfl

/-- All factors of a stratum are in the support and, if there are at least two of them, strictly
precede `t`: the combination used to induct along the factor order. -/
theorem FModule.Strata.factor_supp_precedes (W : FModule C P) {t : FlowTriple P}
    (s : FModule.Strata W t) (hm : 2 ≤ s.1.m) (i : Fin s.1.m) :
    W.Supp (s.1.factor i) ∧ precedes (s.1.factor i) t :=
  ⟨s.2 i, FModule.Strata.factor_precedes W s hm i⟩

end ImplicitAtlas.Full.FA
end
