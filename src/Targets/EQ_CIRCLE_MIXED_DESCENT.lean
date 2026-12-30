import ImplicitAtlas.Specs.Full.EQ.MixedComplex
import ImplicitAtlas.Impl.Full.EQ.CircleMixedDescent.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

universe uS uM

theorem verify_EQ_CIRCLE_MIXED_DESCENT :
  ∀ {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    (zz : MixedResolutionZigZag.{uS, uM} Z S G),
    MixedDescentComparisonStatement zz ↔
      (MixedZigZagTrivialKanStatement zz ∧
        Nonempty (FA.DescentComparison zz.mapAToBase zz.diagA zz.diag.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapAToB zz.diagA zz.diagB.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapCToB zz.diagC zz.diagB.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapCTo0 zz.diagC zz.diag0.toH0Diagram)) :=
  @ImplicitAtlas.Full.EQ.CircleMixedDescent.proved
