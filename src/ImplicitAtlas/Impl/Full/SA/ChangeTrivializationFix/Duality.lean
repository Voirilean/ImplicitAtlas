import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.DR.CompactDual.PairSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.RelativeDuality

/-!
# Lemma A.9.12, closed-pair version, over compact Hausdorff spaces

Regression for the third conjunct of `DerivedDualityStatement`: with compactness of the ambient
space the pair setup exists and gives the relative duality.
-/

noncomputable section
namespace ImplicitAtlas.Full.SA.ChangeTrivializationFix

open CategoryTheory ImplicitAtlas.Full.DR.CompactDual

theorem pairSetupDuality_compact (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F) (S : DualSetup F M) :
    (∀ [CompactSpace X] [T2Space X], PairSetupExistsStatement p S) ∧
      ∀ [CompactSpace X] [T2Space X] [CompactSpace ↥p.Y] (T : PairSetup p S),
        RelativeDualityStatement p S T := by
  refine ⟨?_, fun T => RelativeDuality.proved p S T⟩
  intro _ _
  haveI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  exact PairSetup.pairSetupExists S p

end ImplicitAtlas.Full.SA.ChangeTrivializationFix
end
