import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.DR.CompactDual.PairSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.RelativeDuality

/-!
Scratch: proposed replacement for the third conjunct of `DerivedDualityStatement`
(compactness added to pair-setup existence), with a proof.
-/

noncomputable section
namespace ImplicitAtlas.Full.SA.DerivedDualityFix

open CategoryTheory ImplicitAtlas.Full.DR.CompactDual

def Third : Prop :=
  ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F) (S : DualSetup F M),
    (∀ [CompactSpace X] [T2Space X], PairSetupExistsStatement p S) ∧
      ∀ [CompactSpace X] [T2Space X] [CompactSpace ↥p.Y] (T : PairSetup p S),
        RelativeDualityStatement p S T

theorem third : Third := by
  intro R _ X _ F M p S
  refine ⟨?_, fun T => RelativeDuality.proved p S T⟩
  intro _ _
  haveI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  exact PairSetup.pairSetupExists S p

#print axioms third

end ImplicitAtlas.Full.SA.DerivedDualityFix
end
