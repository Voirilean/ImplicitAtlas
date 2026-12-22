import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p11
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℤ} (A : Atlas X Bool d) (h : Proto A) :
    PairPushFormula A ∧ SupportedCone A (pairModel A h) (pairModelIso A h) :=
  pairModel_spec A h

end ImplicitAtlas.PhaseOne
end
