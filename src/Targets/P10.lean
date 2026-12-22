import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Result

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p10
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℤ} (A : Atlas X Bool d) (h : Proto A) :
    (∀ (K : KSet X) (q : ℤ),
        Function.Surjective
          (((pairModel A h).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).f q)) ∧
      Nonempty (atlasTwoCone A ≅ (pairModel A h).obj ⟨Set.univ, isCompact_univ⟩) :=
  ⟨pairModelRestriction_surjective A h, ⟨pairModelIso A h⟩⟩

end ImplicitAtlas.PhaseOne
end
