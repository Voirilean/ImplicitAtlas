import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilteredCone
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.EvenStep
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep

noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- Pardon, Proposition A.4.14, inductive step. Refining the merged piece back
into the first two pieces induces an isomorphism on cohomology in every degree. -/
theorem mergeRefine_bijective
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n + 2)) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F) q).hom) := by
  refine homologyMap_bijective_of_filtered
    (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F)
    (2 * (n + 1)) (coarseFil F D) (fineFil F D)
    (fun _ z => mem_coarseFil_zero z) (fun _ x => mem_fineFil_zero x)
    (coarseFil_eq_zero_of_top F D _ le_rfl) (fineFil_eq_zero_of_top F D _ le_rfl) ?_ q
  intro k _
  change GradedStep F D k
  rcases Nat.even_or_odd k with hk | hk
  · exact gradedStep_even F D k hk
  · exact gradedStep_odd F h₂ D k hk

end ImplicitAtlas.PhaseOne
end
