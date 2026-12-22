import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem verify_p03be (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n + 2))
    (k : ℕ) (hk : Odd k) : GradedStep F D k :=
  gradedStep_odd F h₂ D k hk

end ImplicitAtlas.PhaseOne
end
