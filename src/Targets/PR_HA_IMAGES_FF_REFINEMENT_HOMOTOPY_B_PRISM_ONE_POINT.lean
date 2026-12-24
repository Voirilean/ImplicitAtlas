import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint

theorem verify_pr_ffrh_B_onePoint_prism : ∀ (F : OpenModule R X) {V W : OpenCechCover X} (f g : CoverRefinement V W)
    (b : W.ι), (∀ β, β ≠ b → f.toFun β = g.toFun β) → ∀ (p : ℕ) (z : CechCochains F V (p + 1)),
    z ∈ cechAlt F V (p + 1) →
      prismOnePoint F f g b p z ∈ cechAlt F W p ∧
      (∀ s : Fin (p + 1) → W.ι, (∀ j, s j ≠ b) → prismOnePoint F f g b p z s = 0) ∧
      (z ∈ cechCocycles F V (p + 1) → cechD F W p (prismOnePoint F f g b p z)
        = cechMap (𝟙 F.diagram) g (p + 1) z - cechMap (𝟙 F.diagram) f (p + 1) z) :=
  onePoint_prism
