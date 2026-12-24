import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismAlternating
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.RefinementIndependence

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.RefinementIndependence

theorem verify_pr_ffrh_D_aux : ∀ (F : OpenModule R X) {V W : OpenCechCover X} (f g : CoverRefinement V W) (p : ℕ)
    (z : CechCochains F V (p + 1)), z ∈ cechCocycles F V (p + 1) →
    ∃ c ∈ cechAlt F W p, cechD F W p c
      = cechMap (𝟙 F.diagram) f (p + 1) z - cechMap (𝟙 F.diagram) g (p + 1) z :=
  fun F _ _ f g p z hz => refinement_independence_aux F f g p z hz

theorem verify_pr_ffrh_D_indep : ∀ (F : OpenModule R X), RefinementIndependenceStatement F :=
  refinement_independence
