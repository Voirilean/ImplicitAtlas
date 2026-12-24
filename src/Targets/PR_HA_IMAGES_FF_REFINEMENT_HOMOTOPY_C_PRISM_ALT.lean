import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismAlternating

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismAlternating

theorem verify_pr_ffrh_C_prismAlt : ∀ (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1)) (s : Fin (p + 1) → W.ι),
    prismGeneral F f g p z s = ∑ k : Fin (p + 1), if f.toFun (s k) ≠ g.toFun (s k)
      then prismOnePoint F (stepF f g (s k)) (stepG f g (s k)) (s k) p z s else 0 :=
  prismGeneral_apply

theorem verify_pr_ffrh_C_prismAlt_mem : ∀ (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1)), z ∈ cechAlt F V (p + 1) →
    prismGeneral F f g p z ∈ cechAlt F W p :=
  prismGeneral_alt
