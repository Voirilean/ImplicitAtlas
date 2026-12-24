import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.PartialSurjectivity

open Filter
open scoped Topology
open ImplicitAtlas.Full.EL

theorem verify_PRA01_IF_ZERO_OPEN
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∀ᶠ t : W × PlaneCoord in nhds (w, z),
      Function.Surjective (fderiv ℝ (F t.1) t.2) :=
  ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.eventuallySurjectivePlaneDerivative r hr F w z hF hsurj
