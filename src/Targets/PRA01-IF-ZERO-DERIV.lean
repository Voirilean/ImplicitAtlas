import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.AugmentedDerivative

open Filter
open scoped Topology
open ImplicitAtlas.Full.EL

theorem verify_PRA01_IF_ZERO_DERIV
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∃ e : (W × PlaneCoord) ≃L[ℝ] (W × (Fin 2 → ℝ)),
      HasFDerivAt (fun t : W × PlaneCoord => (t.1, F t.1 t.2))
        (e : (W × PlaneCoord) →L[ℝ] (W × (Fin 2 → ℝ))) (w, z) :=
  ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.augmentedHasFDerivAtEquiv r hr F w z hF hsurj
