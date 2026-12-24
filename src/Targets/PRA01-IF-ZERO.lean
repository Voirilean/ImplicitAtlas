import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.LocalZero

open ImplicitAtlas.Full.EL

theorem verify_PRA01_IF_ZERO
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord) (V : Set PlaneCoord)
    (hV : IsOpen V) (hz : z ∈ V)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hzero : F w z = 0)
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∃ (x : W → PlaneCoord) (Ω : Set W) (U : Set PlaneCoord),
      IsOpen Ω ∧ w ∈ Ω ∧ IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧ x w = z ∧
      ContDiffOn ℝ (r : ℕ) x Ω ∧
      ∀ b ∈ Ω, x b ∈ U ∧ F b (x b) = 0 ∧
        Function.Surjective (fderiv ℝ (F b) (x b)) ∧
        ∀ y ∈ U, F b y = 0 → y = x b :=
  ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.parametricLocalZero r hr F w z V hV hz hF hzero hsurj
