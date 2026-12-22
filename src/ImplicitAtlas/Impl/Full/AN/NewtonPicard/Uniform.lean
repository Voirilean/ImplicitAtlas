import ImplicitAtlas.Specs.Full.AN.NewtonPicard
import ImplicitAtlas.Impl.Full.AN.NeumannCorrection.Uniform

/-! Conditional deduction of the small-parameter assertion of Propositions
B.9.2 and C.9.2 from the geometric estimates. -/
namespace ImplicitAtlas.Full.AN
open Filter
open scoped Topology

variable {W Y P Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Zero Z] [TopologicalSpace P] [Zero P]

/-- In B take p = (α,y) and the B.6 rate, in C take p = (α,w,y) in
the allowed stratum and the C.6 rate for the exponent supplied there.
The approximation T is from the two paths of B.7.7 or C.7.8. -/
theorem newtonIteration_of_gluing_estimates (allowed : Set P)
    (f : P → GluingFiber) (dom : ∀ p, Set (f p).X)
    (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
    (L : ∀ p, (f p).X → Z) (T : ∀ p, (f p).H →L[ℝ] (f p).X)
    (rate : P → ℝ) (hcomp : ∀ p, CompleteSpace (f p).X)
    (hr : Tendsto rate (𝓝[allowed] 0) (𝓝 0))
    (hp : PregluingBounds (𝓝[allowed] 0) f F₀ pre rate)
    (ha : ApproximateEstimates (𝓝[allowed] 0) f L T)
    (hu : UniformQuadraticEstimate (𝓝[allowed] 0) f dom)
    (hk : PregluedSmall (𝓝[allowed] 0) f F₀ pre) :
    UniformNewtonIteration (𝓝[allowed] 0) f dom F₀ pre T :=
  uniformNewton_of_estimates _ _ _ _ _ _ L hcomp hu
    (corrected_of_approximate _ _ _ _ ha)
    hk (residual_tendsto _ _ _ _ _ _ hr hp hu hk)

end ImplicitAtlas.Full.AN
