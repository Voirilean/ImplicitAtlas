import Mathlib
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

example (J : AlmostComplexStructure I X) (x : X) (v : TangentSpace I x) :
    J.endo x (J.endo x v) = -v := J.sq x v
example (D : CodimTwoSubmanifold I X) : D.interior = D.carrier \ D.bdry := rfl
example {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
    (IS : ModelWithCorners ℝ ES HS) {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
    (u : S → X) (z : S) (D : CodimTwoSubmanifold I X) :
    IsTransverseAt IS u z D ↔
      LinearMap.range (mfderiv IS I u z).toLinearMap ⊔ D.tangent (u z) = ⊤ := Iff.rfl
example (σ : SymplecticStructure I X) (J : AlmostComplexStructure I X) (h : σ.IsCompatibleWith J)
    (x : X) (v w : TangentSpace I x) :
    σ.omega x (J.endo x v) (J.endo x w) = σ.omega x v w := h.2 x v w
example (σ : SymplecticStructure I X) (H : X → ℝ) (x : X) (w : TangentSpace I x) :
    σ.omega x (hamiltonianField σ H x) w = (mfderiv I 𝓘(ℝ, ℝ) H x w : ℝ) :=
  hamiltonianField_spec σ H x w

end ImplicitAtlas.Full.AN
end
