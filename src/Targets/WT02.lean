import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.WT.StableInput
import ImplicitAtlas.Specs.Full.WT.RepresentedPush

noncomputable section
namespace ImplicitAtlas.Full.WT

open scoped Classical
variable (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]
example (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (v : SourceCech P J A O →ₗ[ℚ] ℚ)
    (z : SA.SteenrodH ℚ (maps P J) (degree P)) (c : Output P) :
    pushEquations P J A O e v z c ↔
    (∀ η : Output P →ₗ[ℚ] ℚ, η c = v (pullTest P J A O e (stEval P J) η)) ∧
      SA.steenrodPush ℚ (degree P) (stEval P J) z = singularImage P c := Iff.rfl
example (c : Output P) : represented P J c ↔
    ∃ (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
      (e : GA.ChartIdentification A ℚ O) (h : GA.UnitsAt A.lab ℚ)
      (v : SourceCech P J A O →ₗ[ℚ] ℚ) (z : SA.SteenrodH ℚ (maps P J) (degree P)),
      A.boundary = ∅ ∧ atlasRealization P J A O e ∧ VA.IsVFCWith A ℚ h O e v ∧
      realizesLift P J A O e v z ∧ pushEquations P J A O e v z c := Iff.rfl

end ImplicitAtlas.Full.WT
end
