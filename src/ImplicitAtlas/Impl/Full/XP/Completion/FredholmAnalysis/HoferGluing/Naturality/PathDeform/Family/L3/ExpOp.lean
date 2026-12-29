import Mathlib

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def opExp (A : X →L[ℝ] X) : X →L[ℝ] X := NormedSpace.exp ℝ A

theorem opExp_hasSum [CompleteSpace X] (A : X →L[ℝ] X) :
    HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹) • A ^ j) (opExp A) := by
  simpa only [NormedSpace.expSeries_apply_eq', opExp] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A

theorem continuous_opExp [CompleteSpace X] (A : X →L[ℝ] X) :
    Continuous fun a : ℝ => opExp (a • A) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
