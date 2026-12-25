import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.NodeLift
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_node_lift {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b) :
    (∀ j (y : F.T), y ∈ D.O j → F.F.proj y = b →
      ∀ h : TotalModel g n,
        (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = 0 →
        (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = 0 →
        (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) = 0 → h = 0) ∧
    (∀ (v : BaseModel g n) (u uy : Fin D.δ → ℂ → ℂ), D.VFB u → D.VFB uy → (∀ j, D.dτ v j = 0) →
      ∀ j, ∃ ξ : F.T → TotalModel g n,
        ContMDiffOn 𝓘(ℂ, TotalModel g n) (𝓘(ℂ, TotalModel g n)).tangent ω
          (fun y => (⟨y,ξ y⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T))
          (D.O j ∩ F.F.proj ⁻¹' {b}) ∧
        ∀ y ∈ D.O j, F.F.proj y = b →
          (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y (ξ y)) = v ∧
          (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y (ξ y)) = -(u j (D.X j y)) ∧
          (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y (ξ y)) = -(uy j (D.Y j y))) :=
  node_lift_facts D
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
