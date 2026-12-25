import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Lift
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_global_lift {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
    (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) :
    (∃ ξ : F.T → TotalModel g n,
      ContMDiffOn 𝓘(ℂ, TotalModel g n) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun y => (⟨y,ξ y⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) (F.F.proj ⁻¹' {b}) ∧
      (∀ y, F.F.proj y = b →
        (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y (ξ y)) = x.v) ∧
      (∀ i z, z ∈ Metric.ball (0 : ℂ) D.r → ξ (D.ψ i z b) =
        (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
          (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z,b) (-(x.w i z),x.v))) ∧
      (∀ j y, y ∈ D.O j → F.F.proj y = b → D.LiftEq j x.v x.u x.uy y (ξ y)) ∧
      (∀ k : Fin n, ξ (F.F.mark k b) = (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark k) b x.v)) ∧
      (ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z : (F.geom.norm b).surface.carrier =>
          (⟨((F.geom.norm b).ν z).val, ξ ((F.geom.norm b).ν z).val⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)))) ∧
    (KSInjective F b → x.v = 0) :=
  global_lift_facts D x hadm hh
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
