import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Lift
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_lift :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b), KSInjective F b → ∀ x : NodalLinear.Sol D, D.Adm x → D.Hom x →
    ∃ ξ : (F.geom.norm b).surface.carrier → TotalModel g n,
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = x.v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
          (F.F.mark i) b x.v)) ∧
      (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, ∀ z : (F.geom.norm b).surface.carrier,
        ((F.geom.norm b).ν z).val = D.ψ i z' b →
        (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          𝓘(ℂ, TotalModel g n) (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z', b) (-(x.w i z'), x.v)) = ξ z) :=
  fun g n F b D hks x hadm hh => NodalLinear.lift D x hadm hh

theorem verify_lift_base_zero :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b), KSInjective F b → ∀ x : NodalLinear.Sol D, D.Adm x → D.Hom x → x.v = 0 :=
  fun g n F b D hks x hadm hh => NodalLinear.base_zero D hks x hadm hh

end
