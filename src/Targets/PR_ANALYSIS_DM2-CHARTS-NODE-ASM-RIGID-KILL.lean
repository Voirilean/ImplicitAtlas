import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_node_asm_rigid_kill :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ ξ : (F.geom.norm b).surface.carrier → TotalModel g n,
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') →
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = 0) →
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b → ξ z = 0) →
      ∀ z, ξ z = 0 :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic.vertical_field_zero_nodal
