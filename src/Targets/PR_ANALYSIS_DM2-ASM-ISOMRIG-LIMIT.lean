import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Limit.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_asm_isomrig_limit :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
    (∀ V : Set F.B, IsOpen V → b ∈ V → ∀ W : Set (F.T × F.T), IsOpen W →
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) →
      ∃ a ∈ V, ∃ c ∈ V, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) ∧
        ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val)) →
    ∃ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) ∧
      (v ≠ 0 ∨ ∃ z, ξ z ≠ 0) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Limit.Basic.isom_rigid_limit
