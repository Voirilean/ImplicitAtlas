import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Basic

/-!
# Assembly of the nodal KS-family openness limit

Thin assembly module for the card `PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN-LIMIT`.  It restates the
card target verbatim and discharges it by the sink lemma `exists_nonzero_lift_of_tendsto`, proved in
`ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Basic`
(Deligne--Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1).
-/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

/-- Assembly of the card target: if the Kodaira--Spencer map fails to be injective along a
sequence tending to `b`, then `b` carries a nonzero lift of a base vector. -/
theorem verify_ksfam_open_limit :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ c : F.T, F.F.proj c = b →
        c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
          (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
          c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
          ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
          ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) →
      ∀ x : ℕ → F.B, Filter.Tendsto x Filter.atTop (nhds b) → (∀ k, ¬ KSInjective F (x k)) →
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
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.exists_nonzero_lift_of_tendsto
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
