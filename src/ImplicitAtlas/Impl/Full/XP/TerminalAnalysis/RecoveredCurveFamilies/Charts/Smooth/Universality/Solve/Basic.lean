import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Glue.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- Kodaira–Spencer completeness: take a single matched cover, solve its actual Cousin equations, and glue that same solution. -/
theorem classification_of_h1_bound :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    (h1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
      Module.finrank ℂ (diffSpace M 1 0) = g →
      ∀ (s : Fin n → M), Function.Injective s →
      ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
        (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
      ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
        ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
          (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) :=
  by
    intro g n hst F b hnodes hks h1 Q c e
    obtain ⟨m, V, V', W, W', φ, φ', ψ, ψ', hV, hbV, hV', hcV', hW, hW', hcov, hmatch, hmarks⟩ :=
      exists_matched_charts g n hst F b hnodes Q c e
    obtain ⟨U, f, u, hU, hcU, hUV', hfc, hfV, hf, hu, hu1, huc, hu0, hcompat⟩ :=
      exists_cousin_solution g n hst F b hnodes hks h1 Q c e
        m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW' hcov hmatch hmarks
    exact classification_of_cousin_solution g n hst F b hnodes Q c e
      m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW' hcov hmatch hmarks
      U f u hU hcU hUV' hfc hfV hf hu hu1 huc hu0 hcompat

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
