import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_univ_exist_charts :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (K : Set (F.obj b).val.curve.C), IsCompact K →
      (∀ x ∈ K, x ∉ (F.obj b).val.curve.nodes) →
      ∃ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
        (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
        (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
        IsOpen V ∧ b ∈ V ∧ IsOpen V' ∧ c ∈ V' ∧
        (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
          ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
        (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) ∧
        (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
          ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
            (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
            ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
          (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
        (∀ x ∈ K, ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = (F.realise b x).val) ∧
        (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
          (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
        (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
          (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
          ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.exists_matched_charts_nodal
