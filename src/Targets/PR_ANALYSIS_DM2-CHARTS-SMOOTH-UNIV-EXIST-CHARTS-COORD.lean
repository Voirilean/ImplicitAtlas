import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.CentralCoordinates.Basic
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter


theorem verify_matched_charts_coord :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (x : (F.obj b).val.curve.C)
      (r r' : ℝ) (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
      (φ : F.T → ℂ) (φ' : Q.T → ℂ)
      (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
      0 < r → 0 < r' →
      (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y)) →
      (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) r' ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r', ∀ t ∈ V',
        ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
      (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) r' ∧ ψ' (φ' y) (Q.F.proj y) = y)) →
      ψ 0 b = (F.realise b x).val →
      ψ' 0 c = (Q.realise c (e.hom x)).val →
      ∃ h : PartialHomeomorph ℂ ℂ, 0 ∈ h.source ∧ h 0 = 0 ∧
        h.source ⊆ Metric.ball (0 : ℂ) r ∧ h.target ⊆ Metric.ball (0 : ℂ) r' ∧
        ContDiffOn ℂ ω h h.source ∧ ContDiffOn ℂ ω h.symm h.target ∧
        ∀ z ∈ h.source, ∀ y : (F.obj b).val.curve.C,
          (F.realise b y).val = ψ z b →
          (Q.realise c (e.hom y)).val = ψ' (h z) c :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.centralCoordinateChange
