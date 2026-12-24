import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.FiniteCover.Basic
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter


theorem verify_matched_charts_finite :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    (∀ (x : (F.obj b).val.curve.C),
    ∃ (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
      (φ : F.T → ℂ) (φ' : Q.T → ℂ)
      (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
    (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ (φ y) (F.F.proj y) = y)) ∧
    (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
      (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' (φ' y) (Q.F.proj y) = y)) ∧
    ψ 0 b = (F.realise b x).val ∧
    ψ' 0 c = (Q.realise c (e.hom x)).val ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ y : (F.obj b).val.curve.C,
      (F.realise b y).val = ψ z b → (Q.realise c (e.hom y)).val = ψ' z c) ∧
    (∀ k : Fin n, (F.obj b).val.mark k = x →
       (∀ t ∈ V, ψ 0 t = F.F.mark k t) ∧
       (∀ t ∈ V', ψ' 0 t = Q.F.mark k t)) ∧
    (∀ k : Fin n, (F.obj b).val.mark k ≠ x →
       (∀ t ∈ V, F.F.mark k t ∉ W) ∧
       (∀ t ∈ V', Q.F.mark k t ∉ W'))) →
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
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∧
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.finiteMatchedCharts
