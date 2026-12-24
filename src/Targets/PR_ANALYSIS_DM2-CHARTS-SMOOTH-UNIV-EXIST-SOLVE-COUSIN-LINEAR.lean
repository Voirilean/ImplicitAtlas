import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Linear.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

theorem verify_univ_cousin_linear :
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
    ∀ (m : ℕ) (V : Set F.B) (W : Fin m → Set F.T) (φ : Fin m → F.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T),
    IsOpen V → b ∈ V →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
      ∀ j, j ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j) →
    ∀ r : ℝ, 3/4 ≤ r → r < 1 →
        let O : Fin m → Fin m → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i z b}
        let G : Fin m → Fin m → ℂ → ℂ := fun i j z => φ j (ψ i z b)
        let KS : Fin m → Fin m → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
            deriv (G i j) z
        let δ : (Fin m → ℂ → ℂ) → Fin m → Fin m → ℂ → ℂ := fun w i j z =>
          w j (G i j z) / deriv (G i j) z - w i z
        let VF : (Fin m → ℂ → ℂ) → Prop := fun w =>
          (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
          (∀ i, (∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t) → w i 0 = 0)
        ∃ C : ℝ, 0 < C ∧
          (∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ),
            (∀ i j, DifferentiableOn ℂ (θ i j) (O i j)) →
            (∀ i j, ∀ z ∈ O i j, ‖θ i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ O i j, z ∈ O i k →
              θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
            ∃ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w ∧ ‖v‖ ≤ C * M ∧
              (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
              ∀ i j, ∀ z ∈ O i j, θ i j z = KS i j v z + δ w i j z) ∧
          (∀ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w →
            (∀ i j, ∀ z ∈ O i j, KS i j v z + δ w i j z = 0) →
            v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.linear_cousin
