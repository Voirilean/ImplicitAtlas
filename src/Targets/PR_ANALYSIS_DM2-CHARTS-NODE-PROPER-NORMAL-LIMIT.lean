import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_proper_normal_limit :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
      (∀ U : F.T → Set F.T, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
        ∃ r > (0 : ℝ), ∀ᶠ k in atTop, ∀ j, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
          ∃ z : F.T, F.F.proj z = b ∧ ∀ w ∈ ball a₀ r, ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) →
              (F.realise (c k) ((e k).hom x)).val ∈ U z) →
      ∃ (φ : ℕ → ℕ) (h : Fin m → ℂ → F.T), StrictMono φ ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (h j) (ball (0 : ℂ) 2)) ∧
        (∀ j, ∀ w ∈ ball (0 : ℂ) 2, F.F.proj (h j w) = b) ∧
        (∀ j (w : ℕ → ℂ) (w₀ : ℂ), w₀ ∈ ball (0 : ℂ) 2 → Tendsto w atTop (𝓝 w₀) →
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            (∀ᶠ k in atTop, (F.realise (a (φ k)) (x k)).val = Ψ j (w k) (a (φ k))) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val)
              atTop (𝓝 (h j w₀))) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit.normal_limit_of_equicontinuity
