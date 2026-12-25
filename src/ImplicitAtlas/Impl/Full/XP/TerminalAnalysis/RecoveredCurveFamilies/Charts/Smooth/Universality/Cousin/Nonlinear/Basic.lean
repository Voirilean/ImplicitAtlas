import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.CousinDatum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Reduce.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Solve.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- Nonlinear Cousin solving: assembly of `cousin_reduce` (COUSIN-REDUCE) with the abstract
linear-to-nonlinear solver `cousin_solve` (COUSIN-ABSTRACT). The statement is exactly the parent
Cousin conclusion with the extra hypothesis `hlin` (bounded invertibility of the linearised KS + δ operator
on the shrunken discs); `cousin_reduce` consumes `hlin` together with an abstract solver for every
`CousinDatum (BaseModel g n) k`, which `cousin_solve` supplies from `LinearSolvable`. -/
theorem nonlinear_cousin :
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
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
    IsOpen V → b ∈ V → IsOpen V' → c ∈ V' →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
    (hlin : ∀ r : ℝ, 3/4 ≤ r → r < 1 →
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
              v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0)) →
    ∃ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      IsOpen U ∧
      c ∈ U ∧
      U ⊆ V' ∧
      f c = b ∧
      Set.MapsTo f U V ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U ∧
      (∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) ∧
      (∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) ∧
      (∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U,
        ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t)) := by
  intro g n hgn F b hnodes hKS h1 Q c e m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW' hcover hreal hmarks hlin
  exact
    cousin_reduce g n hgn F b hnodes hKS h1 Q c e m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW'
      hcover hreal hmarks hlin fun k D hLin => cousin_solve (BaseModel g n) k D hLin

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
