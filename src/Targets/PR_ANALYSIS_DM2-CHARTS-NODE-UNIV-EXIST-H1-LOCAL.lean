import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.VectorCohomology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Local

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_univ_exist_h1_local :
  ∀ (g n : ℕ) (A : StableMarked g n)
      (s : Fin (n+2*A.val.curve.numNodes) → A.val.curve.N),
      Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ (K : ConnectedComponents A.val.curve.N),
        stableRange (A.val.curve.componentGenus K) (specialOn A.val K).ncard →
      ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
        (∀ x, ∃ i, x ∈ U i) →
      let m := 3*A.val.curve.componentGenus K+(specialOn A.val K).ncard-3
      let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
          (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
              ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
            (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
        ∃ κ : Fin m → ι → ι → A.val.curve.N → ℂ,
          (∀ a, Cocycle (κ a)) ∧
          (∀ a i j x, ConnectedComponents.mk x ≠ K → κ a i j x = 0) ∧
          ∀ θ, Cocycle θ →
            ∃ (t : Fin m → ℂ) (w : ι → A.val.curve.N → ℂ),
              (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
              (∀ i x, ConnectedComponents.mk x ≠ K → w i x = 0) ∧
              ∀ i j, ∀ x ∈ U i ∩ U j, ConnectedComponents.mk x = K →
                θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.nodal_h1_on_component
