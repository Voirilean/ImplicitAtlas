import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Count
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_univ_exist_h1_asm :
    ∀ (g' n' : ℕ), stableRange g' n' → ∀ (A : StableMarked g' n'),
    A.val.curve.numNodes ≤ 3 * g' + n' - 3 →
    ∀ (s : Fin (n' + 2 * A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
        (∀ x, ∃ i, x ∈ U i) →
        let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
          (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
              ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
            (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
        ∃ κ : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ι → ι → A.val.curve.N → ℂ,
          (∀ a, Cocycle (κ a)) ∧
          ∀ θ, Cocycle θ →
            ∃ (t : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ℂ)
              (w : ι → A.val.curve.N → ℂ),
              (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
              ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.nodal_h1_bound
