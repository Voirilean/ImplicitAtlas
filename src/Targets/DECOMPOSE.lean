import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Decompose
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_decompose :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b), stableRange g n →
    (∀ (g' n' : ℕ), stableRange g' n' → ∀ (A : StableMarked g' n'),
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
                ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∃ K : Fin (3 * g + n - 3 - D.δ) → NodalLinear.Dat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : NodalLinear.Dat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : NodalLinear.Sol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j, z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j, z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z') :=
  fun g n F b D hst hdec => NodalLinear.decompose D hst hdec

end
