import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_ksfam_plumb :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes.Nonempty →
    A.val.curve.numNodes ≤ 3*g+n-3 →
    ∀ p : Fin (3*g+n-3 - A.val.curve.numNodes) → A.val.curve.N, Function.Injective p →
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) →
      (∀ i, p i ∉ A.val.curve.branchPoints) →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val) ∧
      (∀ c : F.T, F.F.proj c = b →
        c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
          (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
          c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
          ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
          ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) ∧
      ∀ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
        ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
          (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
            TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
        (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') →
        (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν z).val (ξ z)) = v) →
        (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
          ξ z = (show TotalModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) →
        ∃ w : Fin (3*g+n-3 - A.val.curve.numNodes) → ℂ, (w = 0 → v = 0) ∧
        ∃ η : A.val.curve.N → ℂ,
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
        (∀ᶠ z in 𝓝 (chartAt ℂ x x),
          η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
        ((x ∈ A.val.curve.branchPoints ∨ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j) →
          h (chartAt ℂ x x) = 0)) ∧
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
          η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
          w i / (z - chartAt ℂ (p i) (p i)) + h z) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbingFamilyWithLiftExtraction
