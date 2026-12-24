import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Extraction.Basic

/-!
# The Schiffer family together with principal-part extraction

The concrete family of `existsSchifferAtlas` supports, for every vertical lift of a base tangent
vector, the extraction of a tangent field on the central normalization with prescribed simple poles.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

theorem schifferFamilyWithLiftExtraction :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∀ p : Fin (3*g+n-3) → A.val.curve.N, Function.Injective p →
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) ∧
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val) ∧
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
        ∃ η : A.val.curve.N → ℂ,
          (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ,
      AnalyticAt ℂ h (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x),
        η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
      ((∃ j : Fin n, A.val.curve.ν x = A.val.mark j) → h (chartAt ℂ x x) = 0)) ∧
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
        η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
        v i / (z - chartAt ℂ (p i) (p i)) + h z) := by
  intro g n hg A hA p hp hmark
  obtain ⟨F, b, e, hsmooth, ⟨S⟩⟩ := existsSchifferAtlas g n hg A hA p hp hmark
  exact ⟨F, b, hsmooth, ⟨e⟩, fun v ξ h1 h2 h3 h4 =>
    extractSchifferLift g n A p F b e S v ξ h1 h2 h3 h4⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

end
