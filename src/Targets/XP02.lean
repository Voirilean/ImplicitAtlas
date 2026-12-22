import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.SectionComparison
import ImplicitAtlas.Specs.Full.XP.GeneralComparison
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge

noncomputable section
namespace ImplicitAtlas.Full.XP

open Bundle
open scoped Manifold ContDiff

example : comparePerturbations ↔ (
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), VFC.orientedPair oB oE →
    ∀ (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n),
      (∃ z, isSectionLift oB oE s d hd z) ∧
      ∀ z, isSectionLift oB oE s d hd z → SA.SectionAgreement oB oE s d z) := Iff.rfl

end ImplicitAtlas.Full.XP
end
