import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPairBuild

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {D : Decoration C d} {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

def cap_record {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    (f : PartialHomeomorph M T) (g : LiftedSite C D → PartialHomeomorph ℂ T)
    (U : Set M) (a : Site C → Fin d → ℂ → M) : Prop :=
  f.source = U ∧
  ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
  ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target ∧
  (∀ k, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g k) (g k).source ∧
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g k).symm (g k).target) ∧
  (∀ x ∈ U, ∀ k z,
    z ∈ cap (exponent C D k) (limitRadius C k.1) → (f x = g k z ↔
      z ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) ∧ a k.1 k.2.val z = x)) ∧
  f.target ∪ (⋃ j, (g j).target) = univ

theorem transport_caps {T : Type} [TopologicalSpace T] [A : ChartedSpace ℂ T]
    {f : PartialHomeomorph M T} {g : LiftedSite C D → PartialHomeomorph ℂ T}
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    (h : cap_record C f g U a)
    (B : ChartedSpace ℂ T) (ht : Rechart.transport A B) :
    letI := B
    cap_record C f g U a := by
  obtain ⟨hfs,hf,hi,hg,hfg,hcov⟩ := h
  have h1 := ht M f hf hi
  exact ⟨hfs,h1.1,h1.2,fun k => ht ℂ (g k) (hg k).1 (hg k).2,hfg,hcov⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
