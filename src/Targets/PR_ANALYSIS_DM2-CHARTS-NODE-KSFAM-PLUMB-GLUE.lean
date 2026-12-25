import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Glue.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_GLUE :
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace F W] [IsManifold 𝓘(ℂ, F) ω W]
    [Nonempty W]
    (J : Type) [Finite J] (V : J → Type) [∀ j, TopologicalSpace (V j)] [∀ j, T2Space (V j)]
    [∀ j, ChartedSpace F (V j)] [∀ j, IsManifold 𝓘(ℂ, F) ω (V j)] [∀ j, Nonempty (V j)]
    (φ : ∀ j, PartialHomeomorph W (V j)),
    (∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (φ j) (φ j).source) →
    (∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (φ j).symm (φ j).target) →
    Pairwise (fun j k => Disjoint (φ j).source (φ k).source) →
    (∀ j, IsClosed {q : W × V j | q.1 ∈ (φ j).source ∧ φ j q.1 = q.2}) →
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : ChartedSpace F T)
      (_ : IsManifold 𝓘(ℂ, F) ω T) (a : PartialHomeomorph W T)
      (b : ∀ j, PartialHomeomorph (V j) T),
      a.source = univ ∧ (∀ j, (b j).source = univ) ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω a.symm a.target ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (b j) (b j).source ∧
        ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω (b j).symm (b j).target) ∧
      (∀ w j v, a w = b j v ↔ w ∈ (φ j).source ∧ φ j w = v) ∧
      Pairwise (fun j k => Disjoint (b j).target (b k).target) ∧
      a.target ∪ (⋃ j, (b j).target) = univ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbingGlue
