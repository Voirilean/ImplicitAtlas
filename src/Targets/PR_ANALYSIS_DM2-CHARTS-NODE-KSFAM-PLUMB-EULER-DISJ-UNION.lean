import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion

noncomputable section
open scoped Manifold ContDiff Topology

/-- **PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ-UNION** · 有限不交开覆盖的秩可加性与同胚有限维传递（Hatcher, Algebraic Topology §2.2；Pardon 附录 plumbing）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_DISJ_UNION : (∀ {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] (V : ι → Set X), (∀ i, IsOpen (V i)) →
    Pairwise (fun i j => Disjoint (V i) (V j)) → ∀ (n : ℕ), (∀ i, FiniteDimensional ℚ (VFC.HQ n (V i))) →
    FiniteDimensional ℚ (VFC.HQ n ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ n ↥(⋃ i, V i)) = ∑ i, Module.finrank ℚ (VFC.HQ n (V i))) ∧
    (∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : Homeomorph A B) (n : ℕ),
    FiniteDimensional ℚ (VFC.HQ n A) → FiniteDimensional ℚ (VFC.HQ n B)) :=
  ⟨disjoint_union_finrank, homeo_finiteDimensional⟩