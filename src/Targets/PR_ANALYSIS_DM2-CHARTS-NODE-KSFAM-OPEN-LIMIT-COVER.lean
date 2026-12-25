import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Cover

/-!
# Node covers with margin for a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

theorem verify_ksfam_open_limit_cover :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ c : F.T, F.F.proj c = b →
      c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
        (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
        c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
        ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
        ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
        ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
        ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) →
    ∃ D : NodeCover F b,
      (∀ x : F.T, F.F.proj x ∈ D.U →
        (∃ i, x ∈ (D.chart i).source ∧ ‖(D.chart i x).2‖ < 1) ∨
        (∃ j, x ∈ (D.node j).a.source ∧ ‖((D.node j).a x).1‖ < 1 ∧ ‖((D.node j).a x).2.1‖ < 1)) ∧
      (∀ i, ∀ a ∈ D.U, ∀ w ∈ ball (0 : ℂ) 3, (chartAt (BaseModel g n) b a, w) ∈ (D.chart i).target) ∧
      (∀ j, ∀ y ∈ (D.node j).a.source, F.F.proj y ∈ (D.node j).β.source ∧
        (D.node j).β (F.F.proj y) = (((D.node j).a y).1 * ((D.node j).a y).2.1, ((D.node j).a y).2.2)) ∧
      (∀ j, ∀ p : ℂ × ℂ × (Fin (D.node j).k → ℂ), ‖p.1‖ < 3 → ‖p.2.1‖ < 3 → ‖p.2.2‖ < 3 →
        p ∈ (D.node j).a.target) := by
  intro g n hg F b h
  obtain ⟨D⟩ := exists_node_cover g n hg F b h
  exact ⟨D, D.cover, D.mem_target, fun j => (D.node j).base, fun j => (D.node j).mem_target⟩
