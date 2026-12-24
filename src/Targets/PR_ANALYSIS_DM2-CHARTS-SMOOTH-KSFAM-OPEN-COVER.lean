import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
theorem verify_open_cover_exists_product_cover :
  ∀ (g n : ℕ) (hg : stableRange g n) (F : CurveFamilyData g n) (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B), Nonempty (ProductCover F b) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.exists_product_cover

theorem verify_open_cover_seq_in_cover :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : ProductCover F b) (S : Set F.B),
    S ⊆ D.U → b ∈ closure S → ∃ a : ℕ → F.B, (∀ k, a k ∈ S) ∧ Tendsto a atTop (𝓝 b) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.seq_in_cover
