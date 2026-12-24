import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Normalize

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
theorem verify_open_normalize_normalize_lifts :
  ∀ (g n : ℕ) (hg : stableRange g n) (F : CurveFamilyData g n) (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B) (D : ProductCover F b)
    (a : ℕ → F.B), (∀ k, a k ∈ D.U) → Tendsto a atTop (𝓝 b) →
    (∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ) →
    ∃ (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k)),
      0 < M ∧ ∀ k, IsLift F (a k) (v k) (ξ k) ∧ Bound D (a k) (ξ k) M ∧ UnitWitness D (a k) (ξ k) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.normalize_lifts
