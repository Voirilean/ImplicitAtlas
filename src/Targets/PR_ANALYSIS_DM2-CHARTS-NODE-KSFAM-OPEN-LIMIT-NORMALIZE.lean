import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Normalize

/-!
# Normalisation of lifts over a sequence of fibres tending to a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

theorem verify_ksfam_open_limit_normalize :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (D : NodeCover F b)
    (a : ℕ → F.B), (∀ k, a k ∈ D.U) → Tendsto a atTop (𝓝 b) →
    (∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ) →
    ∃ (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k)),
      0 < M ∧ ∀ k, IsLift F (a k) (v k) (ξ k) ∧
      NodeCover.Bound D (a k) (ξ k) M ∧ NodeCover.UnitWitness D (a k) (ξ k) :=
  normalize_lifts
