import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Atlas
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

/-! The remaining geometric inputs in canonical topologies, before choices of
metrics and atlases. The smooth chart existence is supplied by the recovered
deformation theory and the nodal chart must cover the specified coarse point. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem geometric_reduction
    (hn : ∀ g n, stableRange g n → ∀ B : StableMarked g n, B.val.curve.nodes.Nonempty →
      ∃ P : CurvePatch g n, VersalPatch P ∧ DMcoarsePoint _ B ∈ range P.base)
    (hk : ∀ g n, stableRange g n → @CompactSpace _ (WT.dmTopology g n))
    (ht : ∀ g n, stableRange g n → @T2Space _ (WT.dmTopology g n))
    (hg : ∀ g n, stableRange g n →
      letI := WT.dmTopology g (n+1)
      letI := pointedTopology g n
      IsClosed (contractionGraph g n))
    (hr : ∀ g n ℓ r, stableRange g (n+ℓ) → stableRange g (n+r) →
      ∀ (P : CurvePatch g (n+ℓ)) (Q : CurvePatch g (n+r)), VersalPatch P → VersalPatch Q →
        localRemarking (n := n) (ℓ := ℓ) (r := r) P Q) :
    ImplicitAtlas.Full.DM.CurveFamilies := by
  have hc : ∀ g n, stableRange g n → ∀ x : StableClasses g n,
      ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base := by
    intro g n h x
    obtain ⟨B, rfl⟩ := Quotient.exists_rep x
    rcases Set.eq_empty_or_nonempty B.val.curve.nodes with hs | hs
    · exact Smooth.Basic.exists_versal_smooth g n h B hs
    · exact hn g n h B hs
  obtain ⟨D, hD⟩ := metrics hc hk ht hg
  let A : CurveCharts := fun g n h x => (hc g n h x).choose
  have hA : ∀ g n (h : stableRange g n) x,
      VersalPatch (A g n h x) ∧ x ∈ range (A g n h x).base :=
    fun g n h x => (hc g n h x).choose_spec
  apply reduction.mpr
  refine ⟨D, A, ?_, fun g n ℓ r h k x y =>
    hr g n ℓ r h k _ _ (hA g _ h x).1 (hA g _ k y).1⟩
  intro g n h
  refine ⟨atlas_of_cover _ (hA g n h) (hk _ _ h) (ht _ _ h) (hD _ _ h).1 (hD _ _ h).2, ?_⟩
  have k : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
  unfold lastSectionComparison
  rw [(hD _ _ k).1, (hD _ _ h).2]
  exact last_homeo h (hk _ _ h) (ht _ _ h) (hk _ _ k) (ht _ _ k) (hc _ _ h) (hg _ _ h)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
