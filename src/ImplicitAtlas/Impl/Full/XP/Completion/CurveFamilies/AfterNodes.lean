import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Nodal
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.VariationReduction

/-! The remaining obligations after proving the nodal classification theorem. -/
noncomputable section
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem versal_cover (g n : ℕ) (h : stableRange g n) (x : StableClasses g n) :
    ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base := by
  obtain ⟨B,rfl⟩ := Quotient.exists_rep x
  rcases Set.eq_empty_or_nonempty B.val.curve.nodes with hB | hB
  · exact Smooth.Basic.exists_versal_smooth g n h B hB
  exact nodalChart Shrink.nodal g n h B hB

theorem versal_charts :
    ∃ A : CurveCharts, ∀ g n (h : stableRange g n) x,
      VersalPatch (A g n h x) ∧ x ∈ range (A g n h x).base := by
  choose A ha using versal_cover
  exact ⟨A,ha⟩

theorem separated_all (g n : ℕ) (h : stableRange g n) :
    @T2Space _ (WT.dmTopology g n) ∧ @T2Space _ (pointedTopology g n) := by
  have ht := Separation.coarse_t2 h (versal_cover g n h)
  exact ⟨ht,pointed_t2 ht (versal_cover g n h)⟩

theorem after_nodes
    (hr : ∀ g n ℓ r, 0 < ℓ+r → stableRange g (n+ℓ) → stableRange g (n+r) →
      ∀ P : CurvePatch g (n+ℓ), VersalPatch P → Label.variation (n := n) (ℓ := ℓ) P r)
    (hs : ∀ g n (h : stableRange g n),
      letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val)
    (hk : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    ImplicitAtlas.Full.DM.CurveFamilies :=
  variation_reduction Shrink.nodal hr hs hk

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
