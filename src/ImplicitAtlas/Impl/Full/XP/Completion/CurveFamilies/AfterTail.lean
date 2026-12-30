import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailContinuity

/-! Only node replacement and minimal-mark compactness remain. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem after_tail
    (hs : ∀ g n (h : stableRange g n),
      letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val)
    (hk : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    ImplicitAtlas.Full.DM.CurveFamilies := by
  refine after_marks ?_ hk
  intro g n h
  letI := WT.dmTopology g (n+1)
  intro P hp b x hx
  rcases hx with hn|⟨j,rfl⟩
  · exact hs g n h P hp b x hn
  exact (Tail.through_mark h P hp.1 b j).continuousWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
