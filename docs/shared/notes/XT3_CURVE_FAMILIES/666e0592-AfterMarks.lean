import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterNodes
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChangeLabels

/-! Two remaining inputs after proving ordinary remarking. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem after_marks
    (hs : ∀ g n (h : stableRange g n),
      letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val)
    (hk : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    ImplicitAtlas.Full.DM.CurveFamilies :=
  after_nodes (fun _ _ _ _ _ hg hr P hp => Move.change_labels hg hr P hp.1) hs hk

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
