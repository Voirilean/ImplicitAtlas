import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ZeroLabel
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothReduction

/-! It suffices to classify each ordered list in one freely chosen
holomorphic chart, with no prescribed lift at the centre. -/
noncomputable section
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem variation_reduction
    (hn : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e))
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
    ImplicitAtlas.Full.DM.CurveFamilies := by
  refine smooth_reduction hn ?_ hs hk
  intro g n ℓ r h k P Q hp hq a
  by_cases hs : 0 < ℓ + r
  · exact Label.transfer (hr g n ℓ r hs h k P hp) hq a
  have hl : ℓ = 0 := by omega
  have hr' : r = 0 := by omega
  subst ℓ r
  exact Label.transfer (Label.zero_variation hp.1) hq a

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
