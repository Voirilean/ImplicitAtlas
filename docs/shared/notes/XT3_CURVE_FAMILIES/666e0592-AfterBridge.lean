import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterTail
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeTransfer
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Rational

/-! Stable replacement through all exceptional points, the full rational case,
and the remaining compactness problem for minimal stable positive-genus types. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem all_special : ∀ g n (h : stableRange g n),
      letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val := by
  intro g n h
  letI := WT.dmTopology g (n+1)
  intro P hp b x hx
  rcases hx with hn|⟨j,rfl⟩
  · exact Bridge.through_node h P hp.1 b x hn
  exact (Tail.through_mark h P hp.1 b j).continuousWithinAt

theorem all_changes : ∀ g n ℓ r, stableRange g (n+ℓ) → stableRange g (n+r) →
      ∀ (P : CurvePatch g (n+ℓ)) (Q : CurvePatch g (n+r)), VersalPatch P → VersalPatch Q →
        ∀ a : LabelLift (n := n) (ℓ := ℓ) (r := r) P Q,
          ∃ U s, Label.sectionOn (n := n) (ℓ := ℓ) (r := r) (P := P) (Q := Q) U s a.order ∧ Label.param a ∈ U ∧ s (Label.param a) = a := by
  intro g n ℓ r h k P Q hp hq a
  exact Label.transfer (Move.change_labels h k P hp.1) hq a

theorem rational_families :
    ∃ (D : CurveMetrics) (A : CurveCharts), ContinuousFibres D ∧
      (∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x)) ∧
      (∀ n (h : stableRange 0 n), atlasComparison D (A 0 n h) ∧ lastSectionComparison D 0 n ∧
        UniversalProjectionStatement 0 n ∧ rigidCurveComparison D 0 n) ∧
      (∀ n r (h : stableRange 0 n) (k : stableRange 0 (n+r)), forgetComparison D A 0 n r h k) ∧
      (∀ n ℓ r (h : stableRange 0 (n+ℓ)) (k : stableRange 0 (n+r)) x y,
        localRemarking (n := n) (ℓ := ℓ) (r := r) (A 0 (n+ℓ) h x) (A 0 (n+r) k y)) :=
  rational_reduction (Shrink.nodal 0) (all_changes 0) (all_special 0)

theorem after_bridge
    (hk : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    ImplicitAtlas.Full.DM.CurveFamilies :=
  after_tail (fun _ _ h P hp b x hx => Bridge.through_node h P hp.1 b x hx) hk

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
