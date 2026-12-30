import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Basic

/-! Compatible Deligne–Mumford metrics and holomorphic charts for the
universal curve (Pardon, Definition 9.1.1 and (B.1.3)). -/

open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic

/-- The bounded-cover argument works for every stable type, including the
minimally marked ones. -/
private theorem compactDM (g n : ℕ) (h : stableRange g n) :
    @CompactSpace _ (WT.dmTopology g n) :=
  compact_of_smooth_limits h (versal_cover g n h)
    (Covers.smooth_limits h fun r _ d _ hr _ =>
      Covers.all_records hr (Covers.prove_record h r d))

/-- Adding a point also extends continuously at nodes and existing markings.
There the limits on the dense ordinary locus determine continuity. -/
private theorem continuousAdd (g n : ℕ) (h : stableRange g n) :
    @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm := by
  have k : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
  letI := WT.dmTopology g (n+1)
  refine add_continuous h (versal_cover g n h) (versal_cover g _ k)
    (all_changes g n 0 1 h k) ?_
  intro P hp b x _
  have hc : Continuous ((forgetLast h).symm ∘ P.total) := by
    refine continuous_of_within_dense (coarse_closed_neighbourhood k (versal_cover g _ k))
      (dense_ordinary h P hp.1) ?_
    intro z
    obtain ⟨u,y,rfl⟩ := total_rep P z
    by_cases hy : y ∈ (P.obj u).val.curve.nodes ∪ range (P.obj u).val.mark
    · exact all_special g n h P hp u y hy
    exact (Label.add_regular h (forgetLast h) (forgetLast_apply h) (versal_cover g _ k)
      (fun Q hQ => all_changes g n 0 1 h k P Q hp hQ) u y
      (fun hn => hy (.inl hn)) (fun hm => hy (.inr hm))).continuousWithinAt
  exact hc.continuousAt

/-- One choice of metrics and holomorphic charts witnesses all comparisons
simultaneously, with continuous maps from the actual fibres. -/
theorem proved :
    ∃ D : DM.CurveMetrics,
      (∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
        (∀ x, CurvePatchHolomorphic (A g k h x)) ∧
        DM.atlasComparison D (A g k h) ∧
        DM.lastSectionComparison D g k ∧
        DM.rigidCurveComparison D g k) ∧
      ContinuousFibres D := by
  obtain ⟨D,A,hf,hh,hA⟩ := choose_partial (fun _ => True)
    (fun g _ => versal_cover g) (fun g _ => compactDM g)
    (fun g _ n h => (separated_all g n h).1)
    (by
      intro g _ n h
      have k : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
      exact graph_of_add h (separated_all g _ k).1 (continuousAdd g n h))
  refine ⟨D, ⟨A, ?_⟩, hf⟩
  intro g n h
  have ha := hA g trivial
  refine ⟨hh g n h, (ha n h).2.1, (ha n h).2.2, ?_⟩
  refine rigid (D := D) (A := A) h (fun k hk => (ha k hk).2.1)
    (fun k hk => (ha k hk).2.2) ?_
  intro r k x y
  exact Label.descend (all_changes g n r 0 k h _ _ ((ha _ k).1 x) ((ha n h).1 y))

end ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic
