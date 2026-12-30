import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Ordinary
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothLimits
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sphere
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Geometry
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodalChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

/-! Reduction to limits of smooth curves with distinct marks. The remaining conditions
concern local classification at a node, ordered relabelling, the exceptional
points of stabilization, and compactness of minimally marked types. -/
noncomputable section
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem smooth_reduction
    (hn : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e))
    (hr : ∀ g n ℓ r, stableRange g (n+ℓ) → stableRange g (n+r) →
      ∀ (P : CurvePatch g (n+ℓ)) (Q : CurvePatch g (n+r)), VersalPatch P → VersalPatch Q →
        ∀ a : LabelLift (n := n) (ℓ := ℓ) (r := r) P Q,
          ∃ U s, Label.sectionOn (n := n) (ℓ := ℓ) (r := r) (P := P) (Q := Q) U s a.order ∧ Label.param a ∈ U ∧ s (Label.param a) = a)
    (hs : ∀ g n (h : stableRange g n),
      letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val)
    (hk : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    ImplicitAtlas.Full.DM.CurveFamilies := by
  have hc : ∀ g n, stableRange g n → ∀ x : StableClasses g n,
      ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base := by
    intro g n h x
    obtain ⟨B, rfl⟩ := Quotient.exists_rep x
    rcases Set.eq_empty_or_nonempty B.val.curve.nodes with hB | hB
    · exact Smooth.Basic.exists_versal_smooth g n h B hB
    · exact nodalChart hn g n h B hB
  have ht := fun g n h => Separation.coarse_t2 h (hc g n h)
  have ha : ∀ g n (h : stableRange g n),
      @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm := by
    intro g n h
    have h' : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
    letI := WT.dmTopology g (n+1)
    refine add_continuous h (hc _ _ h) (hc _ _ h') (hr g n 0 1 h h') ?_
    intro P hp b x _
    have hcont : Continuous ((forgetLast h).symm ∘ P.total) := by
      refine continuous_of_within_dense (coarse_closed_neighbourhood h' (hc _ _ h'))
        (dense_ordinary h P hp.1) ?_
      intro z
      obtain ⟨u,y,rfl⟩ := total_rep P z
      by_cases hy : y ∈ (P.obj u).val.curve.nodes ∪ range (P.obj u).val.mark
      · exact hs g n h P hp u y hy
      exact (Label.add_regular h (forgetLast h) (forgetLast_apply h) (hc _ _ h')
        (fun Q hq => hr g n 0 1 h h' P Q hp hq) u y
        (fun hn => hy (.inl hn)) (fun hm => hy (.inr hm))).continuousWithinAt
    exact hcont.continuousAt
  have hmin : ∀ g n, stableRange g n → (n = 0 ∨ 2*g+n = 3) → @CompactSpace _ (WT.dmTopology g n) := by
    intro g n h hp
    by_cases h0 : g = 0
    · subst g
      have hn3 : n = 3 := by unfold stableRange at h; omega
      subst n
      exact compact_sphere
    exact compact_of_smooth_limits h (hc _ _ h) (hk g n h (by omega))
  refine geometric_reduction (nodalChart hn)
    (fun g => compact_induction (hc g) (hmin g) (ha g)) ht ?_ ?_
  · intro g n h
    have h' : stableRange g (n+1) := by unfold stableRange at h ⊢; omega
    exact graph_of_add h (ht g _ h') (ha _ _ h)
  · intro g n ℓ r h k P Q hp hq
    exact Label.descend (hr g n ℓ r h k P Q hp hq)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
