import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothReduction
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Partial
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Fixed

/-! The rational case uses no positive-genus compactness or
positive-genus nodal classification. The global choices still provide
actual holomorphic patches and fibrewise continuity at all indices. -/
noncomputable section
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem rational_reduction
    (hn : ∀ n, stableRange 0 n → ∀ (F : CurveFamilyData 0 n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
      ∀ (Q : CurveFamilyData 0 n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e))
    (hr : ∀ n ℓ r, stableRange 0 (n+ℓ) → stableRange 0 (n+r) →
      ∀ (P : CurvePatch 0 (n+ℓ)) (Q : CurvePatch 0 (n+r)), VersalPatch P → VersalPatch Q →
        ∀ a : LabelLift (n := n) (ℓ := ℓ) (r := r) P Q,
          ∃ U s, Label.sectionOn (n := n) (ℓ := ℓ) (r := r) (P := P) (Q := Q) U s a.order ∧
            Label.param a ∈ U ∧ s (Label.param a) = a)
    (hs : ∀ n (h : stableRange 0 n),
      letI := WT.dmTopology 0 (n+1)
      ∀ P : CurvePatch 0 n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val) :
    ∃ (D : CurveMetrics) (A : CurveCharts), ContinuousFibres D ∧
      (∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x)) ∧
      (∀ n (h : stableRange 0 n), atlasComparison D (A 0 n h) ∧ lastSectionComparison D 0 n ∧
        UniversalProjectionStatement 0 n ∧ rigidCurveComparison D 0 n) ∧
      (∀ n r (h : stableRange 0 n) (k : stableRange 0 (n+r)), forgetComparison D A 0 n r h k) ∧
      (∀ n ℓ r (h : stableRange 0 (n+ℓ)) (k : stableRange 0 (n+r)) x y,
        localRemarking (n := n) (ℓ := ℓ) (r := r) (A 0 (n+ℓ) h x) (A 0 (n+r) k y)) := by
  have hc := fun n h => Fixed.cover h (hn n h)
  have ht := fun n h => Separation.coarse_t2 h (hc n h)
  have ha : ∀ n (h : stableRange 0 n),
      @Continuous _ _ (pointedTopology 0 n) (WT.dmTopology 0 (n+1)) (forgetLast h).symm := by
    intro n h
    have h' : stableRange 0 (n+1) := by unfold stableRange at h ⊢; omega
    letI := WT.dmTopology 0 (n+1)
    refine add_continuous h (hc _ h) (hc _ h') (hr n 0 1 h h') ?_
    intro P hp b x _
    have hcont : Continuous ((forgetLast h).symm ∘ P.total) := by
      refine continuous_of_within_dense (coarse_closed_neighbourhood h' (hc _ h'))
        (dense_ordinary h P hp.1) ?_
      intro z
      obtain ⟨u,y,rfl⟩ := total_rep P z
      by_cases hy : y ∈ (P.obj u).val.curve.nodes ∪ range (P.obj u).val.mark
      · exact hs n h P hp u y hy
      exact (Label.add_regular h (forgetLast h) (forgetLast_apply h) (hc _ h')
        (fun Q hq => hr n 0 1 h h' P Q hp hq) u y
        (fun hn => hy (.inl hn)) (fun hm => hy (.inr hm))).continuousWithinAt
    exact hcont.continuousAt
  have hk := compact_induction hc (by
    intro n h hmin
    have he : n = 3 := by unfold stableRange at h; omega
    subst n
    exact compact_sphere) ha
  obtain ⟨D,A,hf,hh,hA⟩ := choose_partial (fun g => g = 0)
    (by rintro _ rfl; exact hc) (by rintro _ rfl; exact hk) (by rintro _ rfl; exact ht)
    (by
      rintro _ rfl n h
      have h' : stableRange 0 (n+1) := by unfold stableRange at h ⊢; omega
      exact graph_of_add h (ht _ h') (ha n h))
  have hr' : ∀ n ℓ r (h : stableRange 0 (n+ℓ)) (k : stableRange 0 (n+r)) x y,
      localRemarking (n := n) (ℓ := ℓ) (r := r) (A 0 (n+ℓ) h x) (A 0 (n+r) k y) := by
    intro n ℓ r h k x y
    exact Label.descend (hr n ℓ r h k _ _ ((hA 0 rfl _ h).1 x) ((hA 0 rfl _ k).1 y))
  refine ⟨D,A,hf,hh,?_,?_,hr'⟩
  · intro n h
    refine ⟨(hA 0 rfl n h).2.1,(hA 0 rfl n h).2.2,universalSet 0 n,?_⟩
    exact rigid (D := D) (A := A) h (fun k hk => (hA 0 rfl k hk).2.1)
      (fun k hk => (hA 0 rfl k hk).2.2) (fun r k => hr' n r 0 k h)
  · intro n r h k
    exact forget (D := D) (A := A) (fun l hl => (hA 0 rfl l hl).2.1)
      (fun l hl => (hA 0 rfl l hl).2.2) h k
      (reorder_cont (D := D) (A := A) k (hA 0 rfl _ k).2.1 (hr' n r r k k))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
