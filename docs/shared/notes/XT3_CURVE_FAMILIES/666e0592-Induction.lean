import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AddRegular
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separated

/-! Pardon 9.1.1. Reduction of coarse compactness to minimal stable
types. In the inductive step, adding a smooth unmarked point is controlled
by ordinary ordered sections. Exceptional points require stable replacement. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ}

def forgetLast (h : stableRange g n) : StableClasses g (n+1) ≃ PointedClasses g n :=
  (universalSet g n h).choose

theorem forgetLast_apply (h : stableRange g n) (B : StableMarked g (n+1))
    (t : Stabilization (n := n) (r := 1) B.val) :
    forgetLast h (DMcoarsePoint _ B) = Quotient.mk _ (lastImage B t) :=
  (((universalSet g n h).choose_spec B).2 t).1

theorem add_continuous (h : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hc' : ∀ x : StableClasses g (n+1),
      ∃ Q : CurvePatch g (n+1), VersalPatch Q ∧ x ∈ range Q.base)
    (hr : ∀ (P : CurvePatch g n) (Q : CurvePatch g (n+1)), VersalPatch P → VersalPatch Q →
      ∀ a : LabelLift (n := n) (ℓ := 0) (r := 1) P Q,
        ∃ U s, Label.sectionOn (n := n) (ℓ := 0) (r := 1) (P := P) (Q := Q) U s a.order ∧ Label.param a ∈ U ∧ s (Label.param a) = a)
    (hs : letI := WT.dmTopology g (n+1)
      ∀ P : CurvePatch g n, VersalPatch P → ∀ (b : P.B) (x : (P.obj b).val.curve.C),
        x ∈ (P.obj b).val.curve.nodes ∪ range (P.obj b).val.mark →
        ContinuousAt ((forgetLast h).symm ∘ P.total) (P.realise b x).val) :
    @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  refine continuous_iff_continuousAt.mpr fun y V hV => ?_
  obtain ⟨P,hp,b,hb⟩ := hc (UniversalCurve.coarseProjQuot _ y)
  obtain ⟨z,_,rfl⟩ := paired_lift P b hb
  obtain ⟨a,x,rfl⟩ := total_rep P z
  have ht : ContinuousAt ((forgetLast h).symm ∘ P.total) (P.realise a x).val := by
    by_cases hx : x ∈ (P.obj a).val.curve.nodes ∪ range (P.obj a).val.mark
    · exact hs P hp a x hx
    exact Label.add_regular h (forgetLast h) (forgetLast_apply h) hc'
      (fun Q hq => hr P Q hp hq) a x (fun hn => hx (.inl hn)) (fun hm => hx (.inr hm))
  have hu : ((forgetLast h).symm ∘ P.total) ⁻¹' V ∈ 𝓝 (P.realise a x).val := ht hV
  change (forgetLast h).symm ⁻¹' V ∈ 𝓝 (P.total (P.realise a x).val)
  exact mem_of_superset ((total_open P hp).image_mem_nhds hu)
    (by rintro _ ⟨w,hw,rfl⟩; exact hw)

theorem graph_of_add (h : stableRange g n)
    (ht : @T2Space _ (WT.dmTopology g (n+1)))
    (ha : @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm) :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    IsClosed (contractionGraph g n) := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  haveI := ht
  have he : contractionGraph g n =
      {z : StableClasses g (n+1) × PointedClasses g n | z.1 = (forgetLast h).symm z.2} := by
    ext ⟨x,y⟩
    change _ ↔ x = (forgetLast h).symm y
    rw [← Equiv.apply_eq_iff_eq_symm_apply]
    constructor
    · rintro ⟨B,t,hx,hy⟩
      exact (congrArg (forgetLast h) hx.symm).trans ((forgetLast_apply h B t).trans hy)
    · intro hy
      obtain ⟨B,rfl⟩ := Quotient.exists_rep x
      obtain ⟨t⟩ := stabilization h 1 B.val
      exact ⟨B,t,rfl,(forgetLast_apply h B t).symm.trans hy⟩
  rw [he]
  exact isClosed_eq continuous_fst (ha.comp continuous_snd)

theorem compact_step (h : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hk : @CompactSpace _ (WT.dmTopology g n))
    (ha : @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm) :
    @CompactSpace _ (WT.dmTopology g (n+1)) := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  haveI := pointed_compact hk hc
  have hi := isCompact_univ.image ha
  rw [Set.image_univ, (forgetLast h).symm.surjective.range_eq] at hi
  exact ⟨hi⟩

theorem compact_induction
    (hc : ∀ k, stableRange g k → ∀ x : StableClasses g k,
      ∃ P : CurvePatch g k, VersalPatch P ∧ x ∈ range P.base)
    (hk : ∀ k, stableRange g k → (k = 0 ∨ 2*g+k = 3) → @CompactSpace _ (WT.dmTopology g k))
    (ha : ∀ k (h : stableRange g k),
      @Continuous _ _ (pointedTopology g k) (WT.dmTopology g (k+1)) (forgetLast h).symm) :
    ∀ k, stableRange g k → @CompactSpace _ (WT.dmTopology g k) := by
  intro k h
  induction k with
  | zero => exact hk 0 h (.inl rfl)
  | succ k ih =>
    by_cases hs : stableRange g k
    · exact compact_step hs (hc k hs) (ih hs) (ha k hs)
    exact hk _ h (.inr (by unfold stableRange at hs h; omega))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
