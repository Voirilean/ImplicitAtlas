import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint

/-!
# Re-marking a point away from the collapsed branch (Pardon, Def. 9.1.1)

Let `B` be a stable `(g, k+1)`-curve whose stabilization after forgetting the last mark
collapses the branch carrying that mark.  Marking instead a point `w` away from that branch
gives a `(g, k+1)`-curve whose stabilization after forgetting nothing further is obtained by
the same elementary collapse: the result is the stabilization of `B` with the image of `w`
added as a last mark.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint (addMark)

/-- Contractions are quotient maps. -/
theorem contraction_isQuotientMap {g n : ℕ} {A B : MarkedCurve g n}
    {p : A.curve.C → B.curve.C} (h : Contraction A B p) : Topology.IsQuotientMap p := by
  induction h with
  | iso e => exact e.toHomeomorph.isQuotientMap
  | step hp _ ih => exact ih.comp hp.1

/-- A connected component of a complex curve is infinite. -/
theorem infinite_connectedComponent (N : Type) [TopologicalSpace N] [ChartedSpace ℂ N]
    (x : N) : (connectedComponent x).Infinite := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ N
  have hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have h1 : IsOpen (chartAt ℂ x '' ((chartAt ℂ x).source ∩ connectedComponent x)) :=
    (chartAt ℂ x).isOpen_image_of_subset_source ((chartAt ℂ x).open_source.inter hopen)
      Set.inter_subset_left
  have h2 : chartAt ℂ x x ∈ chartAt ℂ x '' ((chartAt ℂ x).source ∩ connectedComponent x) :=
    ⟨x, ⟨mem_chart_source ℂ x, mem_connectedComponent⟩, rfl⟩
  have h3 := infinite_of_mem_nhds (chartAt ℂ x x) (h1.mem_nhds h2)
  exact (h3.of_image _).mono Set.inter_subset_right

/-- A contraction which collapses the branch of the forgotten mark cannot start at a stable
curve. -/
theorem not_stable_of_collapse {g k : ℕ} (B : StableMarked g (k+1))
    (s : Stabilization (n := k) (r := 1) B.val)
    (hE : ElementaryCollapse (dropAux (n := k) (r := 1) B.val) s.target.val s.contract
      (lastBranch B)) :
    ¬ IsStable (markedRelation g k) (dropAux (n := k) (r := 1) B.val) := by
  intro hst
  obtain ⟨e, he⟩ := ImplicitAtlas.Full.DM.Impl.ForgetReduction.contraction_eq_iso s.contracts
    (ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable g k _ hst)
  have hinj : Function.Injective s.contract := fun a b hab =>
    e.hom.injective (by rw [he, he, hab])
  have hinf : (lastBranch B).Infinite :=
    infinite_connectedComponent B.val.curve.N (lastLift B)
  obtain ⟨x, hx⟩ := hinf.nonempty
  have hfin : (B.val.curve.ν ⁻¹' {B.val.curve.ν x}).Finite := by
    refine ((Set.finite_singleton (B.val.curve.partner x)).insert x).subset fun z hz => ?_
    by_cases h : x = z
    · exact Or.inl h.symm
    · exact Or.inr (NodalCurve.partner_eq (a := x) (b := z)
        ⟨h, (show B.val.curve.ν z = B.val.curve.ν x from hz).symm⟩).symm
  obtain ⟨y, hy, hny⟩ := (hinf.diff hfin).nonempty
  have hxy : s.contract (B.val.curve.ν x) = s.contract (B.val.curve.ν y) :=
    (hE.1 _ _).2 (Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)
  exact hny (hinj hxy).symm

/-- **Re-marking away from the collapsed branch.**  The first component records that
contractions are continuous.  The second one computes the contraction of the curve obtained
from `B` by replacing its last mark with a point `w` none of whose preimages lies on the
collapsed branch. -/
def Statement : Prop :=
  (∀ (g n : ℕ) (A B : MarkedCurve g n) (p : A.curve.C → B.curve.C),
      Contraction A B p → Continuous p) ∧
  ∀ (g k : ℕ) (B : StableMarked g (k+1)) (s : Stabilization (n := k) (r := 1) B.val)
    (w : B.val.curve.C),
    ElementaryCollapse (dropAux (n := k) (r := 1) B.val) s.target.val s.contract
      (lastBranch B) →
    (∀ x : B.val.curve.N, B.val.curve.ν x = w → x ∉ lastBranch B) →
    ∀ hy : legalMarks B.val.curve.ν (newLabels (n := k) (ℓ := 1) B.val ![w]),
    ∃ (hn : s.contract w ∉ s.target.val.curve.nodes)
      (hm : s.contract w ∉ Set.range s.target.val.mark),
      ContractsOne (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy)
        (addMark s.target (s.contract w) hn hm) s.contract ∧
      Contraction (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy)
        (addMark s.target (s.contract w) hn hm) s.contract

theorem proved : Statement := by
  refine ⟨fun g n A B p h => (contraction_isQuotientMap h).continuous, ?_⟩
  intro g k B s w hE hw hy
  have hold : ∀ j : Fin k,
      newLabels (n := k) (ℓ := 1) B.val ![w] (finSumFinEquiv (Sum.inl j)) =
        B.val.mark (Fin.castAdd 1 j) :=
    fun j => remarkCurve_old (n := k) (ℓ := 1) B.val ![w] hy j
  have hnew : ∀ j : Fin 1,
      newLabels (n := k) (ℓ := 1) B.val ![w] (finSumFinEquiv (Sum.inr j)) = w := by
    intro j
    refine (remarkCurve_new (n := k) (ℓ := 1) B.val ![w] hy j).trans ?_
    rw [Subsingleton.elim j 0]
    rfl
  have hwnot : w ∉ B.val.curve.ν '' lastBranch B := by
    rintro ⟨x, hx, hxw⟩
    exact hw x hxw hx
  have hwnode : ∀ a b : B.val.curve.N, B.val.curve.ν a = w → B.val.curve.ν b = w → a = b := by
    intro a b ha hb
    by_contra hab
    exact hy.2 (finSumFinEquiv (Sum.inr 0))
      ⟨a, b, hab, ha.trans (hnew 0).symm, hb.trans (hnew 0).symm⟩
  have hn : s.contract w ∉ s.target.val.curve.nodes := by
    obtain ⟨hfib, f, j, -, -, hfj, hjf⟩ := hE
    rintro ⟨a, b, hab, ha, hb⟩
    have key : ∀ y : s.target.val.curve.N, s.target.val.curve.ν y = s.contract w →
        B.val.curve.ν (j y) = w := by
      intro y hyw
      have h1 : s.target.val.curve.ν (f (j y)) = s.contract (B.val.curve.ν (j y)) :=
        (hjf (j y) (hfj y).1).2
      rw [(hfj y).2, hyw] at h1
      rcases (hfib _ _).1 h1.symm with h | ⟨-, h⟩
      · exact h
      · exact absurd h hwnot
    have hj : j a = j b := hwnode _ _ (key a ha) (key b hb)
    apply hab
    rw [← (hfj a).2, ← (hfj b).2, hj]
  have hm : s.contract w ∉ Set.range s.target.val.mark := by
    rintro ⟨i, hi⟩
    have h1 : s.contract (B.val.mark (Fin.castAdd 1 i)) = s.contract w :=
      (s.contracts.marks i).trans hi
    rcases (hE.1 _ _).1 h1 with h | ⟨-, h⟩
    · have h2 := hy.1 (((hold i).trans h).trans (hnew 0).symm)
      exact Sum.inl_ne_inr (finSumFinEquiv.injective h2)
    · exact hwnot h
  refine ⟨hn, hm, ?_⟩
  have hns := not_stable_of_collapse B s hE
  have hK := ImplicitAtlas.Full.DM.Impl.UniversalProjection.unstable_last B
    (ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable g (k+1)
      B.val B.property) s.target.property s.contracts hns
  set K : ConnectedComponents B.val.curve.N := ConnectedComponents.mk (lastLift B) with hKdef
  have hEK : {x : B.val.curve.N | ConnectedComponents.mk x = K} = lastBranch B := by
    ext x
    exact ConnectedComponents.coe_eq_coe'
  have hspec : ∀ x : B.val.curve.N,
      x ∈ specialOn (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy) K ↔
        x ∈ specialOn (dropAux (n := k) (r := 1) B.val) K := by
    intro x
    refine and_congr_right fun hx => or_congr Iff.rfl ?_
    have hxb : x ∈ lastBranch B := hEK ▸ (show x ∈ {x : B.val.curve.N |
      ConnectedComponents.mk x = K} from hx)
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := k) (n := 1)).surjective i
      cases z with
      | inl j => exact ⟨j, (hold j).symm.trans hi⟩
      | inr j => exact absurd hxb (hw x ((hnew j).symm.trans hi).symm)
    · rintro ⟨j, hj⟩
      exact ⟨finSumFinEquiv (Sum.inl j), (hold j).trans hj⟩
  have hKr : unstableRational (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy) K := by
    have hs : specialOn (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy) K =
        specialOn (dropAux (n := k) (r := 1) B.val) K := Set.ext hspec
    refine ⟨hK.1, ?_, ?_⟩
    · rw [hs]
      exact hK.2.1
    · rw [hs]
      exact hK.2.2
  have hstep : ContractsOne (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy)
      (addMark s.target (s.contract w) hn hm) s.contract := by
    refine ⟨contraction_isQuotientMap s.contracts, ?_, K, hKr, ?_⟩
    · intro i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := k) (n := 1)).surjective i
      cases z with
      | inl j =>
        change s.contract (newLabels (n := k) (ℓ := 1) B.val ![w] (finSumFinEquiv (Sum.inl j))) =
          Fin.snoc (α := fun _ => s.target.val.curve.C) s.target.val.mark (s.contract w)
            (Fin.castSucc j)
        rw [hold, Fin.snoc_castSucc]
        exact s.contracts.marks j
      | inr j =>
        have hlast : (finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin 1) : Fin (k+1)) = Fin.last k := by
          rw [Subsingleton.elim j 0]
          rfl
        change s.contract (newLabels (n := k) (ℓ := 1) B.val ![w] (finSumFinEquiv (Sum.inr j))) =
          Fin.snoc (α := fun _ => s.target.val.curve.C) s.target.val.mark (s.contract w)
            (finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin 1))
        rw [hnew, hlast, Fin.snoc_last]
    · have key : ElementaryCollapse (remarkCurve (n := k) (ℓ := 1) B.val ![w] hy)
          (addMark s.target (s.contract w) hn hm) s.contract
          {x : B.val.curve.N | ConnectedComponents.mk x = K} := by
        rw [hEK]
        exact hE
      exact key
  have hc := Contraction.step hstep
    (Contraction.iso (MarkedCurve.Iso.refl (addMark s.target (s.contract w) hn hm)))
  exact ⟨hstep, hc⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse
