import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Schiffer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Extract

/-! A prescribed node in a concrete KS-injective family, with radius below one.
Adapt the enumeration and disjoint discs of Node.KSFamily.Gluing.Basic ll. 62–145
(SHA-256 ee5ce941d0a7af330b033528d359ab6dc16de0ee66f7572b0fd6c192285343d0)
to retain the actual parameters needed to subdivide one edge. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

theorem choose_old (g n : ℕ) (hgn : stableRange g n) (A : StableMarked g n)
    (x : A.val.curve.C) (hx : x ∈ A.val.curve.nodes) :
    ∃ (C : Cfg g n A) (e : Fin C.δ), C.ρ < 1 ∧ C.node e = x ∧ KSInjective C.data C.b0 := by
  obtain ⟨hle,p,hp,hpm,hpb,hind⟩ := schiffer g n hgn A
  have hnodes : A.val.curve.nodes.Nonempty := ⟨x,hx⟩
  classical
  haveI : Finite A.val.curve.nodes := Set.Finite.to_subtype A.val.curve.nodes_finite
  have hcard : Nat.card A.val.curve.nodes = A.val.curve.numNodes := Nat.card_coe_set_eq _
  let enum : Fin A.val.curve.numNodes ≃ A.val.curve.nodes :=
    (finCongr hcard).symm.trans (Finite.equivFin A.val.curve.nodes).symm
  let node : Fin A.val.curve.numNodes → A.val.curve.C := fun e => (enum e).1
  have node_inj : Function.Injective node := fun e e' h => enum.injective (Subtype.ext h)
  have hex : ∀ e, ∃ a b : A.val.curve.N, a ≠ b ∧ A.val.curve.ν a = node e ∧
      A.val.curve.ν b = node e := fun e => (enum e).2
  choose a b hab ha hb using hex
  let br : Fin A.val.curve.numNodes × Bool → A.val.curve.N :=
    fun k => if k.2 then a k.1 else b k.1
  have br_ν : ∀ e β, A.val.curve.ν (br (e, β)) = node e := by
    intro e β
    cases β
    · exact hb e
    · exact ha e
  have br_inj : Function.Injective br := by
    rintro ⟨e, β⟩ ⟨e', β'⟩ h
    have he : e = e' := node_inj (by rw [← br_ν e β, ← br_ν e' β', h])
    subst he
    cases β <;> cases β'
    · rfl
    · exact absurd (show a e = b e from h.symm) (hab e)
    · exact absurd (show a e = b e from h) (hab e)
    · rfl
  have branch : ∀ x ∈ A.val.curve.branchPoints, ∃ k, br k = x := by
    rintro x ⟨y, hxy, h⟩
    have hx : A.val.curve.ν x ∈ A.val.curve.nodes := ⟨x, y, hxy, rfl, h.symm⟩
    set e := enum.symm ⟨_, hx⟩ with he
    have hne : node e = A.val.curve.ν x := by
      show (enum (enum.symm ⟨_, hx⟩)).1 = _
      rw [enum.apply_symm_apply]
    rcases A.val.curve.fibre_le_two (a e) (b e) x (by rw [ha, hb])
      (by rw [ha, hne]) with h' | h' | h'
    · exact absurd h' (hab e)
    · exact ⟨(e, true), h'⟩
    · exact ⟨(e, false), h'⟩
  have br_branch : ∀ k, br k ∈ A.val.curve.branchPoints := by
    rintro ⟨e, β⟩
    refine ⟨br (e, !β), fun h => ?_, by rw [br_ν, br_ν]⟩
    have := br_inj h
    cases β <;> simp at this
  have hq : ∀ i, ∃ y, A.val.curve.ν y = A.val.mark i := fun i => A.val.curve.ν_surjective _
  choose q q_ν using hq
  have hQ : (range br ∪ range q).Finite := (finite_range br).union (finite_range q)
  have hpQ : ∀ i, p i ∉ range br ∪ range q := by
    rintro i (⟨k, hk⟩ | ⟨j, hj⟩)
    · exact hpb i (hk ▸ br_branch k)
    · exact hpm i j (by rw [← hj, q_ν])
  obtain ⟨S, hSp, hSQ⟩ := exists_setup p hp _ hQ hpQ
  subst hSp
  haveI : Nonempty A.val.curve.N := by
    obtain ⟨c, x, _⟩ := hnodes
    exact ⟨x⟩
  have hbrO : ∀ k, br k ∈ S.O := fun k => hSQ (Or.inl ⟨k, rfl⟩)
  have hbrq : ∀ k, br k ∉ range q := by
    rintro ⟨e, β⟩ ⟨j, hj⟩
    refine A.val.mark_not_mem_nodes j ?_
    rw [← q_ν j, hj, br_ν]
    exact (enum e).2
  obtain ⟨r, hr, hc, hd, hm⟩ :=
    exists_radius S br br_inj hbrO (range q) (finite_range q) hbrq
  let ρ := min r (1 / 2)
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  have hsmall : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.closedBall 0 r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hcap := fun k => hsub.trans (hc k)
  have hdisj : Pairwise (fun k k' => Disjoint
      ((nodeChart S (br k)).symm '' Metric.closedBall 0 ρ)
      ((nodeChart S (br k')).symm '' Metric.closedBall 0 ρ)) :=
    fun _ _ h => (hd h).mono (Set.image_mono hsub) (Set.image_mono hsub)
  obtain ⟨G⟩ := exists_plumb S br ρ hρ hcap hdisj
  let C : Cfg g n A :=
    { m := 3 * g + n - 3 - A.val.curve.numNodes
      δ := A.val.curve.numNodes
      S := S
      br := br
      node := node
      ρ := ρ
      H := ⟨hρ, hcap, hdisj, hbrO⟩
      G := G
      q := q
      hgn := hgn
      dim := Nat.sub_add_cancel hle
      ne := inferInstance
      node_inj := node_inj
      br_inj := br_inj
      br_ν := br_ν
      branch := branch
      q_ν := q_ν
      q_O := fun i => hSQ (Or.inr ⟨i, rfl⟩)
      q_disc := fun i k => fun h => hm (q i) ⟨i, rfl⟩ k (Set.image_mono hsub h) }
  let e : Fin A.val.curve.numNodes := enum.symm ⟨x,hx⟩
  have he : node e = x := congrArg Subtype.val (enum.apply_symm_apply ⟨x,hx⟩)
  refine ⟨C,e,hsmall,he,?_⟩
  intro v ξ h₁ h₂ h₃ h₄
  obtain ⟨w,hw,η,hreg,hpr⟩ := C.extract v ξ h₁ h₂ h₃ h₄
  exact hw (hind w η hreg hpr)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

