import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRoundSetup

/-! Enumerate both branches of each node as in the construction of
Bridge.choose_old, using the same protected radius for all special points. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

theorem buffered_cfg (g n : ℕ) (hgn : stableRange g n) (A : StableMarked g n) :
    ∃ C : Cfg g n A, C.ρ < 1 ∧ C.S.ρ = C.ρ ∧ buffered (spots C.S.p C.br C.q) C.ρ ∧
      KSInjective C.data C.b0 := by
  obtain ⟨hle,p,hp,hpm,hpb,hind⟩ := schiffer g n hgn A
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
  have hpQ : ∀ i, p i ∉ range br ∪ range q := by
    rintro i (⟨k, hk⟩ | ⟨j, hj⟩)
    · exact hpb i (hk ▸ br_branch k)
    · exact hpm i j (by rw [← hj, q_ν])
  have hbrq : ∀ k, br k ∉ range q := by
    rintro ⟨e, β⟩ ⟨j, hj⟩
    refine A.val.mark_not_mem_nodes j ?_
    rw [← q_ν j, hj, br_ν]
    exact (enum e).2
  have hqi : Function.Injective q := by
    intro i j he
    exact A.val.legal.1 (by rw [← q_ν i,← q_ν j,he])
  have hin := spots_injective p br q hp br_inj hqi hpQ hbrq
  obtain ⟨r,hr,hsmall,hbuf⟩ := round_radius _ hin
  obtain ⟨S,hSp,hSr⟩ := round_setup p br q hr hbuf
  subst hSp
  subst hSr
  obtain ⟨H,hm⟩ := round_discs hbuf
  haveI : Nonempty A.val.curve.N := by
    haveI := A.val.curve.connected
    obtain ⟨x⟩ := (inferInstance : Nonempty A.val.curve.C)
    obtain ⟨z,_⟩ := A.val.curve.ν_surjective x
    exact ⟨z⟩
  obtain ⟨G⟩ := exists_plumb S br S.ρ S.pos H.cap H.disj
  let C : Cfg g n A :=
    { m := 3 * g + n - 3 - A.val.curve.numNodes
      δ := A.val.curve.numNodes
      S := S
      br := br
      node := node
      ρ := S.ρ
      H := H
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
      q_O := fun i => round_other_point hbuf (Sum.inr i)
      q_disc := hm }
  refine ⟨C,hsmall,rfl,hbuf,?_⟩
  intro v ξ h₁ h₂ h₃ h₄
  obtain ⟨w,hw,η,hreg,hpr⟩ := C.extract v ξ h₁ h₂ h₃ h₄
  exact hw (hind w η hreg hpr)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

