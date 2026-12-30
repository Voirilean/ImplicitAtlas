import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointStable
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Family

/-! An ordered bridge at a chosen plumbing edge. The first branch goes to
infinity, the second to zero. Adapted from SphereAttachment.Basic ll. 1107–1138,
retaining the prescribed ordering. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)

theorem branches_ne : C.br (e,true) ≠ C.br (e,false) :=
  C.br_inj.ne (by simp)

theorem nodal : C.node e ∈ Γ.val.curve.nodes :=
  ⟨_,_,branches_ne C e,C.br_ν e true,C.br_ν e false⟩

def link : Joint Γ := by
  classical
  let u0 := C.br (e,true)
  let u1 := C.br (e,false)
  let x := C.node e
  have h0 : Γ.val.curve.ν u0 = x := C.br_ν e true
  have h1 : Γ.val.curve.ν u1 = x := C.br_ν e false
  have hne := branches_ne C e
  have hx : x ∈ Γ.val.curve.nodes := nodal C e
  have hmem : ∀ a, Γ.val.curve.ν a = x → a = u0 ∨ a = u1 := by
    intro a ha
    rcases Γ.val.curve.fibre_le_two u0 u1 a (h0.trans h1.symm) (h0.trans ha.symm) with h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  exact
    { x := x
      e := fun a => if a = u0 then s0 else s1
      e_mem := fun a => by
        by_cases h : a = u0
        · exact Or.inl (if_pos h)
        · exact Or.inr (if_neg h)
      inj := fun a b ha hb h => by
        have h' : (if a = u0 then s0 else s1) = (if b = u0 then s0 else s1) := h
        have h10 : ∀ c, c = u1 → c ≠ u0 := fun c hc h => hne (h.symm.trans hc)
        rcases hmem a ha with ha' | ha' <;> rcases hmem b hb with hb' | hb'
        · rw [ha', hb']
        · rw [if_pos ha', if_neg (h10 b hb')] at h'
          exact absurd h' s01
        · rw [if_neg (h10 a ha'), if_pos hb'] at h'
          exact absurd h'.symm s01
        · rw [ha', hb']
      zero := ⟨u0, h0, if_pos rfl⟩
      one := Or.inl ⟨u1, h1, if_neg hne.symm⟩
      one_free := fun ⟨j, hj⟩ => absurd (hj ▸ hx) (Γ.val.mark_not_mem_nodes j)
      count := by
        have hpos : 0 < Γ.val.curve.nodes.ncard :=
          (ncard_pos (hs := Γ.val.curve.nodes_finite)).2 ⟨x, hx⟩
        rw [ncard_diff_singleton_of_mem hx Γ.val.curve.nodes_finite,
          Γ.val.curve.fibre_ncard_of_mem_nodes hx]
        omega }

theorem link_true : (link C e).e (C.br (e,true)) = s0 := by
  classical
  exact if_pos rfl

theorem link_false : (link C e).e (C.br (e,false)) = s1 := by
  classical
  exact if_neg (branches_ne C e).symm

theorem old_mark_ne (i : Fin n) : Γ.val.mark i ≠ C.node e :=
  fun h => Γ.val.mark_not_mem_nodes i (h.symm ▸ nodal C e)

theorem point_left :
    (link C e).pt (Sum.inl (C.br (e,true))) = (link C e).pt (Sum.inr s0) := by
  rw [(link C e).pt_inl (C.br_ν e true),link_true]

theorem point_right :
    (link C e).pt (Sum.inl (C.br (e,false))) = (link C e).pt (Sum.inr s1) := by
  rw [(link C e).pt_inl (C.br_ν e false),link_false]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

