import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeEnds

/-! Enumeration of the new nodes and all their branches. -/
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

def nodes (j : Fin (C.δ+1)) := (link C e).pt (ends C e (j,true))

theorem pair (j : Fin (C.δ+1)) (t : Bool) :
    (link C e).pt (ends C e (j,t)) = nodes C e j := by
  cases t
  · unfold nodes
    induction j using Fin.lastCases with
    | last => rw [ends_last,ends_zero,point_right]
    | cast j =>
      rw [ends_first]
      by_cases hj : j = e
      · subst j
        rw [ends_pole,point_left]
      rw [ends_second C e j hj]
      apply (link C e).pt_eq.mpr
      have h (β : Bool) : Γ.val.curve.ν (C.br (j,β)) ≠ (link C e).x := by
        rw [C.br_ν]
        exact C.node_inj.ne hj
      rw [(link C e).key_inl_ne (h false),(link C e).key_inl_ne (h true),C.br_ν,C.br_ν]
  rfl

theorem nodes_inj : Function.Injective (nodes C e) := by
  intro j k he
  have h₁ := (pair C e j true).trans (pair C e j false).symm
  have h₂ := (pair C e j true).trans (he.trans (pair C e k true).symm)
  rcases (link C e).curve.fibre_le_two _ _ _ h₁ h₂ with h|h|h
  · cases (show true = false from congrArg Prod.snd (ends_inj C e h))
  · exact congrArg Prod.fst (ends_inj C e h)
  exact congrArg Prod.fst (ends_inj C e h)

theorem cover (a : Γ.val.curve.N ⊕ RiemannSphere)
    (ha : a ∈ (link C e).curve.branchPoints) : ∃ k, ends C e k = a := by
  suffices h : ∃ k, initial C k = a by
    obtain ⟨k,hk⟩ := h
    exact ⟨(swap C e).symm k,by rw [ends,Function.comp_apply,Equiv.apply_symm_apply,hk]⟩
  obtain ⟨b,hne,h⟩ := ha
  have hh := (link C e).pt_eq.mp h
  cases a with
  | inl x =>
    have hx : x ∈ Γ.val.curve.branchPoints := by
      cases b with
      | inl y =>
        exact ⟨y,fun he => hne (congrArg Sum.inl he),congrArg (link C e).proj h⟩
      | inr s =>
        have he : Γ.val.curve.ν x = C.node e := congrArg (link C e).proj h
        by_cases h₁ : x = C.br (e,true)
        · exact ⟨_,h₁.symm ▸ branches_ne C e,he.trans (C.br_ν e false).symm⟩
        exact ⟨_,h₁,he.trans (C.br_ν e true).symm⟩
    obtain ⟨⟨j,t⟩,rfl⟩ := C.branch x hx
    exact ⟨_,init_old C j t⟩
  | inr s =>
    rcases (link C e).key_eq_inr (s := s) hh.symm with h'|⟨x,_,_,rfl⟩
    · exact (hne h'.symm).elim
    rcases (link C e).e_mem x with h'|h'
    · exact ⟨_,(init_last C false).trans (congrArg Sum.inr h'.symm)⟩
    exact ⟨_,(init_last C true).trans (congrArg Sum.inr h'.symm)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

