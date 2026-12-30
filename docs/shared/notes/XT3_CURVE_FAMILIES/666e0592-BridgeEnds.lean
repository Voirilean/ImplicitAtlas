import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeJoint

/-! Subdivide one numbered edge. Swap its second half with the last second
half so the old incoming and outgoing branches stay on the outside. -/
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

def pole : Bool → RiemannSphere
  | true => s1
  | false => s0

theorem pole_inj : Function.Injective pole := by
  rintro (_|_) (_|_) h
  · rfl
  · exact (s01 h).elim
  · exact (s01 h.symm).elim
  · rfl

def initial (q : Fin (C.δ + 1) × Bool) : Γ.val.curve.N ⊕ RiemannSphere :=
  Fin.snoc (α := fun _ => Γ.val.curve.N ⊕ RiemannSphere)
    (fun j => Sum.inl (C.br (j,q.2))) (Sum.inr (pole q.2)) q.1

theorem init_last (t : Bool) : initial C (Fin.last C.δ,t) = Sum.inr (pole t) := by
  simp [initial]

theorem init_old (j : Fin C.δ) (t : Bool) :
    initial C (j.castSucc,t) = Sum.inl (C.br (j,t)) := by simp [initial]

theorem init_inj : Function.Injective (initial C) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ h
  induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp only [init_old,init_last,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
      C.br_inj.eq_iff,pole_inj.eq_iff,Prod.mk.injEq,Fin.castSucc_inj] at h ⊢ <;>
    simp_all

def swap : Equiv.Perm (Fin (C.δ+1) × Bool) :=
  Equiv.swap (e.castSucc,false) (Fin.last C.δ,false)

def ends := initial C ∘ swap C e

theorem ends_inj : Function.Injective (ends C e) := (init_inj C).comp (swap C e).injective

theorem ends_first (j : Fin C.δ) :
    ends C e (j.castSucc,true) = Sum.inl (C.br (j,true)) := by
  rw [ends,Function.comp_apply,swap,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),init_old]

theorem ends_second (j : Fin C.δ) (hj : j ≠ e) :
    ends C e (j.castSucc,false) = Sum.inl (C.br (j,false)) := by
  rw [ends,Function.comp_apply,swap,Equiv.swap_apply_of_ne_of_ne (by simp [hj])
    (by intro h; have he := congrArg (fun q => q.1.val) h; simp at he; omega),init_old]

theorem ends_pole : ends C e (e.castSucc,false) = Sum.inr s0 := by
  rw [ends,Function.comp_apply,swap,Equiv.swap_apply_left,init_last]
  rfl

theorem ends_zero : ends C e (Fin.last C.δ,true) = Sum.inr s1 := by
  rw [ends,Function.comp_apply,swap,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),init_last]
  rfl

theorem ends_last : ends C e (Fin.last C.δ,false) = Sum.inl (C.br (e,false)) := by
  rw [ends,Function.comp_apply,swap,Equiv.swap_apply_right,init_old]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

