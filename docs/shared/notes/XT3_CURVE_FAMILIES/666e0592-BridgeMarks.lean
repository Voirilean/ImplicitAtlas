import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeEnum
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeDiscs

/-! Place all old markings on the original component, with the last marking at one. -/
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

def marked : Fin (n+1) → Γ.val.curve.N ⊕ RiemannSphere :=
  Fin.snoc (α := fun _ => Γ.val.curve.N ⊕ RiemannSphere)
    (fun j => Sum.inl (C.q j)) (Sum.inr s2)

theorem last_mark : marked C (Fin.last n) = Sum.inr s2 := by simp [marked]

theorem other_mark (j : Fin n) : marked C j.castSucc = Sum.inl (C.q j) := by simp [marked]

theorem mark_eq (j : Fin (n+1)) : (link C e).pt (marked C j) = (link C e).marks j := by
  induction j using Fin.lastCases with
  | last => rw [last_mark,(link C e).marks_last]
  | cast j =>
    rw [other_mark,(link C e).marks_old,(link C e).oldPoint_ne (old_mark_ne C e j)]
    rw [C.q_unique (Joint.ν_lift (Γ := Γ) j)]

theorem mark_out (j : Fin (n+1)) : marked C j ∈ (plus C.S).O := by
  induction j using Fin.lastCases with
  | last => rw [last_mark];exact plus_new C.S _
  | cast j => rw [other_mark];exact (plus_old _ _).mpr (C.q_O j)

theorem mark_free (hρ : C.ρ < 1) (j : Fin (n+1)) (k : Fin (C.δ+1) × Bool) :
    marked C j ∉ (nodeChart (plus C.S) (ends C e k)).symm '' Metric.closedBall 0 C.ρ := by
  rintro ⟨z,hz,he⟩
  rw [ends,Function.comp_apply] at he
  generalize swap C e k = v at he
  obtain ⟨i,t⟩ := v
  induction j using Fin.lastCases <;> induction i using Fin.lastCases
  · rw [init_last,last_mark] at he
    exact pole_ne C t (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hρ) he
  · rw [init_old,left_nodeChart,last_mark] at he
    exact Sum.inl_ne_inr he
  · rw [init_last,right_nodeChart,other_mark] at he
    exact Sum.inr_ne_inl he
  rename_i j i
  rw [init_old,left_nodeChart,other_mark] at he
  exact C.q_disc j (i,t) ⟨z,hz,Sum.inl.inj he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

