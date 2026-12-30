import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSocket

/-! Use the same radius for old and new necks. Take it below one to keep
the two sphere discs disjoint and clear of the new mark. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open Metric
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)

variable (hρ : C.ρ < 1)
theorem pole_ne (t : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    (nodeChart (plus C.S) (Sum.inr (pole t))).symm z ≠ Sum.inr s2 := by
  cases t
  · rw [show pole false = s0 from rfl,node_inf,RiemannSphere.inv_coe]
    split_ifs with h
    · exact fun he => s02 (Sum.inr.inj he)
    intro he
    have hv : z⁻¹ = 1 := OnePoint.coe_injective (Sum.inr.inj he)
    rw [inv_eq_one] at hv
    rw [hv,norm_one] at hz
    exact (lt_irrefl _ hz).elim
  rw [show pole true = s1 from rfl,node_zero]
  intro he
  have hv : z = 1 := OnePoint.coe_injective (Sum.inr.inj he)
  rw [hv,norm_one] at hz
  exact (lt_irrefl _ hz).elim

include hρ in
theorem initial_disjoint :
    Pairwise (fun k k' => Disjoint
      ((nodeChart (plus C.S) (initial C k)).symm '' closedBall 0 C.ρ)
      ((nodeChart (plus C.S) (initial C k')).symm '' closedBall 0 C.ρ)) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ hne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hx' := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) hρ
  have hy' := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) hρ
  induction j using Fin.lastCases <;> induction k using Fin.lastCases
  · rw [init_last,init_last] at he
    cases t <;> cases u
    · exact hne rfl
    · rw [show pole false = s0 from rfl,show pole true = s1 from rfl,node_zero,node_inf] at he
      exact poles_apart hx' hy' (Sum.inr.inj he.symm)
    · rw [show pole false = s0 from rfl,show pole true = s1 from rfl,node_zero,node_inf] at he
      exact poles_apart hy' hx' (Sum.inr.inj he)
    exact hne rfl
  · rw [init_last,init_old,left_nodeChart,right_nodeChart] at he
    exact Sum.inl_ne_inr he
  · rw [init_last,init_old,left_nodeChart,right_nodeChart] at he
    exact Sum.inr_ne_inl he
  rename_i j k
  rw [init_old,init_old,left_nodeChart,left_nodeChart] at he
  have hne' : (j,t) ≠ (k,u) := fun h => hne
    (congrArg (fun q : Fin C.δ × Bool => (q.1.castSucc,q.2)) h)
  exact disjoint_left.mp (C.H.disj hne') ⟨x,hx,rfl⟩ ⟨y,hy,Sum.inl.inj he⟩

include hρ in
theorem discs : Discs (plus C.S) (ends C e) C.ρ := by
  refine ⟨C.H.pos,?_,fun _ _ h => initial_disjoint C hρ ((swap C e).injective.ne h),?_⟩
  · intro k z hz
    rw [ends,Function.comp_apply]
    obtain ⟨j,t⟩ := swap C e k
    induction j using Fin.lastCases with
    | last => rw [init_last];exact pole_target _ _ _
    | cast j => rw [init_old];exact plus_target _ _ (C.H.cap (j,t) hz)
  intro k
  rw [ends,Function.comp_apply]
  obtain ⟨j,t⟩ := swap C e k
  induction j using Fin.lastCases with
  | last => rw [init_last];exact plus_new _ _
  | cast j => rw [init_old];exact (plus_old _ _).mpr (C.H.mem (j,t))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

