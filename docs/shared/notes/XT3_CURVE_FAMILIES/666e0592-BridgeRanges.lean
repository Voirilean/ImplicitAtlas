import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeDiscs
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeWarpHol
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeAnnulus

/-! The outer patch of the enlarged surface is the union of the same old
outer region and the sphere between the two removed discs. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)

variable {t : C.S.B} {σ : Fin C.δ → ℂ} {τ : Fin (C.δ+1) → ℂ}
  (Q : Nrm C.S C.br C.ρ t σ) (R : Nrm (plus C.S) (ends C e) C.ρ t τ)
  (hσ : ∀ i, σ i ≠ 0) (hτ : ∀ i, τ i ≠ 0)


open Metric

include hτ in
theorem new_source (x : Γ.val.curve.N ⊕ RiemannSphere) :
    (show Fib (plus C.S) t from x) ∈ R.f.source ↔
      ∀ k, x ∉ (nodeChart (plus C.S) (initial C k)).symm '' closedBall 0 (C.ρ / 2) := by
  constructor
  · intro h k
    have hf := R.not_half_of_mem h ((swap C e).symm k) (hτ _)
    rw [half,ends,Function.comp_apply,Equiv.apply_symm_apply] at hf
    exact hf
  intro h
  rw [R.f_source]
  intro hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  exact h (swap C e (k.1.val,k.2)) hk

include hσ hτ in
theorem same_outer (x : Fib C.S t) :
    embed C.S t x ∈ R.f.source ↔ x ∈ Q.f.source := by
  rw [embed,new_source C e R hτ]
  constructor
  · intro h
    apply Q.mem_source C.H
    rintro ⟨j,u⟩ _ ⟨z,hz,he⟩
    apply h (j.castSucc,u)
    rw [init_old]
    exact ⟨z,hz,(left_nodeChart C.S _ _).trans (congrArg Sum.inl he)⟩
  rintro h ⟨j,u⟩ ⟨z,hz,he⟩
  induction j using Fin.lastCases with
  | last =>
    rw [init_last,right_nodeChart] at he
    exact Sum.inr_ne_inl he
  | cast j =>
    rw [init_old,left_nodeChart] at he
    exact Q.not_half_of_mem h (j,u) (hσ j) ⟨z,hz,Sum.inl.inj he⟩

include hτ in
theorem sphere_source (s : RiemannSphere) :
    sphere C.S t s ∈ R.f.source ↔
      (∀ z : ℂ, ‖z‖ ≤ C.ρ / 2 → RiemannSphere.inv (OnePoint.some z) ≠ s) ∧
      ∀ z : ℂ, ‖z‖ ≤ C.ρ / 2 → OnePoint.some z ≠ s := by
  rw [sphere,new_source C e R hτ]
  constructor
  · intro h
    constructor
    · intro z hz he
      apply h (Fin.last C.δ,false)
      rw [init_last,show pole false = s0 from rfl]
      exact ⟨z,mem_closedBall_zero_iff.mpr hz,(node_inf C.S z).trans (congrArg Sum.inr he)⟩
    intro z hz he
    apply h (Fin.last C.δ,true)
    rw [init_last,show pole true = s1 from rfl]
    exact ⟨z,mem_closedBall_zero_iff.mpr hz,(node_zero C.S z).trans (congrArg Sum.inr he)⟩
  rintro ⟨h₁,h₂⟩ ⟨j,u⟩ ⟨z,hz,he⟩
  induction j using Fin.lastCases with
  | last =>
    rw [init_last] at he
    cases u
    · rw [show pole false = s0 from rfl,node_inf] at he
      exact h₁ z (mem_closedBall_zero_iff.mp hz) (Sum.inr.inj he)
    rw [show pole true = s1 from rfl,node_zero] at he
    exact h₂ z (mem_closedBall_zero_iff.mp hz) (Sum.inr.inj he)
  | cast j =>
    rw [init_old,left_nodeChart] at he
    exact Sum.inl_ne_inr he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

