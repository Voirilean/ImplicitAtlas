import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeDown

/-! Membership in smooth neck charts, with all smoothing parameters nonzero. -/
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


variable (hρ : C.ρ < 1)
  (hb : ∀ j, ‖τ j‖ < C.ρ ^ 2 / 4)
  (he : σ e = τ e.castSucc * τ (Fin.last C.δ))
  (ho : ∀ i : Fin C.δ, i ≠ e → τ i.castSucc = σ i)

open Ann


theorem patch_iff (j : Fin C.δ) (z : ℂ) :
    z ∈ (Q.h ⟨j,hσ j⟩).source ↔ neck C.ρ (σ j) z := by
  rw [Q.h_source,neck_iff C.H.pos]
  rfl

theorem patch_iff' (j : Fin (C.δ+1)) (z : ℂ) :
    z ∈ (R.h ⟨j,hτ j⟩).source ↔ neck C.ρ (τ j) z := by
  rw [R.h_source,neck_iff C.H.pos]
  rfl

include hb he hτ in
theorem sphere_mem {z : ℂ} (hz : core C.ρ z) :
    τ e.castSucc * z ∈ (Q.h ⟨e,hσ e⟩).source := by
  rw [patch_iff,he]
  exact core_to_neck C.H.pos (hb _) (hb _) (hτ _) hz

include hρ hb he ho in
theorem lower_left (j : Fin C.δ) {z : ℂ} (hz : neck C.ρ (τ j.castSucc) z) :
    z ∈ (Q.h ⟨j,hσ j⟩).source := by
  rw [patch_iff]
  by_cases h : j = e
  · subst j
    rw [he]
    exact left_to_neck C.H.pos hρ (hb _) hz
  rw [← ho j h]
  exact hz

include hρ hb he hτ in
theorem lower_right {z : ℂ} (hz : neck C.ρ (τ (Fin.last C.δ)) z) :
    τ e.castSucc * z ∈ (Q.h ⟨e,hσ e⟩).source := by
  rw [patch_iff,he]
  exact right_to_neck C.H.pos hρ (hb _) (hτ _) hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

