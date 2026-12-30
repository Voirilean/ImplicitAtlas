import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMaps
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeUpHol

/-! The collar identifications are inverse holomorphic maps. -/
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


theorem represents {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (u : PartialHomeomorph A B) {y : B} (hy : y ∈ u.target) :
    ∃ x ∈ u.source, u x = y := ⟨u.symm y,u.map_target hy,u.right_inv hy⟩

include hρ hb he ho in
theorem up_down : Function.LeftInverse (up C e Q R hτ) (down C e Q R hσ) := by
  intro y
  rcases Sew.reps R y with h|⟨⟨j,hj⟩,h⟩
  · obtain ⟨x,hx,rfl⟩ := represents R.f h
    cases x with
    | inl x =>
      have hm := (same_outer C e Q R hσ hτ x).mp hx
      rw [down_f C e Q R hσ _ hx]
      exact up_f C e Q R hτ x hm
    | inr s =>
      obtain ⟨z,rfl,hz⟩ := core_of_sphere C e R hτ s hx
      exact recover_sphere C e Q R hσ hτ hρ hb he ho hz
  have ht : y ∈ (R.h ⟨j,hτ j⟩).target := h
  clear h hj
  obtain ⟨z,hz,rfl⟩ := represents (R.h ⟨j,hτ j⟩) ht
  clear ht
  induction j using Fin.lastCases with
  | last => exact recover_right C e Q R hσ hτ hρ hb he ho hz
  | cast j => exact recover_left C e Q R hσ hτ hρ hb he ho j hz

include hρ he ho in
theorem original_edge {z : ℂ} (hz : neck C.ρ (σ e) z) :
    down C e Q R hσ (raiseNeck C e R hτ z) = Q.h ⟨e,hσ e⟩ z := by
  by_cases h : ‖τ e.castSucc / z‖ < C.ρ
  · have hm := (patch_iff' C e R hτ _ _).mpr (show neck C.ρ (τ e.castSucc) z from
      ⟨hz.1,hz.2.1,h⟩)
    rw [raise_left C e R hτ h,down_neck C e Q R hσ hτ hρ he ho _ hm,collapse_old]
  have ht := hτ e.castSucc
  have hcancel : τ e.castSucc * (z / τ e.castSucc) = z := mul_div_cancel₀ _ ht
  by_cases h' : ‖z / τ e.castSucc‖ < C.ρ
  · have hm : neck C.ρ (τ (Fin.last C.δ)) (z / τ e.castSucc) := by
      refine ⟨div_ne_zero hz.1 ht,h',?_⟩
      rw [div_div_eq_mul_div,mul_comm,← he]
      exact hz.2.2
    have hx := (patch_iff' C e R hτ _ _).mpr hm
    rw [raise_right C e R hτ hρ hz.1 h',down_neck C e Q R hσ hτ hρ he ho _ hx,
      collapse_last,hcancel]
  have hcore := middle_case C e h h'
  rw [raise_core C e R hτ hcore,down_f C e Q R hσ _ (sphere_of_core C e R hτ hcore)]
  exact congrArg (Q.h ⟨e,hσ e⟩) hcancel

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

