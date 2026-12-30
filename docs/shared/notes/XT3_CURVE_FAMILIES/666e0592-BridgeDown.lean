import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeCore
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSewHol

/-! The map from the expanded normalization to the original one. Send the sphere
coordinate w to the old neck coordinate a w. Both collars match exactly. -/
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


def lower : Fib (plus C.S) t → Q.Y :=
  Sum.elim (fun x => Q.f x)
    (fun s => Q.h ⟨e,hσ e⟩ (τ e.castSucc * RiemannSphere.chart0 s))

def collapse : Fin (C.δ+1) → ℂ → Q.Y :=
  Fin.snoc (α := fun _ => ℂ → Q.Y)
    (fun i => Q.h ⟨i,hσ i⟩)
    (fun w => Q.h ⟨e,hσ e⟩ (τ e.castSucc * w))

def down : R.Y → Q.Y := Sew.glue R (lower C e Q hσ (τ := τ)) (collapse C e Q hσ (τ := τ))

theorem collapse_old (j : Fin C.δ) (z : ℂ) :
    collapse C e Q hσ (τ := τ) j.castSucc z = Q.h ⟨j,hσ j⟩ z := by
  rw [collapse,Fin.snoc_castSucc]

theorem collapse_last (z : ℂ) :
    collapse C e Q hσ (τ := τ) (Fin.last C.δ) z = Q.h ⟨e,hσ e⟩ (τ e.castSucc * z) := by
  rw [collapse,Fin.snoc_last]

theorem down_left (j : Fin (C.δ+1)) (z : ℂ) (hz : C.ρ / 2 < ‖z‖) (hz' : ‖z‖ < C.ρ) :
    collapse C e Q hσ (τ := τ) j z = lower C e Q hσ (τ := τ)
      (show Fib (plus C.S) t from (nodeChart (plus C.S) (ends C e (j,true))).symm z) := by
  induction j using Fin.lastCases with
  | last =>
    rw [collapse_last,ends_zero,node_zero]
    rfl
  | cast j =>
    rw [collapse_old,ends_first,left_nodeChart]
    exact Q.h_true ⟨j,hσ j⟩ z hz hz'

include he ho in
theorem down_right (j : Fin (C.δ+1)) (z : ℂ) (hz : C.ρ / 2 < ‖z‖) (hz' : ‖z‖ < C.ρ) :
    collapse C e Q hσ (τ := τ) j (τ j / z) = lower C e Q hσ (τ := τ)
      (show Fib (plus C.S) t from (nodeChart (plus C.S) (ends C e (j,false))).symm z) := by
  induction j using Fin.lastCases with
  | last =>
    rw [collapse_last,← mul_div_assoc,← he,ends_last,left_nodeChart]
    exact Q.h_false ⟨e,hσ e⟩ z hz hz'
  | cast j =>
    by_cases hj : j = e
    · subst j
      have hz₀ := norm_pos_iff.mp ((half_pos C.H.pos).trans hz)
      rw [collapse_old,div_eq_mul_inv,ends_pole,node_inf,RiemannSphere.inv_coe,if_neg hz₀]
      rfl
    rw [collapse_old,ho j hj,ends_second C e j hj,left_nodeChart]
    exact Q.h_false ⟨j,hσ j⟩ z hz hz'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

