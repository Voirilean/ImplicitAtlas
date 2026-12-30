import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRaiseHol

/-! Match the inverse formulas on the two collars of every original edge. -/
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


def higher (x : Fib C.S t) := R.f (embed C.S t x)

def expand (j : Fin C.δ) (z : ℂ) : R.Y :=
  if j = e then raiseNeck C e R hτ z else R.h ⟨j.castSucc,hτ _⟩ z

def up : Q.Y → R.Y := Sew.glue Q (higher C e R) (expand C e R hτ)

theorem div_small {r : ℝ} (hr : 0 < r) {u z : ℂ} (hu : ‖u‖ < r ^ 2 / 4)
    (hz : r / 2 < ‖z‖) : ‖u / z‖ < r := by
  have h0 := lt_trans (half_pos hr) hz
  rw [norm_div,div_lt_iff₀ h0]
  nlinarith [mul_lt_mul_of_pos_left hz hr]

include hb in
theorem up_left (j : Fin C.δ) (z : ℂ) (hz : C.ρ / 2 < ‖z‖) (hz' : ‖z‖ < C.ρ) :
    expand C e R hτ j z =
      higher C e R (show Fib C.S t from (nodeChart C.S (C.br (j,true))).symm z) := by
  have h : expand C e R hτ j z = R.h ⟨j.castSucc,hτ _⟩ z := by
    by_cases hj : j = e
    · subst j
      rw [expand,if_pos rfl]
      exact raise_left C e R hτ (div_small C.H.pos (hb _) hz)
    exact if_neg hj
  rw [h,R.h_true _ _ hz hz']
  change R.f (show Fib (plus C.S) t from
    (nodeChart (plus C.S) (ends C e (j.castSucc,true))).symm z) = _
  rw [ends_first,left_nodeChart]
  rfl

include hb he ho hρ in
theorem up_right (j : Fin C.δ) (z : ℂ) (hz : C.ρ / 2 < ‖z‖) (hz' : ‖z‖ < C.ρ) :
    expand C e R hτ j (σ j / z) =
      higher C e R (show Fib C.S t from (nodeChart C.S (C.br (j,false))).symm z) := by
  by_cases hj : j = e
  · subst j
    have hz₀ := norm_pos_iff.mp (lt_trans (half_pos C.H.pos) hz)
    have ht := hτ e.castSucc
    have he' : σ e / z / τ e.castSucc = τ (Fin.last C.δ) / z := by rw [he];field_simp;ring
    have hsmall : ‖σ e / z / τ e.castSucc‖ < C.ρ := by
      rw [he']
      exact div_small C.H.pos (hb _) hz
    have hs : σ e ≠ 0 := he.symm ▸ mul_ne_zero ht (hτ _)
    rw [expand,if_pos rfl,raise_right C e R hτ hρ (div_ne_zero hs hz₀) hsmall,he']
    have h := R.h_false ⟨Fin.last C.δ,hτ _⟩ z hz hz'
    change R.h ⟨Fin.last C.δ,hτ _⟩ (τ (Fin.last C.δ) / z) =
      R.f (show Fib (plus C.S) t from
        (nodeChart (plus C.S) (ends C e (Fin.last C.δ,false))).symm z) at h
    rw [ends_last,left_nodeChart] at h
    exact h
  rw [expand,if_neg hj,← ho j hj]
  have h := R.h_false ⟨j.castSucc,hτ _⟩ z hz hz'
  change R.h ⟨j.castSucc,hτ _⟩ (τ j.castSucc / z) =
    R.f (show Fib (plus C.S) t from
      (nodeChart (plus C.S) (ends C e (j.castSucc,false))).symm z) at h
  rw [ends_second C e j hj,left_nodeChart] at h
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

