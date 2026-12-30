import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeUp

/-! The two glued maps on each original and expanded chart. -/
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


theorem down_f (x : Fib (plus C.S) t) (hx : x ∈ R.f.source) :
    down C e Q R hσ (R.f x) = lower C e Q hσ (τ := τ) x :=
  Sew.glue_f R _ _ hx

include hρ he ho in
theorem down_neck (j : Fin (C.δ+1)) {z : ℂ} (hz : z ∈ (R.h ⟨j,hτ j⟩).source) :
    down C e Q R hσ (R.h ⟨j,hτ j⟩ z) = collapse C e Q hσ (τ := τ) j z :=
  Sew.glue_h (discs C e hρ) R _ _ (down_left C e Q hσ (τ := τ)) (down_right C e Q hσ he ho)
    ⟨j,hτ j⟩ hz

theorem up_f (x : Fib C.S t) (hx : x ∈ Q.f.source) :
    up C e Q R hτ (Q.f x) = R.f (embed C.S t x) :=
  Sew.glue_f Q (higher C e R) (expand C e R hτ) hx

include hρ hb he ho in
theorem up_neck (j : Fin C.δ) {z : ℂ} (hz : z ∈ (Q.h ⟨j,hσ j⟩).source) :
    up C e Q R hτ (Q.h ⟨j,hσ j⟩ z) = expand C e R hτ j z :=
  Sew.glue_h C.H Q _ _ (up_left C e R hτ hb) (up_right C e R hτ hρ hb he ho)
    ⟨j,hσ j⟩ hz

include hρ hb he ho in
theorem up_edge {z : ℂ} (hz : z ∈ (Q.h ⟨e,hσ e⟩).source) :
    up C e Q R hτ (Q.h ⟨e,hσ e⟩ z) = raiseNeck C e R hτ z := by
  rw [up_neck C e Q R hσ hτ hρ hb he ho e hz,expand,if_pos rfl]

include hρ hb he ho in
theorem recover_sphere {z : ℂ} (hz : core C.ρ z) :
    up C e Q R hτ (down C e Q R hσ (R.f (sphere C.S t (OnePoint.some z)))) =
      R.f (sphere C.S t (OnePoint.some z)) := by
  rw [down_f C e Q R hσ _ (sphere_of_core C e R hτ hz)]
  change up C e Q R hτ (Q.h ⟨e,hσ e⟩ (τ e.castSucc * z)) = _
  rw [up_edge C e Q R hσ hτ hρ hb he ho (sphere_mem C e Q hσ hτ hb he hz)]
  have h : τ e.castSucc * z / τ e.castSucc = z := mul_div_cancel_left₀ _ (hτ _)
  rw [raise_core C e R hτ (z := τ e.castSucc * z) (by rwa [h]),h]

include hρ hb he ho in
theorem recover_left (j : Fin C.δ) {z : ℂ} (hz : z ∈ (R.h ⟨j.castSucc,hτ _⟩).source) :
    up C e Q R hτ (down C e Q R hσ (R.h ⟨j.castSucc,hτ _⟩ z)) = R.h ⟨j.castSucc,hτ _⟩ z := by
  have hn := (patch_iff' C e R hτ _ _).mp hz
  rw [down_neck C e Q R hσ hτ hρ he ho _ hz,collapse_old,
    up_neck C e Q R hσ hτ hρ hb he ho j (lower_left C e Q hσ hρ hb he ho j hn)]
  by_cases h : j = e
  · subst j
    rw [expand,if_pos rfl]
    exact raise_left C e R hτ hn.2.2
  rw [expand,if_neg h]

include hρ hb he ho in
theorem recover_right {z : ℂ} (hz : z ∈ (R.h ⟨Fin.last C.δ,hτ _⟩).source) :
    up C e Q R hτ (down C e Q R hσ (R.h ⟨Fin.last C.δ,hτ _⟩ z)) = R.h ⟨Fin.last C.δ,hτ _⟩ z := by
  have hn := (patch_iff' C e R hτ _ _).mp hz
  rw [down_neck C e Q R hσ hτ hρ he ho _ hz,collapse_last,
    up_edge C e Q R hσ hτ hρ hb he ho (lower_right C e Q hσ hτ hρ hb he hn)]
  have h : τ e.castSucc * z / τ e.castSucc = z := mul_div_cancel_left₀ _ (hτ _)
  rw [raise_right C e R hτ hρ (mul_ne_zero (hτ _) hn.1) (by rw [h];exact hn.2.1),h]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

