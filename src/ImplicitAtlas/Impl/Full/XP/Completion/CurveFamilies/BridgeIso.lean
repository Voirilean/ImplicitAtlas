import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeInverse

/-! Every smoothing with all parameters nonzero has the expected normalization. -/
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


include hρ hb he ho in
theorem down_up : Function.LeftInverse (down C e Q R hσ) (up C e Q R hτ) := by
  intro y
  rcases Sew.reps Q y with h|⟨⟨j,hj⟩,h⟩
  · obtain ⟨x,hx,rfl⟩ := represents Q.f h
    rw [up_f C e Q R hτ _ hx,
      down_f C e Q R hσ _ ((same_outer C e Q R hσ hτ x).mpr hx)]
    rfl
  obtain ⟨z,hz,rfl⟩ := represents (Q.h ⟨j,hσ j⟩) h
  have hn := (patch_iff C Q hσ _ _).mp hz
  rw [up_neck C e Q R hσ hτ hρ hb he ho j hz]
  by_cases hje : j = e
  · subst j
    rw [expand,if_pos rfl]
    exact original_edge C e Q R hσ hτ hρ he ho hn
  rw [expand,if_neg hje]
  have hm := (patch_iff' C e R hτ j.castSucc z).mpr (by rw [ho j hje];exact hn)
  rw [down_neck C e Q R hσ hτ hρ he ho _ hm,collapse_old]

def smooth_iso : R.Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ Q.Y where
  toEquiv :=
    { toFun := down C e Q R hσ
      invFun := up C e Q R hτ
      left_inv := up_down C e Q R hσ hτ hρ hb he ho
      right_inv := down_up C e Q R hσ hτ hρ hb he ho }
  contMDiff_toFun := down_hol C e Q R hσ hτ hρ hb he ho
  contMDiff_invFun := up_hol C e Q R hσ hτ hρ hb he ho

theorem iso_old (x : Fib C.S t) (hx : x ∈ Q.f.source) :
    smooth_iso C e Q R hσ hτ hρ hb he ho (R.f (embed C.S t x)) = Q.f x :=
  down_f C e Q R hσ _ ((same_outer C e Q R hσ hτ x).mpr hx)

theorem iso_last :
    smooth_iso C e Q R hσ hτ hρ hb he ho (R.f (sphere C.S t s2)) =
      Q.h ⟨e,hσ e⟩ (τ e.castSucc) := by
  have hz : core C.ρ 1 := by
    have hp := C.H.pos
    constructor <;> simp only [inv_one,norm_one] <;> linarith
  have he' := down_f C e Q R hσ _ (sphere_of_core C e R hτ hz)
  change down C e Q R hσ (R.f (sphere C.S t s2)) =
    Q.h ⟨e,hσ e⟩ (τ e.castSucc * 1) at he'
  rw [mul_one] at he'
  exact he'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

