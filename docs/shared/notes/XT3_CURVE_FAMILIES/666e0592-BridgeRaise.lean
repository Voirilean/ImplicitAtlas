import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeCast

/-! In the inverse direction, split the old annulus into two new necks and
the central annulus in the sphere. The three formulas agree on overlaps. -/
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


def raiseNeck (z : ℂ) : R.Y :=
  if ‖τ e.castSucc / z‖ < C.ρ then R.h ⟨e.castSucc,hτ _⟩ z
  else if ‖z / τ e.castSucc‖ < C.ρ then R.h ⟨Fin.last C.δ,hτ _⟩ (z / τ e.castSucc)
  else R.f (sphere C.S t (OnePoint.some (z / τ e.castSucc)))

theorem raise_left {z : ℂ} (hz : ‖τ e.castSucc / z‖ < C.ρ) :
    raiseNeck C e R hτ z = R.h ⟨e.castSucc,hτ _⟩ z := by rw [raiseNeck,if_pos hz]

include hρ in
theorem raise_right {z : ℂ} (h0 : z ≠ 0) (hz : ‖z / τ e.castSucc‖ < C.ρ) :
    raiseNeck C e R hτ z = R.h ⟨Fin.last C.δ,hτ _⟩ (z / τ e.castSucc) := by
  have hl : ¬ ‖τ e.castSucc / z‖ < C.ρ := by
    intro h
    have h1 : τ e.castSucc / z * (z / τ e.castSucc) = 1 := by
      have ht := hτ e.castSucc
      field_simp
    have h2 := lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (lt_trans hz hρ).le)
      (lt_trans h hρ)
    rw [← norm_mul,h1,norm_one] at h2
    exact lt_irrefl _ h2
  rw [raiseNeck,if_neg hl,if_pos hz]

theorem raise_core {z : ℂ} (hz : core C.ρ (z / τ e.castSucc)) :
    raiseNeck C e R hτ z = R.f (sphere C.S t (OnePoint.some (z / τ e.castSucc))) := by
  have h₀ : z ≠ 0 := by
    intro h
    exact core_ne C.H.pos hz (by simp [h])
  have h₁ : C.ρ / 2 < ‖τ e.castSucc / z‖ := by simpa only [inv_div] using hz.2
  by_cases h : ‖τ e.castSucc / z‖ < C.ρ
  · have ht := hτ e.castSucc
    have he' := R.h_false ⟨e.castSucc,ht⟩ _ h₁ h
    have he₁ : τ e.castSucc / (τ e.castSucc / z) = z := by field_simp
    have he₂ : (τ e.castSucc / z)⁻¹ = z / τ e.castSucc := inv_div _ _
    change R.h ⟨e.castSucc,ht⟩ (τ e.castSucc / (τ e.castSucc / z)) =
      R.f (show Fib (plus C.S) t from
        (nodeChart (plus C.S) (ends C e (e.castSucc,false))).symm (τ e.castSucc / z)) at he'
    rw [ends_pole,node_inf,RiemannSphere.inv_coe,if_neg (div_ne_zero ht h₀),he₁,he₂] at he'
    exact (raise_left C e R hτ h).trans he'
  rw [raiseNeck,if_neg h]
  split_ifs with hh
  · have h' := R.h_true ⟨Fin.last C.δ,hτ _⟩ _ hz.1 hh
    change R.h ⟨Fin.last C.δ,hτ _⟩ (z / τ e.castSucc) =
      R.f (show Fib (plus C.S) t from
        (nodeChart (plus C.S) (ends C e (Fin.last C.δ,true))).symm (z / τ e.castSucc)) at h'
    rw [ends_zero,node_zero] at h'
    exact h'
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

