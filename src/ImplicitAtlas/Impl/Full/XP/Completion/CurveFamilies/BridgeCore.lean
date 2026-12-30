import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRanges

/-! The remaining sphere is an annulus in its affine coordinate. -/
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


open RiemannSphere

include hτ in
theorem core_of_sphere (s : RiemannSphere) (hs : sphere C.S t s ∈ R.f.source) :
    ∃ z : ℂ, s = OnePoint.some z ∧ Ann.core C.ρ z := by
  obtain ⟨h₁,h₂⟩ := (sphere_source C e R hτ _).mp hs
  have h₀ : ‖(0 : ℂ)‖ ≤ C.ρ / 2 := by rw [norm_zero]; exact (half_pos C.H.pos).le
  induction s using OnePoint.rec with
  | infty => exact (h₁ 0 h₀ (by simp [inv_coe])).elim
  | coe z =>
    have h : z ≠ 0 := fun he => h₂ 0 h₀ (congrArg OnePoint.some he.symm)
    refine ⟨z,rfl,lt_of_not_ge (fun hz => h₂ z hz rfl),lt_of_not_ge (fun hz => h₁ z⁻¹ hz ?_)⟩
    rw [inv_coe,if_neg (inv_ne_zero h),_root_.inv_inv]

include hτ in
theorem sphere_of_core {z : ℂ} (hz : Ann.core C.ρ z) :
    sphere C.S t (OnePoint.some z) ∈ R.f.source := by
  apply (sphere_source C e R hτ _).mpr
  constructor
  · intro w hw he
    rw [inv_coe] at he
    split_ifs at he with h
    · exact OnePoint.infty_ne_coe _ he
    have hwz : w⁻¹ = z := OnePoint.coe_injective he
    have hh := hz.2
    rw [← hwz,_root_.inv_inv] at hh
    exact not_lt.mpr hw hh
  intro w hw he
  exact not_lt.mpr hw ((OnePoint.coe_injective he).symm ▸ hz.1)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

