import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeUp

/-! Holomorphy on the original surface and the expanded necks. -/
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


include hσ hτ in
theorem higher_hol :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (higher C e R) Q.f.source :=
  R.f_hol.comp (embed_hol C.S t).contMDiffOn (fun x => (same_outer C e Q R hσ hτ x).mpr)

include hρ he ho in
theorem expand_hol (j : {i // σ i ≠ 0}) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (expand C e R hτ j.val) (Q.h j).source := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [Q.h_source] at hz
  have hn : neck C.ρ (σ j.val) z := (neck_iff C.H.pos).mpr hz
  by_cases h : j.val = e
  · rw [h] at hn ⊢
    have h' : expand C e R hτ e = raiseNeck C e R hτ := funext fun _ => if_pos rfl
    rw [h']
    exact raised_hol C e R hτ hρ he hn
  rw [← ho _ h] at hn
  have hm := (patch_iff' C e R hτ _ _).mpr hn
  have h' : expand C e R hτ j.val = R.h ⟨j.val.castSucc,hτ _⟩ := funext fun _ => if_neg h
  rw [h']
  exact (R.h_hol _).contMDiffAt ((R.h _).open_source.mem_nhds hm)

include hσ hρ hb he ho in
theorem up_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (up C e Q R hτ) :=
  Sew.hol C.H Q _ _ (up_left C e R hτ hb) (up_right C e R hτ hρ hb he ho)
    (higher_hol C e Q R hσ hτ) (expand_hol C e Q R hτ hρ he ho)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

