import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeIso
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeParameter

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


def νEquiv (b : C.B) (hσ : ∀ j, C.σ b j ≠ 0) : (C.Q b).Y ≃ C.F.fibre b :=
  Equiv.ofBijective (C.νfib b) ⟨by
    intro x y he
    rcases C.ν_eq b (congrArg Subtype.val he) with h | ⟨j,_,hj,_⟩
    · exact h
    · exact False.elim (hσ j hj), C.νfib_surj b⟩

theorem marked_pre (b : C.B) (j : Fin n) :
    C.νfib b ((C.Q b).f (show Fib C.S (C.t b) from C.q j)) = C.fmark b j :=
  Subtype.ext (C.ν_mark b j).2

theorem match_marked (b : C.B) (u : (plus C.S).B)
    {τ : Fin (C.δ+1) → ℂ} (R : Nrm (plus C.S) (ends C e) C.ρ u τ)
    (hσ : ∀ i, C.σ b i ≠ 0) (hτ : ∀ i, τ i ≠ 0) (hρ : C.ρ < 1)
    (hb : ∀ j, ‖τ j‖ < C.ρ ^ 2 / 4) (hu : u.val = (C.t b).val)
    (he : C.σ b e = τ e.castSucc * τ (Fin.last C.δ))
    (ho : ∀ i : Fin C.δ, i ≠ e → τ i.castSucc = C.σ b i) :
    ∃ Φ : R.Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ (C.Q b).Y,
      (∀ j : Fin n, Φ (R.f (show Fib (plus C.S) u from marked C j.castSucc)) =
        (C.Q b).f (show Fib C.S (C.t b) from C.q j)) ∧
      Φ (R.f (show Fib (plus C.S) u from marked C (Fin.last n))) =
        (C.Q b).h ⟨e,hσ e⟩ (τ e.castSucc) := by
  have hu' : u = C.t b := Subtype.ext hu
  subst u
  refine ⟨smooth_iso C e (C.Q b) R hσ hτ hρ hb he ho,?_,?_⟩
  · intro j
    rw [other_mark]
    exact iso_old C e (C.Q b) R hσ hτ hρ hb he ho _ (C.ν_mark b j).1
  rw [last_mark]
  exact iso_last C e (C.Q b) R hσ hτ hρ hb he ho


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

