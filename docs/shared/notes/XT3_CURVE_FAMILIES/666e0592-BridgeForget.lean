import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMatch
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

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


variable {Γ' : StableMarked g (n+1)} (D : Cfg g (n+1) Γ') (b : C.B) (w : D.B)
  (hσ : ∀ i, C.σ b i ≠ 0) (hτ : ∀ i, D.σ w i ≠ 0)
  (Φ : (D.Q w).Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ (C.Q b).Y)

def induced := (νEquiv D w hτ).symm.trans (Φ.toEquiv.trans (νEquiv C b hσ))

theorem induced_apply (x : (D.Q w).Y) :
    induced C D b w hσ hτ Φ (D.νfib w x) = C.νfib b (Φ x) := by
  change νEquiv C b hσ (Φ ((νEquiv D w hτ).symm (νEquiv D w hτ x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem induced_mark (j : Fin (n+1)) :
    induced C D b w hσ hτ Φ (D.fmark w j) =
      C.νfib b (Φ ((D.Q w).f (show Fib D.S (D.t w) from D.q j))) := by
  rw [← marked_pre,induced_apply]

include hσ hτ in
theorem forget_induced (h : stableRange g n)
    (hm : ∀ j : Fin n, Φ ((D.Q w).f (show Fib D.S (D.t w) from D.q j.castSucc)) =
      (C.Q b).f (show Fib C.S (C.t b) from C.q j)) (x : C.F.fibre b)
    (hx : C.ν b (Φ ((D.Q w).f (show Fib D.S (D.t w) from D.q (Fin.last n)))) = x.val) :
    forgetLast h (DMcoarsePoint _ (D.obj w)) =
      (Quotient.mk _ (⟨C.obj b,x⟩ : UniversalCurve (markedRelation g n)) : PointedClasses g n) := by
  let i : MarkedCurve.Iso (dropAux (n := n) (r := 1) (D.obj w).val) (C.obj b).val :=
    { lift := Φ
      hom := induced C D b w hσ hτ Φ
      hom_ν := induced_apply C D b w hσ hτ Φ
      hom_mark := fun j => by
        change induced C D b w hσ hτ Φ (D.fmark w j.castSucc) = C.fmark b j
        rw [induced_mark,hm,marked_pre] }
  let s : Stabilization (n := n) (r := 1) (D.obj w).val :=
    ⟨h,C.obj b,i.hom,Contraction.iso i⟩
  rw [forgetLast_apply h _ s]
  have he : induced C D b w hσ hτ Φ (D.fmark w (Fin.last n)) = x := by
    rw [induced_mark]
    exact Subtype.ext hx
  exact congrArg (fun y => (Quotient.mk _
    (⟨C.obj b,y⟩ : UniversalCurve (markedRelation g n)) : PointedClasses g n)) he


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

