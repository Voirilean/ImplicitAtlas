import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Tail

/-!
Multiplication by a coefficient `A(s, u₀, u₁)` maps the weighted section space along `u₀` into the
weighted section space along `u₁`.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology

theorem proved : FloerCoefficientMembership := by
  intro T p q k δ P₀ P₁ h₀ h₁ u₀ u₁ w₀ w₁ O hO hdiag A hA hconst hmem c₀ c₁ m hm hmk ξ
    hper hloc htail
  have hξ : ξ ∈ FloerModels.alongSet (floerDatum P₀ h₀ u₀ w₀) c₀ m := ⟨hper, hloc, htail⟩
  set g : PlaneCoord → T.E := fun y => ξ (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = ξ y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, ξ (y + n • planeDir 0) = ξ y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    show ξ (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      ξ (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1
    rw [neg_add, add_zsmul, neg_one_zsmul]
    abel
  have hgS := (FloerModels.alongSet_congr hξ hgf).1
  have hloc1 := local_sob P₀ P₁ h₀ h₁ u₀ u₁ w₀ w₁ O A hO (fun a b => hA a b) hmem hm hmk g
    hgS.2.1
  have hηp : Function.Periodic
      (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (g y)) (planeDir 0) := by
    intro y
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    show A ((y + planeDir 0) 1) (u₀.outward true (y + planeDir 0))
      (u₁.outward true (y + planeDir 0)) (g (y + planeDir 0)) = _
    rw [e1, outward_periodic u₀ true y, outward_periodic u₁ true y, hgp y]
  have hηg : (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (g y)) ∈
      FloerModels.alongSet (floerDatum P₁ h₁ u₁ w₁) c₁ m :=
    ⟨Eventually.of_forall hηp, hloc1, fun b =>
      tail_coeff P₀ P₁ h₀ h₁ u₀ u₁ w₀ w₁ O A hO hdiag (fun a b => hA a b) hconst c₀ c₁ hm hmk
        g hgp b (hgS.2.2 b) hloc1⟩
  have hη : ∀ᵐ y : PlaneCoord, A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y) =
      A (y 1) (u₀.outward true y) (u₁.outward true y) (g y) :=
    hgf.mono fun y hy => by rw [hy]
  exact (FloerModels.alongSet_congr hηg hη).1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient
