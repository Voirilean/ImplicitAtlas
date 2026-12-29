import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts
import ImplicitAtlas.Specs.Full.FA.AugCornerStepParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepValue

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts

private theorem tower (hCorner : StepCornerStatement)
    (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (p : ℕ) (τ : BarFlag (c.F.X.Strata t) (p + 1))
    (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
    (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))
    (hx_lev : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val = τ 0)
    (uLaw : ∀ {s : c.F.X.Strata t} (hs : s ≤ τ (Fin.last (p + 1))),
      GA.NormalProductLaws (closedA c.data t hs) c.R)
    (Wk : ∀ k : Fin (p + 1),
      (HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ k.1 (by omega))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ k.1 (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k.1 (by omega))))))).cycles 0)
    (hBase : ∀ uTop : GA.NormalProductLaws
        (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R,
      HasCornerBdValueAt c t (tailFlag_le_last τ 0 (by omega)) uTop
        (closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ 0 (by omega))))
        (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
        ((stepSign c t 0 : c.R) ⊗ₜ[ℤ]
          cornerSection c t h 0 (tailFlag τ 0 (by omega))
            ((tailFlag_last τ 0 (by omega)).trans hτ)
            ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ 0 (by omega))⟩)
        (Wk ⟨0, by omega⟩))
    (hStep : ∀ (k : ℕ) (hk : k < p),
      HasCornerBdDecomp c t
        (tailFlag_lt_step τ k (Nat.lt_succ_of_lt hk))
        (by
          rw [tailFlag_codim c t h τ hτ hc (k + 1) (Nat.succ_le_succ hk.le),
            tailFlag_codim c t h τ hτ hc k (Nat.le_trans hk.le (Nat.le_succ p))])
        (tailFlag_le_last τ k (Nat.le_trans hk.le (Nat.le_succ p)))
        (tailFlag_le_last τ (k + 1) (Nat.succ_le_succ hk.le))
        x.val.val
        (x.val.property.trans (tailFlag_zero_le τ (k + 1) (Nat.succ_le_succ hk.le)))
        (stepSigma c.R k)
        (Wk ⟨k, Nat.lt_succ_of_lt hk⟩)
        (Wk ⟨k + 1, Nat.succ_lt_succ hk⟩)) :
    ∀ (k : ℕ) (hk : k ≤ p),
      HasCornerBdValueAt c t (tailFlag_le_last τ k (by omega))
        (uLaw (tailFlag_le_last τ k (by omega)))
        (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k (by omega))))
        (x.val.property.trans (tailFlag_zero_le τ k (by omega)))
        ((stepSign c t k : c.R) ⊗ₜ[ℤ]
          cornerSection c t h k (tailFlag τ k (by omega))
            ((tailFlag_last τ k (by omega)).trans hτ)
            ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ k (by omega))⟩)
        (Wk ⟨k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact hBase _
  | succ k ih =>
    intro hk
    have hkp : k < p := by omega
    have hprev := ih (by omega)
    have hdecomp := hStep k hkp
    have hlt := tailFlag_lt_step τ k (by omega)
    have hcodim : (tailFlag τ (k + 1) (by omega) 0).codim =
        (tailFlag τ k (by omega) 0).codim + 1 := by
      rw [tailFlag_codim c t h τ hτ hc (k + 1) (by omega),
        tailFlag_codim c t h τ hτ hc k (by omega)]
    have hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val <
        tailFlag τ (k + 1) (by omega) 0 :=
      hx_lev.symm ▸ tailFlag_zero_lt τ (k + 1) hk
    have hC := hCorner c t (tailFlag τ (k + 1) (by omega) 0) (tailFlag τ k (by omega) 0)
      (τ (Fin.last (p + 1))) hlt hcodim
      (tailFlag_le_last τ k (by omega))
      (tailFlag_le_last τ (k + 1) (by omega))
      x.val.val hx_lt
      (uLaw (tailFlag_le_last τ k (by omega)))
      (uLaw (tailFlag_le_last τ (k + 1) (by omega)))
      (stepSign c t k : c.R)
      (cornerSection c t h k (tailFlag τ k (by omega))
        ((tailFlag_last τ k (by omega)).trans hτ))
      (stepSigma c.R k) (stepSigma_sq c.R k)
      (Wk ⟨k, by omega⟩) (Wk ⟨k + 1, by omega⟩)
      hdecomp hprev
    have hstep_eq :
        (stepSigma c.R k * (stepSign c t k : c.R)) ⊗ₜ[ℤ]
          c.ω.d t (tailFlag τ k (by omega) 0)
            (cornerSection c t h k (tailFlag τ k (by omega))
              ((tailFlag_last τ k (by omega)).trans hτ))
            (tailFlag τ (k + 1) (by omega) 0) hlt.le x.val.val hx_lt.le =
        (stepSign c t (k + 1) : c.R) ⊗ₜ[ℤ]
          cornerSection c t h (k + 1) (tailFlag τ (k + 1) (by omega))
            ((tailFlag_last τ (k + 1) (by omega)).trans hτ)
            ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ (k + 1) (by omega))⟩ :=
      congrArg₂ (· ⊗ₜ[ℤ] ·) (stepSign_succ c t k).symm
        (cornerSection_tailFlag_succ c t h τ hτ k (by omega) x.val.val hx_lt.le)
    exact HasCornerBdValueAt.congr hstep_eq hC

theorem proved : StepStatement := by
  intro c t h u W hW β κ hβ hCl p hp _hBody _hp1 τ hτ hc x hx u0
  rcases StepAlg.proved c t h u W hW β κ hβ hCl p hp τ hτ hc x hx with
    ⟨Wk, hBase, hStep, hLast⟩
  have hx_lev : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val = τ 0 := by
    let y : CornerSpace c.F.toFlowCategoryDiagram t (τ 0) := x.val
    have hy : (c.subB.atlas t (τ 0)).baseStrata.level y = ⟨τ 0, le_refl _⟩ := hx
    rw [c.subB.baseStrata_eq] at hy
    exact congrArg Subtype.val hy
  let uLaw : ∀ {s : c.F.X.Strata t} (hs : s ≤ τ (Fin.last (p + 1))),
      GA.NormalProductLaws (closedA c.data t hs) c.R :=
    fun _ => ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _ _ _
  have hWp := tower StepCorner.proved c t h p τ hτ hc x hx_lev uLaw Wk hBase hStep p le_rfl
  have hltp := tailFlag_zero_lt τ p le_rfl
  have hcodimp : (τ 0).codim = (tailFlag τ p (by omega) 0).codim + 1 := by
    rw [hc, tailFlag_codim c t h τ hτ hc p (by omega)]
  have hF := StepFinal.proved c t (τ 0) (tailFlag τ p (by omega) 0) (τ (Fin.last (p + 1)))
    hltp hcodimp (tailFlag_le_last τ p (by omega))
    (τ.monotone (Fin.zero_le (Fin.last (p + 1))))
    x hx
    (uLaw (tailFlag_le_last τ p (by omega)))
    u0 (stepSign c t p : c.R)
    (cornerSection c t h p (tailFlag τ p (by omega)) ((tailFlag_last τ p (by omega)).trans hτ))
    (stepSigma c.R p) (stepSigma_sq c.R p)
    (Wk ⟨p, by omega⟩) (cornerComponent c t (p + 1) _hp1 τ hc β)
    hLast hWp
  rcases hF with ⟨z, hz1, hz2⟩
  have hvalEq : (stepSigma c.R p * (stepSign c t p : c.R)) ⊗ₜ[ℤ]
        c.ω.d t (tailFlag τ p (by omega) 0)
          (cornerSection c t h p (tailFlag τ p (by omega))
            ((tailFlag_last τ p (by omega)).trans hτ))
          (τ 0) hltp.le x.val.val x.val.property =
      cornerSign c t (p + 1) • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h (p + 1) τ hτ x.val) := by
    have h1 : (stepSigma c.R p * (stepSign c t p : c.R)) ⊗ₜ[ℤ]
          c.ω.d t (tailFlag τ p (by omega) 0)
            (cornerSection c t h p (tailFlag τ p (by omega))
              ((tailFlag_last τ p (by omega)).trans hτ))
            (τ 0) hltp.le x.val.val x.val.property =
        (cornerSign c t (p + 1) : c.R) ⊗ₜ[ℤ] cornerSection c t h (p + 1) τ hτ x.val :=
      congrArg₂ (· ⊗ₜ[ℤ] ·) (stepSign_succ c t p).symm
        (cornerSection_tailFlag_top c t h τ hτ x.val.val x.val.property)
    rw [h1, ← zsmul_one, TensorProduct.smul_tmul']
  rw [hvalEq] at hz2
  refine Exists.intro z ?_
  constructor
  · with_reducible exact hz1
  · with_reducible exact hz2

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepValue
