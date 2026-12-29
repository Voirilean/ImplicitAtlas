import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepPosBd
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepPosRel

/-!
Step B (`stepPos_exists`): combines `stepPos_bd_closed` and `stepPos_rel_closed` to build
the local cone `0`-cycles `W_k` for `1 ≤ k ≤ p` with explicit `.1` and `.2` components.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.HA.PureGluingProof (exists_cycle)
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- Step B: Build `W_k` for `1 ≤ k ≤ p`, with explicit `.1` and `.2`. -/
theorem stepPos_exists
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ∃ Wk : (HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k (by omega))))))).cycles 0,
      (((HA.cone ((virtualBoundaryArrow
          (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
          (c.data.units t (τ (Fin.last (p + 1))))).app
          (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ k (by omega))))))).iCycles 0).hom Wk).1 =
        stepSigma c.R k •
          ∑ s : {s : c.F.X.Strata t // s < tailFlag τ k (by omega) 0 ∧
              (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
            localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2 ∧
      (((HA.cone ((virtualBoundaryArrow
          (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
          (c.data.units t (τ (Fin.last (p + 1))))).app
          (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ k (by omega))))))).iCycles 0).hom Wk).2 =
        (((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
            (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _)
            (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
              (x.val.property.trans (tailFlag_zero_le τ k (by omega)))))
            (Set.subset_univ _)).f 0).hom
          (betaRelAt c t (tailFlag τ k (by omega)) (τ (Fin.last (p + 1)))
            (tailFlag_last τ k (by omega))
            (fun H => by
              have hkc := tailFlag_codim c t h τ hτ hc k (by omega)
              have := H.1; omega)
            0 (by have hkc := tailFlag_codim c t h τ hτ hc k (by omega); omega) β) := by
  let uTop := τ (Fin.last (p + 1))
  let σk := tailFlag τ k (by omega)
  let xk := closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
    (x.val.property.trans (tailFlag_zero_le τ k (by omega)))
  let arrk := virtualBoundaryArrow (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
    (c.data.units t uTop)
  let a_k : ((virtualBd (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
      (c.data.units t uTop)).obj (pointK xk)).X (0 + 1) :=
    stepSigma c.R k •
      ∑ s : {s : c.F.X.Strata t // s < σk 0 ∧
          (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
        localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2
  let b_k : ((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
      (c.data.units t uTop)).obj (pointK xk)).X 0 :=
    (((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
        (c.data.units t uTop)).res (fullSupport _) (pointK xk) (Set.subset_univ _)).f 0).hom
      (betaRelAt c t σk uTop (tailFlag_last τ k (by omega))
        (fun H => by
          have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
          have := H.1; omega)
        0 (by have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (by omega); omega) β)
  have hcone_closed : ((HA.cone (arrk.app (pointK xk))).d 0 (0 + 1)).hom
      ((a_k, b_k) : (HA.cone (arrk.app (pointK xk))).X 0) = 0 :=
    cone_d_zero_of_closed (arrk.app (pointK xk)) a_k b_k
      (stepPos_bd_closed c t h τ hτ hc x W β κ hβ k hk1 hkp)
      (stepPos_rel_closed c t h τ hτ hc x W β κ hβ k hk1 hkp)
  obtain ⟨Wk, hWk_eq⟩ := exists_cycle (C := HA.cone (arrk.app (pointK xk))) 0
    ((a_k, b_k) : (HA.cone (arrk.app (pointK xk))).X 0) hcone_closed
  exact ⟨Wk, congrArg Prod.fst hWk_eq, congrArg Prod.snd hWk_eq⟩

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
