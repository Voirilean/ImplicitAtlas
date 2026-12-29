import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaEqCons
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepPosBdR
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepPosBdCancel

/-!
Boundary closedness (`stepPos_bd_closed`) for the `.1` component of `W_k` (`1 ≤ k ≤ p`).
Combines `betaEq_cons_saturated_at`, `stepPos_bd_r_sum`, `stepPos_bd_u_sum`, and `stepPos_bd_cancel`.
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
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- `d_bd a_k = 0` for `1 ≤ k ≤ p`, via `betaEq_cons_saturated_at` and double-sum cancellation. -/
theorem stepPos_bd_closed
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (((virtualBd (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
      (c.data.units t (τ (Fin.last (p + 1))))).obj
      (pointK (closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
        (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))))).d (0 + 1) (0 + 1 + 1)).hom
      (stepSigma c.R k •
        ∑ s : {s : c.F.X.Strata t // s < tailFlag τ k (Nat.le_succ_of_le hkp) 0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
          localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2) = 0 := by
  let uTop := τ (Fin.last (p + 1))
  let σk := tailFlag τ k (Nat.le_succ_of_le hkp)
  have hcodk : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
  have hsatk : IsSaturated c t σk := isSaturated_tailFlag c t h τ hτ hc k (Nat.le_succ_of_le hkp)
  let xk := closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
    (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))
  simp only [map_smul, map_sum]
  suffices hsum0 : ∑ s : {s : c.F.X.Strata t // s < σk 0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
      (((virtualBd (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
        (c.data.units t uTop)).obj (pointK xk)).d (0 + 1) (0 + 1 + 1)).hom
        (localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2) =
      (0 : ((virtualBd (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
        (c.data.units t uTop)).obj (pointK xk)).X (0 + 1 + 1)) by
    rw [hsum0, smul_zero]
  have hterm : ∀ s : {s : c.F.X.Strata t // s < σk 0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
      (((virtualBd (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
        (c.data.units t uTop)).obj (pointK xk)).d (0 + 1) (0 + 1 + 1)).hom
        (localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2) =
      ((-1 : c.R) ^ k) •
        ((∑ r : {r : c.F.X.Strata t // r < s.1 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ r},
          pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨r.1, (r.2.1.trans s.2.1).le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
            (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) (r.2.1.trans s.2.1)
            (pointK (closedPt c t ((r.2.1.trans s.2.1).le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
              x.val.val r.2.2))
            (pointK xk) (pointK_compat _ _ _ rfl)
            ((r.1.codim : ℤ) - (σk 0).codim)
            (codim_dim t (r.2.1.trans s.2.1).le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
            (c.data.units t uTop)
            (2 - ((r.1.codim : ℤ) - (σk 0).codim)) (0 + 1 + 1) (by omega)
            ((((virtualRel (closedA c.data t ((r.2.1.trans s.2.1).le.trans
                (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R (c.data.units t uTop)).res
                (fullSupport _) (pointK (closedPt c t _ x.val.val r.2.2))
                (Set.subset_univ _)).f (2 - ((r.1.codim : ℤ) - (σk 0).codim))).hom
              (betaRelAt c t (consFlag r.1 (consFlag s.1 σk s.2.1) r.2.1) uTop
                (by simp [σk, uTop, consFlag_last, tailFlag_last])
                (fun H => by
                  have hst := FModule.Strata.codim_strictAnti (r.2.1.trans s.2.1)
                  have h0 := H.1; simp only [consFlag_zero] at h0; omega)
                (2 - ((r.1.codim : ℤ) - (σk 0).codim))
                (by simp only [consFlag_zero]; omega) β))) -
        (∑ u : {u : c.F.X.Strata t // s.1 < u ∧ u < σk 0},
          pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
            (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) s.2.1
            (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
              x.val.val s.2.2))
            (pointK xk) (pointK_compat _ _ _ rfl)
            ((s.1.codim : ℤ) - (σk 0).codim)
            (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
            (c.data.units t uTop)
            (2 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1 + 1) (by omega)
            ((((virtualRel (closedA c.data t (s.2.1.le.trans
                (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R (c.data.units t uTop)).res
                (fullSupport _) (pointK (closedPt c t _ x.val.val s.2.2))
                (Set.subset_univ _)).f (2 - ((s.1.codim : ℤ) - (σk 0).codim))).hom
              (betaRelAt c t (consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1) uTop
                (by simp [σk, uTop, consFlag_last, tailFlag_last])
                (fun H => by
                  have hst := FModule.Strata.codim_strictAnti s.2.1
                  have h0 := H.1; simp only [consFlag_zero] at h0; omega)
                (2 - ((s.1.codim : ℤ) - (σk 0).codim))
                (by simp only [consFlag_zero]; omega) β)))) := by
    intro s
    dsimp only [localPush]
    refine (pushBdy_d (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
      (t := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
      (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) s.2.1
      (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        x.val.val s.2.2))
      (pointK xk) (pointK_compat _ _ _ rfl)
      ((s.1.codim : ℤ) - (σk 0).codim)
      (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
      (c.data.units t uTop)
      (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _).trans ?_
    have hres_comm := (hom_comm_apply
      ((virtualRel (closedA c.data t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R
        (c.data.units t uTop)).res (fullSupport _)
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          x.val.val s.2.2))
        (Set.subset_univ _))
      (1 - ((s.1.codim : ℤ) - (σk 0).codim))
      (1 - ((s.1.codim : ℤ) - (σk 0).codim) + 1)
      (betaRelAt c t (consFlag s.1 σk s.2.1) uTop
        (by simp [σk, uTop, consFlag_last, tailFlag_last])
        (fun H => by
          have hst := FModule.Strata.codim_strictAnti s.2.1
          have h0 := H.1; simp only [consFlag_zero] at h0; omega)
        (1 - ((s.1.codim : ℤ) - (σk 0).codim))
        (by simp only [consFlag_zero]; omega) β)).symm
    refine (congrArg _ hres_comm).trans ?_
    have hbc := betaEq_cons_saturated_at c t h W β κ hβ σk uTop
      (tailFlag_last τ k (Nat.le_succ_of_le hkp)) hτ hsatk hcodk s.1 s.2.1
    let fPush := pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
      (t := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
      (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) s.2.1
      (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        x.val.val s.2.2))
      (pointK xk) (pointK_compat _ _ _ rfl)
      ((s.1.codim : ℤ) - (σk 0).codim)
      (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
      (c.data.units t uTop)
      (1 - ((s.1.codim : ℤ) - (σk 0).codim) + 1) (0 + 1 + 1) (by omega)
    let gRes := (((virtualRel (closedA c.data t (s.2.1.le.trans
        (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R (c.data.units t uTop)).res (fullSupport _)
      (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        x.val.val s.2.2))
      (Set.subset_univ _)).f (1 - ((s.1.codim : ℤ) - (σk 0).codim) + 1)).hom
    refine (congrArg fPush (congrArg gRes hbc)).trans ?_
    refine (comp_map_smul_sub_sum Finset.univ Finset.univ fPush gRes ((-1 : c.R) ^ k) _ _).trans ?_
    exact congrArg (((-1 : c.R) ^ k) • ·)
      (congrArg₂ (· - ·)
        (stepPos_bd_r_sum c t h τ hτ hc x β k hkp s)
        (stepPos_bd_u_sum c t h τ hτ hc x β k hkp s))
  exact (sum_congr_univ hterm).trans (stepPos_bd_cancel c t h τ hτ hc x β k hkp)

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
