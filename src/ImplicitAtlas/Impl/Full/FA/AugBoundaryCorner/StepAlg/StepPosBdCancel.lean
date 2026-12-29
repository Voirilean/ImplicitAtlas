import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Core

/-!
Double-sum cancellation (`stepPos_bd_cancel`) for `stepPos_bd_closed`.
Depends only on `Core` so it compiles in parallel with `BetaRel` and `BetaEqCons`.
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

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- Double-sum cancellation between the `r < s < σk 0` and `s < u < σk 0` sums. -/
theorem stepPos_bd_cancel
    (β : flagSum (bdDiag (c.coh t)) 0)
    (k : ℕ) (hkp : k ≤ p) :
    let uTop := τ (Fin.last (p + 1))
    let σk := tailFlag τ k (Nat.le_succ_of_le hkp)
    let xk := closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
      (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))
    (∑ s : {s : c.F.X.Strata t // s < σk 0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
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
                (by
                  have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
                  simp only [consFlag_zero]; omega) β))) -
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
                (by
                  have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
                  simp only [consFlag_zero]; omega) β))))) = 0 := by
  intro uTop σk xk
  apply sum_smul_sub
  refine sum_double_bij _ _
    { toFun := fun sr =>
        ⟨⟨sr.2.1, sr.2.2.1.trans sr.1.2.1, sr.2.2.2⟩, ⟨sr.1.1, sr.2.2.1, sr.1.2.1⟩⟩
      invFun := fun su =>
        ⟨⟨su.2.1, su.2.2.2, su.1.2.2.trans su.2.2.1.le⟩, ⟨su.1.1, su.2.2.1, su.1.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl)

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
