import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Core

/-!
Independent `r`-sum bijection and `u`-sum degree transport lemmas for `stepPos_bd_closed`.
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

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- `r`-sum bijection for `stepPos_bd_closed`: restricts the `r < s` sum to strata containing `x`. -/
theorem stepPos_bd_r_sum
    (β : flagSum (bdDiag (c.coh t)) 0)
    (k : ℕ) (hkp : k ≤ p)
    (s : {s : c.F.X.Strata t // s < tailFlag τ k (Nat.le_succ_of_le hkp) 0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s}) :
    let uTop := τ (Fin.last (p + 1))
    let σk := tailFlag τ k (Nat.le_succ_of_le hkp)
    let xk := closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
      (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))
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
    (∑ r : {r : c.F.X.Strata t // r < s.1},
      fPush (gRes
        (relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
          (t := ⟨r.1, r.2.le.trans (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))⟩)
          (s := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩) r.2
          (fullSupport _) (fullSupport _) (fullSupport_compat _)
          ((r.1.codim : ℤ) - s.1.codim)
          (codim_dim t r.2.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
          (c.data.units t uTop)
          (2 - ((r.1.codim : ℤ) - (σk 0).codim))
          (1 - ((s.1.codim : ℤ) - (σk 0).codim) + 1) (by omega)
          (betaRelAt c t (consFlag r.1 (consFlag s.1 σk s.2.1) r.2) uTop
            (by simp [σk, uTop, consFlag_last, tailFlag_last])
            (fun H => by
              have hst := FModule.Strata.codim_strictAnti (r.2.trans s.2.1)
              have h0 := H.1; simp only [consFlag_zero] at h0; omega)
            (2 - ((r.1.codim : ℤ) - (σk 0).codim))
            (by
              have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
              simp only [consFlag_zero]; omega) β)))) =
    (∑ r : {r : c.F.X.Strata t // r < s.1 ∧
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
              simp only [consFlag_zero]; omega) β))) := by
  intro uTop σk xk fPush gRes
  refine (Finset.sum_bij_ne_zero
    (fun (r : {r : c.F.X.Strata t // r < s.1 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ r}) _ _ =>
      (⟨r.1, r.2.1⟩ : {r : c.F.X.Strata t // r < s.1}))
    (fun _ _ _ => Finset.mem_univ _)
    (fun r1 _ _ r2 _ _ heq => by dsimp only at heq; exact Subtype.ext (Subtype.mk.inj heq))
    (fun r _ hne => ?_)
    (fun r _ _ => ?_)).symm
  · by_cases hxr : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ r.1
    · refine ⟨⟨r.1, r.2, hxr⟩, Finset.mem_univ _, ?_, rfl⟩
      intro h0
      apply hne
      exact (congrArg fPush (relBdy_res (c.subB.atlas t uTop) (c.data.valid t uTop) c.R r.2
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((r.1.codim : ℤ) - s.1.codim)
        (codim_dim t r.2.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
        (c.data.units t uTop)
        (pointK (closedPt c t ((r.2.trans s.2.1).le.trans
          (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val hxr))
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          x.val.val s.2.2))
        (pointK_compat _ _ _ rfl) (Set.subset_univ _) (Set.subset_univ _) _ _ _ _)).trans
        ((pushBdy_comp_relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2.1
          (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
            x.val.val s.2.2))
          (pointK xk) (pointK_compat _ _ _ rfl)
          ((s.1.codim : ℤ) - (σk 0).codim)
          (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          (c.data.units t uTop) r.2
          (pointK (closedPt c t ((r.2.trans s.2.1).le.trans
            (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val hxr))
          (pointK_compat _ _ _ rfl) (pointK_compat _ _ _ rfl)
          ((r.1.codim : ℤ) - s.1.codim) ((r.1.codim : ℤ) - (σk 0).codim)
          (codim_dim t r.2.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
          (codim_dim t (r.2.trans s.2.1).le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          (by omega) _ _ _ (by omega) (by omega) (by omega) _).trans h0)
    · exfalso
      apply hne
      let xs := closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val s.2.2
      exact (congrArg fPush (res_pointK_relBdy_eq_zero (c.subB.atlas t uTop)
        (c.data.valid t uTop) c.R r.2 ((r.1.codim : ℤ) - s.1.codim)
        (codim_dim t r.2.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
        (c.data.units t uTop) xs (by
          have hy : xs.val = ⟨x.val.val,
            s.2.2.trans (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))⟩ := rfl
          change ¬ (c.subB.atlas t uTop).baseStrata.level xs.val ≤ ⟨r.1, _⟩
          rw [hy, c.subB.baseStrata_eq]; exact hxr) _ _ _ _)).trans fPush.map_zero
  · exact (pushBdy_comp_relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2.1
      (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        x.val.val s.2.2))
      (pointK xk) (pointK_compat _ _ _ rfl)
      ((s.1.codim : ℤ) - (σk 0).codim)
      (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
      (c.data.units t uTop) r.2.1
      (pointK (closedPt c t ((r.2.1.trans s.2.1).le.trans
        (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val r.2.2))
      (pointK_compat _ _ _ rfl) (pointK_compat _ _ _ rfl)
      ((r.1.codim : ℤ) - s.1.codim) ((r.1.codim : ℤ) - (σk 0).codim)
      (codim_dim t r.2.1.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
      (codim_dim t (r.2.1.trans s.2.1).le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
      (by omega) _ _ _ (by omega) (by omega) (by omega) _).symm.trans
      (congrArg fPush (relBdy_res (c.subB.atlas t uTop) (c.data.valid t uTop) c.R r.2.1
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((r.1.codim : ℤ) - s.1.codim)
        (codim_dim t r.2.1.le (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))))
        (c.data.units t uTop)
        (pointK (closedPt c t ((r.2.1.trans s.2.1).le.trans
          (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val r.2.2))
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          x.val.val s.2.2))
        (pointK_compat _ _ _ rfl) (Set.subset_univ _) (Set.subset_univ _) _ _ _ _)).symm

/-- `u`-sum degree transport for `stepPos_bd_closed`. -/
theorem stepPos_bd_u_sum
    (β : flagSum (bdDiag (c.coh t)) 0)
    (k : ℕ) (hkp : k ≤ p)
    (s : {s : c.F.X.Strata t // s < tailFlag τ k (Nat.le_succ_of_le hkp) 0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s}) :
    let uTop := τ (Fin.last (p + 1))
    let σk := tailFlag τ k (Nat.le_succ_of_le hkp)
    let xk := closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
      (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))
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
    (∑ u : {u : c.F.X.Strata t // s.1 < u ∧ u < σk 0},
      fPush (gRes
        (betaRelAt c t (consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1) uTop
          (by simp [σk, uTop, consFlag_last, tailFlag_last])
          (fun H => by
            have hst := FModule.Strata.codim_strictAnti s.2.1
            have h0 := H.1; simp only [consFlag_zero] at h0; omega)
          (1 - ((s.1.codim : ℤ) - (σk 0).codim) + 1)
          (by
            have hkc : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
            simp only [consFlag_zero]; omega) β))) =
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
              simp only [consFlag_zero]; omega) β))) := by
  intro uTop σk xk fPush gRes
  have hcodk : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
  refine Finset.sum_congr rfl fun u _ => ?_
  have hqeq : (1 : ℤ) - ((s.1.codim : ℤ) - (σk 0).codim) + 1 =
      2 - ((s.1.codim : ℤ) - (σk 0).codim) := by omega
  have haux : ∀ (q1 q2 : ℤ) (hq : q1 = q2)
      (hq1 : (0 : ℤ) + ((k + 2 : ℕ) : ℤ) -
        ((consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1 0).codim : ℤ) = q1)
      (hq2 : (0 : ℤ) + ((k + 2 : ℕ) : ℤ) -
        ((consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1 0).codim : ℤ) = q2),
      pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
        (t := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
        (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) s.2.1
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          x.val.val s.2.2))
        (pointK xk) (pointK_compat _ _ _ rfl)
        ((s.1.codim : ℤ) - (σk 0).codim)
        (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        (c.data.units t uTop) q1 (0 + 1 + 1) (by simp only [consFlag_zero] at hq1; omega)
        ((((virtualRel (closedA c.data t (s.2.1.le.trans
            (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R (c.data.units t uTop)).res
            (fullSupport _) (pointK (closedPt c t _ x.val.val s.2.2))
            (Set.subset_univ _)).f q1).hom
          (betaRelAt c t (consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1) uTop
            (by simp [σk, uTop, consFlag_last, tailFlag_last])
            (fun H => by
              have hst := FModule.Strata.codim_strictAnti s.2.1
              have h0 := H.1; simp only [consFlag_zero] at h0; omega) q1 hq1 β)) =
      pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
        (t := ⟨s.1, s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩)
        (s := ⟨σk 0, tailFlag_le_last τ k (Nat.le_succ_of_le hkp)⟩) s.2.1
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          x.val.val s.2.2))
        (pointK xk) (pointK_compat _ _ _ rfl)
        ((s.1.codim : ℤ) - (σk 0).codim)
        (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        (c.data.units t uTop) q2 (0 + 1 + 1) (by simp only [consFlag_zero] at hq2; omega)
        ((((virtualRel (closedA c.data t (s.2.1.le.trans
            (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))) c.R (c.data.units t uTop)).res
            (fullSupport _) (pointK (closedPt c t _ x.val.val s.2.2))
            (Set.subset_univ _)).f q2).hom
          (betaRelAt c t (consFlag s.1 (consFlag u.1 σk u.2.2) u.2.1) uTop
            (by simp [σk, uTop, consFlag_last, tailFlag_last])
            (fun H => by
              have hst := FModule.Strata.codim_strictAnti s.2.1
              have h0 := H.1; simp only [consFlag_zero] at h0; omega) q2 hq2 β)) := by
    rintro _ _ rfl _ _; rfl
  exact haux _ _ hqeq _ _

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
