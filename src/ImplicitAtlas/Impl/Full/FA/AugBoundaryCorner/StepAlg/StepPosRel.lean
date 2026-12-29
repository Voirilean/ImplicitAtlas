import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaEqPos

/-!
Relative-component cone closedness (`stepPos_rel_closed`) for `W_k` (`1 ≤ k ≤ p`).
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

/-- `arrow a_k + d_rel b_k = 0` for `1 ≤ k ≤ p`, via `pushBdy_arrow` + `relBdy_res` +
`betaEq_saturated_pos_at`. -/
theorem stepPos_rel_closed
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ((((virtualBoundaryArrow (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))))).f (0 + 1)).hom
      (stepSigma c.R k •
        ∑ s : {s : c.F.X.Strata t // s < tailFlag τ k (Nat.le_succ_of_le hkp) 0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
          localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2)) +
    (((virtualRel (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).obj
        (pointK (closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))))).d 0 (0 + 1)).hom
      ((((virtualRel (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
          (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _)
          (pointK (closedPt c t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp)))))
          (Set.subset_univ _)).f 0).hom
        (betaRelAt c t (tailFlag τ k (Nat.le_succ_of_le hkp)) (τ (Fin.last (p + 1)))
          (tailFlag_last τ k (Nat.le_succ_of_le hkp))
          (fun H => by
            have hkc := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp)
            have := H.1; omega)
          0 (by have hkc := tailFlag_codim c t h τ hτ hc k (Nat.le_succ_of_le hkp); omega) β)) = 0 := by
  let uTop := τ (Fin.last (p + 1))
  let σk := tailFlag τ k (by omega)
  have hcodk : (σk 0).codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
  have hsatk : IsSaturated c t σk := isSaturated_tailFlag c t h τ hτ hc k (by omega)
  have hnotk : ¬ ((σk 0).codim = 0 ∧ (σk (Fin.last k)).codim = 0) :=
    fun H => by have := H.1; omega
  let xk := closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
    (x.val.property.trans (tailFlag_zero_le τ k (by omega)))
  let arrk := virtualBoundaryArrow (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
    (c.data.units t uTop)
  have hsigk : stepSigma c.R k = (-1 : c.R) ^ k := by
    cases k with
    | zero => omega
    | succ k' => rfl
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
      (betaRelAt c t σk uTop (tailFlag_last τ k (by omega)) hnotk 0 (by omega) β)
  let resRel := (((virtualRel (closedA c.data t (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) c.R
      (c.data.units t uTop)).res (fullSupport _) (pointK xk) (Set.subset_univ _)).f (0 + 1)).hom
  have ha_arr : ((arrk.app (pointK xk)).f (0 + 1)).hom a_k =
      resRel
        (((-1 : c.R) ^ k) •
          ∑ s : {s : c.F.X.Strata t // s < σk 0},
            relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
              (t := ⟨s.1, s.2.le.trans (tailFlag_le_last τ k (by omega))⟩)
              (s := ⟨σk 0, tailFlag_le_last τ k (by omega)⟩) s.2
              (fullSupport _) (fullSupport _) (fullSupport_compat _)
              ((s.1.codim : ℤ) - (σk 0).codim)
              (codim_dim t s.2.le (tailFlag_le_last τ k (by omega)))
              (c.data.units t uTop)
              (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega)
              (betaRelAt c t (consFlag s.1 σk s.2) uTop
                (by rw [consFlag_last, tailFlag_last])
                (fun H => by
                  have hst := FModule.Strata.codim_strictAnti s.2
                  have h0 := H.1; simp only [consFlag_zero] at h0; omega)
                (1 - ((s.1.codim : ℤ) - (σk 0).codim))
                (by simp only [consFlag_zero]; omega) β)) := by
    let arrF := ((arrk.app (pointK xk)).f (0 + 1)).hom
    have ha_eq : ((arrk.app (pointK xk)).f (0 + 1)).hom a_k =
        arrF (((-1 : c.R) ^ k) • ∑ s : {s : c.F.X.Strata t // s < σk 0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
          localPush c t h τ hτ hc x β k hkp s.1 s.2.1 s.2.2) :=
      congrArg arrF (congrArg (· • _) hsigk)
    refine ha_eq.trans ?_
    refine (lin_map_smul_sum Finset.univ arrF _ _).trans ?_
    refine (congrArg (((-1 : c.R) ^ k) • ·) ?_).trans
      (lin_map_smul_sum Finset.univ resRel _ _).symm
    refine Finset.sum_bij_ne_zero
      (fun (s : {s : c.F.X.Strata t // s < σk 0 ∧
          (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s}) _ _ =>
        (⟨s.1, s.2.1⟩ : {s : c.F.X.Strata t // s < σk 0}))
      (fun _ _ _ => Finset.mem_univ _)
      (fun s1 _ _ s2 _ _ heq => by dsimp only at heq; exact Subtype.ext (Subtype.mk.inj heq))
      (fun s _ hne => ?_)
      (fun s _ _ => ?_)
    · by_cases hxs : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s.1
      · refine ⟨⟨s.1, s.2, hxs⟩, Finset.mem_univ _, ?_, rfl⟩
        intro h0
        apply hne
        exact (relBdy_res (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2
          (fullSupport _) (fullSupport _) (fullSupport_compat _)
          ((s.1.codim : ℤ) - (σk 0).codim) (codim_dim t s.2.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          (c.data.units t uTop)
          (pointK (closedPt c t (s.2.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val hxs))
          (pointK xk) (pointK_compat _ _ _ rfl) (Set.subset_univ _) (Set.subset_univ _)
          (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _).trans
          ((pushBdy_arrow (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2
            (pointK (closedPt c t (s.2.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val hxs))
            (pointK xk) (pointK_compat _ _ _ rfl)
            ((s.1.codim : ℤ) - (σk 0).codim) (codim_dim t s.2.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
            (c.data.units t uTop) (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _).symm.trans h0)
      · exfalso
        apply hne
        exact res_pointK_relBdy_eq_zero (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2
          ((s.1.codim : ℤ) - (σk 0).codim) (codim_dim t s.2.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          (c.data.units t uTop) xk (by
            have hy : xk.val = ⟨x.val.val,
              (x.val.property.trans (tailFlag_zero_le τ k (Nat.le_succ_of_le hkp))).trans
                (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))⟩ := rfl
            change ¬ (c.subB.atlas t uTop).baseStrata.level xk.val ≤ ⟨s.1, _⟩
            rw [hy, c.subB.baseStrata_eq]; exact hxs)
          (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _
    · exact (pushBdy_arrow (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2.1
        (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val s.2.2))
        (pointK xk) (pointK_compat _ _ _ rfl)
        ((s.1.codim : ℤ) - (σk 0).codim) (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
        (c.data.units t uTop) (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _).trans
        (relBdy_res (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2.1
          (fullSupport _) (fullSupport _) (fullSupport_compat _)
          ((s.1.codim : ℤ) - (σk 0).codim) (codim_dim t s.2.1.le (tailFlag_le_last τ k (Nat.le_succ_of_le hkp)))
          (c.data.units t uTop)
          (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (Nat.le_succ_of_le hkp))) x.val.val s.2.2))
          (pointK xk) (pointK_compat _ _ _ rfl) (Set.subset_univ _) (Set.subset_univ _)
          (1 - ((s.1.codim : ℤ) - (σk 0).codim)) (0 + 1) (by omega) _).symm
  have hb_d : (((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
      (c.data.units t uTop)).obj (pointK xk)).d 0 (0 + 1)).hom b_k =
      resRel
        ((((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
          (c.data.units t uTop)).obj (fullSupport _)).d 0 (0 + 1)).hom
          (betaRelAt c t σk uTop (tailFlag_last τ k (by omega)) hnotk 0 (by omega) β)) :=
    (hom_comm_apply ((virtualRel (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
      (c.data.units t uTop)).res (fullSupport _) (pointK xk) (Set.subset_univ _))
      0 (0 + 1) (betaRelAt c t σk uTop (tailFlag_last τ k (by omega)) hnotk 0 (by omega) β)).symm
  exact add_res_eq_zero resRel ha_arr hb_d
    (betaEq_saturated_pos_at c t h W β κ hβ hk1 σk uTop (tailFlag_last τ k (by omega)) hτ
      hsatk hcodk)

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
