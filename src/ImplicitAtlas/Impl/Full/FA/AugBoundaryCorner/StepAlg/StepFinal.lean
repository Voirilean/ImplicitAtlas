import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaEqPos

/-!
Step C (`stepFinal_decomp`): establishes `HasCornerFinalDecomp` at `k = p`.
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
open ImplicitAtlas.Full.HA.PureGluingProof
  (exists_cycle d_iCycles_apply homologyπ_eq_zero_iff map_homologyπ iCycles_map)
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

/-- Step C: Final `HasCornerFinalDecomp` at `k = p`. -/
theorem stepFinal_decomp
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    (hx : (c.subB.atlas t (τ 0)).baseStrata.level x.val = ⟨τ 0, le_refl _⟩)
    (Wp : (HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ p (by omega))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ p (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ p (by omega))))))).cycles 0)
    (hWp_fst : (((HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ p (by omega))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ p (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ p (by omega))))))).iCycles 0).hom Wp).1 =
      stepSigma c.R p •
        ∑ s : {s : c.F.X.Strata t // s < tailFlag τ p (by omega) 0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
          localPush c t h τ hτ hc x β p le_rfl s.1 s.2.1 s.2.2) :
    HasCornerFinalDecomp c t (tailFlag_zero_lt τ p le_rfl)
      (by rw [hc, tailFlag_codim c t h τ hτ hc p (by omega)])
      (tailFlag_le_last τ p (by omega))
      (τ.monotone (Fin.zero_le (Fin.last (p + 1)))) x
      (stepSigma c.R p) Wp (cornerComponent c t (p + 1) (by omega) τ hc β) := by
  let uTop := τ (Fin.last (p + 1))
  let sp := tailFlag τ p (by omega) 0
  have hlt_top : τ 0 < sp := tailFlag_zero_lt τ p le_rfl
  have hlevel_x : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val = τ 0 := by
    have h1 := congrArg Subtype.val hx
    simpa [c.subB.baseStrata_eq] using h1
  have hcons_top : consFlag (τ 0) (tailFlag τ p (by omega)) hlt_top = τ := by
    have hsucc : (Fin.succOrderEmb (p + 1)).trans τ = tailFlag τ p (by omega) := by
      simpa [tailFlag_full] using tailFlag_succ τ p le_rfl
    ext j
    refine Fin.cases rfl (fun j' => ?_) j
    exact (DFunLike.congr_fun hsucc j').symm
  let x_bot := closedPt c t (τ.monotone (Fin.zero_le (Fin.last (p + 1)))) x.val.val x.val.property
  let y_loc := (((virtualRel (closedA c.data t (τ.monotone (Fin.zero_le (Fin.last (p + 1))))) c.R
      (c.data.units t uTop)).res (fullSupport _) (pointK x_bot) (Set.subset_univ _)).f 0).hom
    (cornerComponent c t (p + 1) (by omega) τ hc β)
  have hy_closed : (((virtualRel (closedA c.data t (τ.monotone (Fin.zero_le (Fin.last (p + 1)))))
      c.R (c.data.units t uTop)).obj (pointK x_bot)).d 0 (0 + 1)).hom y_loc = 0 := by
    rw [← hom_comm_apply
      ((virtualRel (closedA c.data t (τ.monotone (Fin.zero_le (Fin.last (p + 1))))) c.R
        (c.data.units t uTop)).res (fullSupport _) (pointK x_bot) (Set.subset_univ _))]
    have hbeq := betaEq_saturated_pos c t h W β κ hβ (by omega) τ hτ
      (by simpa [tailFlag_full] using isSaturated_tailFlag c t h τ hτ hc (p + 1) le_rfl) hc
    refine lin_map_add_smul_sum_eq_zero Finset.univ
      ((((virtualRel (closedA c.data t (τ.monotone (Fin.zero_le (Fin.last (p + 1))))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _) (pointK x_bot)
        (Set.subset_univ _)).f (0 + 1)).hom)
      _ _ _ hbeq fun r _ => ?_
    exact res_pointK_relBdy_eq_zero (c.subB.atlas t (τ (Fin.last (p + 1))))
      (c.data.valid t (τ (Fin.last (p + 1)))) c.R r.2
      ((r.1.codim : ℤ) - (τ 0).codim)
      (codim_dim t r.2.le (τ.monotone (Fin.zero_le (Fin.last (p + 1)))))
      (c.data.units t (τ (Fin.last (p + 1)))) x_bot (by
        let y : CornerSpace c.F.toFlowCategoryDiagram t (τ (Fin.last (p + 1))) := x_bot.val
        change ¬ (c.subB.atlas t (τ (Fin.last (p + 1)))).baseStrata.level y ≤ ⟨r.1, _⟩
        rw [c.subB.baseStrata_eq]
        change ¬ (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ r.1
        rw [hlevel_x]
        exact not_le_of_gt r.2)
      (1 - ((r.1.codim : ℤ) - (τ 0).codim)) (0 + 1) (by omega) _
  obtain ⟨ztop, hztop_eq⟩ := exists_cycle 0 y_loc hy_closed
  refine ⟨⟨ztop, hztop_eq, ?_⟩⟩
  rw [hWp_fst, hztop_eq]
  congr 1
  let s_only : {s : c.F.X.Strata t // s < sp ∧
      (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s} :=
    ⟨τ 0, hlt_top, x.val.property⟩
  rw [Finset.sum_eq_single s_only]
  · have hdeg : (1 : ℤ) - (((τ 0).codim : ℤ) - (tailFlag τ p (by omega) 0).codim) = 0 := by
      have := tailFlag_codim c t h τ hτ hc p (by omega); omega
    dsimp only [localPush, s_only, y_loc]
    have haux : ∀ (η : BarFlag (c.F.X.Strata t) (p + 1)) (hη : η = τ)
        (hη_last : η (Fin.last (p + 1)) = τ (Fin.last (p + 1)))
        (hlt_η : η 0 < tailFlag τ p (by omega) 0)
        (hxs_η : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ η 0)
        (hnot_η : ¬ ((η 0).codim = 0 ∧ (η (Fin.last (p + 1))).codim = 0))
        (q : ℤ) (hq : q = 0)
        (hq_η : (0 : ℤ) + ((p + 1 : ℕ) : ℤ) - ((η 0).codim : ℤ) = q)
        (hdeg_η : 0 + 1 = q + (((η 0).codim : ℤ) - (tailFlag τ p (by omega) 0).codim)),
        pushBdy (c.subB.atlas t (τ (Fin.last (p + 1)))) (c.data.valid t (τ (Fin.last (p + 1)))) c.R
          (t := ⟨η 0, hlt_η.le.trans (tailFlag_le_last τ p (by omega))⟩)
          (s := ⟨tailFlag τ p (by omega) 0, tailFlag_le_last τ p (by omega)⟩) hlt_η
          (pointK (closedPt c t (hlt_η.le.trans (tailFlag_le_last τ p (by omega))) x.val.val hxs_η))
          (pointK (closedPt c t (tailFlag_le_last τ p (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ p (by omega)))))
          (pointK_compat _ _ _ rfl)
          (((η 0).codim : ℤ) - (tailFlag τ p (by omega) 0).codim)
          (codim_dim t hlt_η.le (tailFlag_le_last τ p (by omega)))
          (c.data.units t (τ (Fin.last (p + 1)))) q (0 + 1) hdeg_η
          ((((virtualRel (closedA c.data t (hlt_η.le.trans (tailFlag_le_last τ p (by omega)))) c.R
              (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _)
              (pointK (closedPt c t (hlt_η.le.trans (tailFlag_le_last τ p (by omega)))
                x.val.val hxs_η))
              (Set.subset_univ _)).f q).hom
            (betaRelAt c t η (τ (Fin.last (p + 1))) hη_last hnot_η q hq_η β)) =
        pushBdy (c.subB.atlas t (τ (Fin.last (p + 1)))) (c.data.valid t (τ (Fin.last (p + 1)))) c.R
          (t := ⟨τ 0, τ.monotone (Fin.zero_le (Fin.last (p + 1)))⟩)
          (s := ⟨tailFlag τ p (by omega) 0, tailFlag_le_last τ p (by omega)⟩) hlt_top
          (pointK x_bot)
          (pointK (closedPt c t (tailFlag_le_last τ p (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ p (by omega)))))
          (pointK_compat _ _ _ rfl)
          (((τ 0).codim : ℤ) - (tailFlag τ p (by omega) 0).codim)
          (codim_dim t hlt_top.le (tailFlag_le_last τ p (by omega)))
          (c.data.units t (τ (Fin.last (p + 1)))) 0 (0 + 1) (by omega)
          ((((virtualRel (closedA c.data t (τ.monotone (Fin.zero_le (Fin.last (p + 1))))) c.R
              (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _) (pointK x_bot)
              (Set.subset_univ _)).f 0).hom
            (cornerComponent c t (p + 1) (by omega) τ hc β)) := by
      rintro _ rfl _ _ _ _ _ rfl _ _
      exact congrArg _ (congrArg _ (by rw [betaRelAt_rfl, betaRel_eq_cornerComponent]))
    exact haux (consFlag (τ 0) (tailFlag τ p (by omega)) hlt_top) hcons_top
      (by rw [consFlag_last, tailFlag_last]) hlt_top x.val.property
      (fun H => by
        have hst := FModule.Strata.codim_strictAnti hlt_top
        have h0 := H.1; simp only [consFlag_zero] at h0; omega)
      (1 - (((τ 0).codim : ℤ) - (tailFlag τ p (by omega) 0).codim)) hdeg _
      (by simp only [consFlag_zero]; omega)
  · intro s _ hne
    exfalso
    apply hne
    apply Subtype.ext
    have hle : τ 0 ≤ s.1 := le_of_eq_of_le hlevel_x.symm s.2.2
    by_contra hne'
    have hlt1 : τ 0 < s.1 := lt_of_le_of_ne hle (Ne.symm hne')
    have hc1 := FModule.Strata.codim_strictAnti hlt1
    have hc2 := FModule.Strata.codim_strictAnti s.2.1
    have hcp := tailFlag_codim c t h τ hτ hc p (by omega)
    dsimp only [sp] at hc2
    omega
  · intro hmem; exact absurd (Finset.mem_univ s_only) hmem

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
