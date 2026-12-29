import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaRel

/-!
`BetaEq` projected onto saturated positive-length flags (`betaEq_saturated_pos`, `betaEq_saturated_pos_at`).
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

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- `BetaEq` projected onto a saturated flag `σ` of length `m ≥ 1` (`(σ 0).codim = m`):
`d(betaRel σ β) + (-1)^m • ∑_{s < σ 0} relBdy(betaRel (s :: σ) β) = 0`. -/
theorem betaEq_saturated_pos (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    {m : ℕ} (hm : 1 ≤ m) (σ : BarFlag (c.F.X.Strata t) m)
    (hσ_last : σ (Fin.last m) = c.top t h) (hsat : IsSaturated c t σ)
    (hcodim : (σ 0).codim = m) :
    have hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0) :=
      fun H => by have := H.1; omega
    ((((virtualRel (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t (σ (Fin.last m)))).obj (fullSupport _)).d 0 (0 + 1)).hom
        (betaRel c t σ hnot 0 (by omega) β)) +
      ((-1 : c.R) ^ m) •
        (∑ s : {s : c.F.X.Strata t // s < σ 0},
          relBdy (c.subB.atlas t (σ (Fin.last m))) (c.data.valid t (σ (Fin.last m))) c.R
            (t := ⟨s.1, s.2.le.trans (σ.monotone (Fin.zero_le (Fin.last m)))⟩)
            (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last m))⟩) s.2
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((s.1.codim : ℤ) - (σ 0).codim)
            (codim_dim t s.2.le (σ.monotone (Fin.zero_le (Fin.last m))))
            (c.data.units t (σ (Fin.last m)))
            (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
            (betaRel c t (consFlag s.1 σ s.2)
              (fun H => by
                have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
              (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β)) = 0 := by
  intro hnot
  have hcomp := congrArg (component (bdDiag (c.coh t)) (0 + 1) m σ) hβ
  rw [component_inclSum_eq_zero (bdDiag (c.coh t)) (c.top t h) (0 + 1) m σ hσ_last κ,
    map_sub, map_neg, component_flagD_saturated c t σ hsat β] at hcomp
  have hW0 : component (bdDiag (c.coh t)) (0 + 1) m σ
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) = 0 :=
    component_vertexInclAux_succ (bdDiag (c.coh t)) (c.top t h) (0 + 1) m hm σ _
  dsimp only [id] at hcomp
  rw [hW0, neg_zero, zero_sub, eq_comm, neg_eq_zero] at hcomp
  let φ : (flagValue (bdDiag (c.coh t)) σ).X (0 + 1 + (m : ℤ)) →ₗ[c.R]
      ((virtualRel (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t (σ (Fin.last m)))).obj (fullSupport _)).X (0 + 1) :=
    ((relV c.data t (σ.monotone (Fin.zero_le (Fin.last m)))).XIsoOfEq
      (show (0 : ℤ) + 1 + (m : ℤ) - ((σ 0).codim : ℤ) = 0 + 1 by omega)).hom.hom.comp
    (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last m))) hnot)).f
      (0 + 1 + (m : ℤ))).hom)
  have hφ := congrArg φ hcomp
  rw [φ.map_zero, map_add, map_smul, map_sum] at hφ
  have hdterm : φ (((flagValue (bdDiag (c.coh t)) σ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ))).hom
        (component (bdDiag (c.coh t)) 0 m σ β)) =
      (((virtualRel (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t (σ (Fin.last m)))).obj (fullSupport _)).d 0 (0 + 1)).hom
        (betaRel c t σ hnot 0 (by omega) β) :=
    comp_eqToHom_shiftCx_d (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last m))) hnot)
      (by omega) (by omega) _
  have hsum : ∀ s : {s : c.F.X.Strata t // s < σ 0},
      φ (((cofaceMap (bdDiag (c.coh t)) σ (consFlag s.1 σ s.2) s.2.le
          (by rw [consFlag_last])).f (0 + 1 + (m : ℤ))).hom
        (castX (flagValue (bdDiag (c.coh t)) (consFlag s.1 σ s.2)) (flag_succ_eq 0 m)
          (component (bdDiag (c.coh t)) 0 (m + 1) (consFlag s.1 σ s.2) β))) =
      relBdy (c.subB.atlas t (σ (Fin.last m))) (c.data.valid t (σ (Fin.last m))) c.R
        (t := ⟨s.1, s.2.le.trans (σ.monotone (Fin.zero_le (Fin.last m)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last m))⟩) s.2
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.1.codim : ℤ) - (σ 0).codim)
        (codim_dim t s.2.le (σ.monotone (Fin.zero_le (Fin.last m))))
        (c.data.units t (σ (Fin.last m)))
        (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
        (betaRel c t (consFlag s.1 σ s.2)
          (fun H => by
            have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
          (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β) :=
    fun s => coface_rel_eq_relBdy c t σ hnot s.1 s.2 _ (0 + 1) (by omega) (by omega) β
  rw [hdterm] at hφ
  simp_rw [hsum] at hφ
  have hmul := congrArg (fun z => ((-1 : c.R) ^ m) • z) hφ
  dsimp only at hmul
  rw [smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at hmul
  exact hmul

/-- Transported `betaEq_saturated_pos` at an explicit upper stratum `uTop = σ (Fin.last m)`. -/
theorem betaEq_saturated_pos_at (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    {m : ℕ} (hm : 1 ≤ m) (σ : BarFlag (c.F.X.Strata t) m)
    (uTop : c.F.X.Strata t) (hu : σ (Fin.last m) = uTop) (huTop : uTop = c.top t h)
    (hsat : IsSaturated c t σ) (hcodim : (σ 0).codim = m) :
    have hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0) :=
      fun H => by have := H.1; omega
    ((((virtualRel (closedA c.data t (hu ▸ σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t uTop)).obj (fullSupport _)).d 0 (0 + 1)).hom
        (betaRelAt c t σ uTop hu hnot 0 (by omega) β)) +
      ((-1 : c.R) ^ m) •
        (∑ s : {s : c.F.X.Strata t // s < σ 0},
          relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨s.1, s.2.le.trans (hu ▸ σ.monotone (Fin.zero_le (Fin.last m)))⟩)
            (s := ⟨σ 0, hu ▸ σ.monotone (Fin.zero_le (Fin.last m))⟩) s.2
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((s.1.codim : ℤ) - (σ 0).codim)
            (codim_dim t s.2.le (hu ▸ σ.monotone (Fin.zero_le (Fin.last m))))
            (c.data.units t uTop)
            (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
            (betaRelAt c t (consFlag s.1 σ s.2) uTop (by rw [consFlag_last, hu])
              (fun H => by
                have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
              (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β)) = 0 := by
  subst hu
  simpa only [betaRelAt_rfl] using
    betaEq_saturated_pos c t h W β κ hβ hm σ huTop hsat hcodim

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
