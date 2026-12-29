import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Core

/-!
Coface map identification on non-top `bdDiag` flags (`coface_rel_eq_relBdy`).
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

variable (c : GeomContext) (t : FlowTriple c.P)

/-- Coface map on `bdDiag` when `σ` is not a top pair equals `relBdy` on `betaRel`. -/
theorem coface_rel_eq_relBdy {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0))
    (s : c.F.X.Strata t) (hlt : s < σ 0)
    (q q' : ℤ) (hq : (0 : ℤ) + ((m + 1 : ℕ) : ℤ) - (s.codim : ℤ) = q)
    (hq' : (0 : ℤ) + 1 + (m : ℤ) - ((σ 0).codim : ℤ) = q')
    (β : flagSum (bdDiag (c.coh t)) 0) :
    have hnot' : ¬ ((consFlag s σ hlt 0).codim = 0 ∧
        (consFlag s σ hlt (Fin.last (m + 1))).codim = 0) :=
      fun H => by
        have := FModule.Strata.codim_strictAnti hlt
        have := H.1; simp at this; omega
    ((relV c.data t (σ.monotone (Fin.zero_le (Fin.last m)))).XIsoOfEq hq').hom.hom
      (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last m))) hnot)).f
          (0 + 1 + (m : ℤ))).hom
        (((cofaceMap (bdDiag (c.coh t)) σ (consFlag s σ hlt) hlt.le
            (by rw [consFlag_last])).f (0 + 1 + (m : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)) (flag_succ_eq 0 m)
            (component (bdDiag (c.coh t)) 0 (m + 1) (consFlag s σ hlt) β)))) =
      relBdy (c.subB.atlas t (σ (Fin.last m))) (c.data.valid t (σ (Fin.last m))) c.R
        (t := ⟨s, hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last m)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last m))⟩) hlt
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.codim : ℤ) - (σ 0).codim)
        (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last m))))
        (c.data.units t (σ (Fin.last m))) q q' (by omega)
        (betaRel c t (consFlag s σ hlt) hnot' q (by simpa using hq) β) := by
  intro hnot'
  have hcoface : cofaceMap (bdDiag (c.coh t)) σ (consFlag s σ hlt) hlt.le
      (by rw [consFlag_last]) =
      eqToHom (bdTerm_of_not c.data t _ hnot') ≫
        pushHom c.data t hlt.le (σ.monotone (Fin.zero_le (Fin.last m))) ≫
        eqToHom (bdTerm_of_not c.data t _ hnot).symm := by
    change bdMap c.data t _ _ hlt.le _ = _
    rw [bdMap, dif_neg hnot]
    unfold relMap
    have hext : extendMap c.data t (hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last m))))
        (le_of_eq (consFlag_last s σ hlt)) = 𝟙 _ := (c.coh t).extend_self _
    have hsh : AugmentedFlow.shiftMap (extendMap c.data t
        (hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last m))))
        (le_of_eq (consFlag_last s σ hlt))) (s.codim : ℤ) = 𝟙 _ := by
      rw [hext, AugmentedFlow.shiftMap_id]
    rw [hsh, pushMap, dif_neg hlt.ne]
    erw [Category.id_comp]
  rw [hcoface]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (congrArg _ (eqToHom_f_cancel (bdTerm_of_not c.data t _ hnot)
    (bdTerm_of_not c.data t _ hnot).symm _ _)).trans ?_
  have hcast : ∀ (a1 a2 : ℤ) (ha : a1 = a2)
      (z : (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)).X a1)
      (ha1 : a1 - ((consFlag s σ hlt 0).codim : ℤ) = q) (ha2 : a2 - ((σ 0).codim : ℤ) = q'),
      ((relV c.data t (σ.monotone (Fin.zero_le (Fin.last m)))).XIsoOfEq ha2).hom.hom
        (((pushHom c.data t hlt.le (σ.monotone (Fin.zero_le (Fin.last m)))).f a2).hom
          (((eqToHom (bdTerm_of_not c.data t _ hnot')).f a2).hom
            (castX (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)) ha z))) =
      relBdy (c.subB.atlas t (σ (Fin.last m))) (c.data.valid t (σ (Fin.last m))) c.R
        (t := ⟨s, hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last m)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last m))⟩) hlt
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.codim : ℤ) - (σ 0).codim)
        (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last m))))
        (c.data.units t (σ (Fin.last m))) q q' (by simp only [consFlag_zero] at ha1; omega)
        (((relV c.data t ((consFlag s σ hlt).monotone (Fin.zero_le (Fin.last (m + 1))))).XIsoOfEq
            ha1).hom.hom
          (((eqToHom (bdTerm_of_not c.data t _ hnot')).f a1).hom z)) := by
    rintro a1 _ rfl z ha1 ha2
    subst ha1; subst ha2
    exact (relBdy_fullSupport_eq_pushOp (c.subB.atlas t (σ (Fin.last m)))
      (c.data.valid t (σ (Fin.last m))) c.R hlt
      ((s.codim : ℤ) - (σ 0).codim) (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last m))))
      (c.data.units t (σ (Fin.last m))) _ _ (by simp only [consFlag_zero]; omega) _).symm
  exact hcast (0 + ((m + 1 : ℕ) : ℤ)) (0 + 1 + (m : ℤ)) (flag_succ_eq 0 m) _ (by simpa using hq) hq'

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
