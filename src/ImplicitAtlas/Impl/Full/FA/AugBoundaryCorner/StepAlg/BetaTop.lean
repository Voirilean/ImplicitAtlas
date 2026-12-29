import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Core

/-!
Top-stratum `BetaEq` projection (`betaEq_top`), base-case `HasCornerBdValueAt` transport,
and `resBd_pushBdy_eq_localPush`.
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

section BetaTop

variable (c : GeomContext) (t : FlowTriple c.P)

/-- `bdFlag` at `b.codim = 0` agrees with `pushBdy` on `fullSupport _`. -/
theorem bdFlag_eq_pushBdy {a b u : c.F.X.Strata t} (hab : a < b) (hbu : b ≤ u) (hb : b.codim = 0)
    (q q' : ℤ) (hq : q' = q + ((a.codim : ℤ) - b.codim))
    (z : ((virtualRel (closedA c.data t (hab.le.trans hbu)) c.R
      (c.data.units t u)).obj (fullSupport _)).X q) :
    bdFlag c.data t hab hbu hb q q' (by omega) z =
      pushBdy (c.subB.atlas t u) (c.data.valid t u) c.R
        (t := ⟨a, hab.le.trans hbu⟩) (s := ⟨b, hbu⟩) hab
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((a.codim : ℤ) - b.codim) (codim_dim t hab.le hbu)
        (c.data.units t u) q q' hq z := by
  have hk : (a.codim : ℤ) = (a.codim : ℤ) - b.codim := by omega
  have haux : ∀ (k1 k2 : ℤ) (hk12 : k1 = k2)
      (hdim : (c.subB.atlas t u).baseStrata.dim ⟨b, hbu⟩ =
        (c.subB.atlas t u).baseStrata.dim ⟨a, hab.le.trans hbu⟩ + k2)
      (e1 : q' = q + k1) (e2 : q' = q + k2),
      flagShift (relDiagram (closedA c.data t (hab.le.trans hbu)) c.R
          (c.data.units t u) (fullSupport _))
        (bdDiagram (closedA c.data t hbu) c.R (c.data.units t u) (fullSupport _)) k1
        (fun I J _ m m' e =>
          regradeShift (fun i => ((fixStratumBdy (c.subB.atlas t u) (c.data.valid t u)
            (t := ⟨a, hab.le.trans hbu⟩) (s := ⟨b, hbu⟩) hab I J c.R (fullSupport _)).f i).hom)
            ((c.subB.atlas t u).baseStrata.dim ⟨a, hab.le.trans hbu⟩ +
              (GA.dimE (c.subB.atlas t u).atlas.lab Finset.univ : ℤ))
            ((c.subB.atlas t u).baseStrata.dim ⟨b, hbu⟩ +
              (GA.dimE (c.subB.atlas t u).atlas.lab Finset.univ : ℤ)) m m' (by omega)) q q' e1 z =
      flagShift (relDiagram (closedA c.data t (hab.le.trans hbu)) c.R
          (c.data.units t u) (fullSupport _))
        (bdDiagram (closedA c.data t hbu) c.R (c.data.units t u) (fullSupport _)) k2
        (fun I J _ m m' e =>
          pushBdyVert (c.subB.atlas t u) (c.data.valid t u) c.R
            (t := ⟨a, hab.le.trans hbu⟩) (s := ⟨b, hbu⟩) hab
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            k2 hdim I J m m' e) q q' e2 z := by
    rintro k1 _ rfl hdim e1 e2
    rfl
  exact haux (a.codim : ℤ) ((a.codim : ℤ) - b.codim) hk (codim_dim t hab.le hbu) (by omega) hq

/-- Coface map on `bdDiag` for `m = 0` (`(σ 0).codim = 0`) equals `pushBdy` on `betaRel`. -/
theorem coface_top_eq_pushBdy (σ : BarFlag (c.F.X.Strata t) 0) (htop : (σ 0).codim = 0)
    (s : c.F.X.Strata t) (hlt : s < σ 0) (β : flagSum (bdDiag (c.coh t)) 0) :
    ((bdV c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))).XIsoOfEq
        (show (0 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 0 + 1 by simp)).hom.hom
      (((eqToHom (bdTerm_top c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))
          ⟨htop, htop⟩)).f (0 + 1 + ((0 : ℕ) : ℤ))).hom
        (((cofaceMap (bdDiag (c.coh t)) σ (consFlag s σ hlt) hlt.le
            (by rw [consFlag_last])).f (0 + 1 + ((0 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)) (flag_succ_eq 0 0)
            (component (bdDiag (c.coh t)) 0 1 (consFlag s σ hlt) β)))) =
      pushBdy (c.subB.atlas t (σ (Fin.last 0))) (c.data.valid t (σ (Fin.last 0))) c.R
        (t := ⟨s, hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last 0))⟩) hlt
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.codim : ℤ) - (σ 0).codim)
        (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last 0))))
        (c.data.units t (σ (Fin.last 0)))
        (1 - ((s.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
        (betaRel c t (consFlag s σ hlt) (fun H => by
          have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega)
          (1 - ((s.codim : ℤ) - (σ 0).codim)) (by simp; omega) β) := by
  have hnot : ¬ ((consFlag s σ hlt 0).codim = 0 ∧ (consFlag s σ hlt (Fin.last 1)).codim = 0) :=
    fun H => by have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega
  have hnot_pair : ¬ IsTopPair s ((consFlag s σ hlt) (Fin.last 1)) := by
    simpa [IsTopPair] using hnot
  have htop_pair : IsTopPair (σ 0) (σ (Fin.last 0)) := ⟨htop, htop⟩
  have hcoface : cofaceMap (bdDiag (c.coh t)) σ (consFlag s σ hlt) hlt.le
      (by rw [consFlag_last]) =
      eqToHom (bdTerm_of_not c.data t _ hnot) ≫
        bdPush c.data t hlt (σ.monotone (Fin.zero_le (Fin.last 0))) htop ≫
        eqToHom (bdTerm_top c.data t _ htop_pair).symm := by
    change bdMap c.data t _ _ hlt.le _ = _
    rw [bdMap, dif_pos htop_pair, dif_neg hnot_pair]
    have hext : extendMap c.data t (hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0))))
        (le_of_eq (consFlag_last s σ hlt)) = 𝟙 _ := (c.coh t).extend_self _
    have hsh : AugmentedFlow.shiftMap (extendMap c.data t
        (hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0))))
        (le_of_eq (consFlag_last s σ hlt))) (s.codim : ℤ) = 𝟙 _ := by
      rw [hext, AugmentedFlow.shiftMap_id]
    rw [hsh]
    erw [Category.id_comp]
  rw [hcoface]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (congrArg _ (eqToHom_f_cancel (bdTerm_top c.data t _ htop_pair)
    (bdTerm_top c.data t _ htop_pair).symm _ _)).trans ?_
  have hcast : ∀ (q1 q2 : ℤ) (hq : q1 = q2) (hq2 : q2 = 0 + 1)
      (z : (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)).X q1),
      ((bdV c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))).XIsoOfEq hq2).hom.hom
        (((bdPush c.data t hlt (σ.monotone (Fin.zero_le (Fin.last 0))) htop).f q2).hom
          (((eqToHom (bdTerm_of_not c.data t _ hnot)).f q2).hom
            (castX (flagValue (bdDiag (c.coh t)) (consFlag s σ hlt)) hq z))) =
      pushBdy (c.subB.atlas t (σ (Fin.last 0))) (c.data.valid t (σ (Fin.last 0))) c.R
        (t := ⟨s, hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last 0))⟩) hlt
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.codim : ℤ) - (σ 0).codim)
        (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last 0))))
        (c.data.units t (σ (Fin.last 0)))
        (1 - ((s.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
        (((relV c.data t ((consFlag s σ hlt).monotone (Fin.zero_le (Fin.last 1)))).XIsoOfEq
            (show q1 - ((consFlag s σ hlt 0).codim : ℤ) =
              1 - ((s.codim : ℤ) - (σ 0).codim) by simp; omega)).hom.hom
          (((eqToHom (bdTerm_of_not c.data t _ hnot)).f q1).hom z)) := by
    rintro q1 _ rfl hq2 z
    subst hq2
    have hqeq : (0 : ℤ) + 1 - ((consFlag s σ hlt 0).codim : ℤ) =
        1 - ((s.codim : ℤ) - (σ 0).codim) := by simp; omega
    have haux : ∀ (r1 r2 : ℤ) (hr : r1 = r2) (he1 : (0 : ℤ) + 1 = r1 + (s.codim : ℤ))
        (w : ((virtualRel (closedA c.data t (hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))))
          c.R (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _)).X r1),
        bdFlag c.data t hlt (σ.monotone (Fin.zero_le (Fin.last 0))) htop r1 (0 + 1) he1 w =
          pushBdy (c.subB.atlas t (σ (Fin.last 0))) (c.data.valid t (σ (Fin.last 0))) c.R
            (t := ⟨s, hlt.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))⟩)
            (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last 0))⟩) hlt
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((s.codim : ℤ) - (σ 0).codim)
            (codim_dim t hlt.le (σ.monotone (Fin.zero_le (Fin.last 0))))
            (c.data.units t (σ (Fin.last 0)))
            r2 (0 + 1) (by omega)
            (((relV c.data t ((consFlag s σ hlt).monotone (Fin.zero_le (Fin.last 1)))).XIsoOfEq
                hr).hom.hom w) := by
      rintro r1 _ rfl he1 w
      exact bdFlag_eq_pushBdy c t hlt (σ.monotone (Fin.zero_le (Fin.last 0))) htop r1 (0 + 1)
        (by omega) w
    exact haux _ _ hqeq (by simp) _
  exact hcast (0 + ((1 : ℕ) : ℤ)) (0 + 1 + ((0 : ℕ) : ℤ)) (flag_succ_eq 0 0) (by simp) _

end BetaTop

section BetaTopEq

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- `BetaEq` projected onto the top vertex `σ` (`m = 0`, `σ 0 = c.top t h`):
`d(β_top) + ∑_{s < top} pushBdy(β_{s :: σ}) = - W.1`. -/
theorem betaEq_top (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    (σ : BarFlag (c.F.X.Strata t) 0) (hσ : σ 0 = c.top t h) :
    have htop : (σ 0).codim = 0 := hσ ▸ c.codim_top t h
    have heq : σ = vertexFlag (c.top t h) := by
      ext i; fin_cases i; exact hσ
    ((((virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
        (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _)).d 0 (0 + 1)).hom
        (betaTop c t σ htop β)) +
      (∑ s : {s : c.F.X.Strata t // s < σ 0},
        pushBdy (c.subB.atlas t (σ (Fin.last 0))) (c.data.valid t (σ (Fin.last 0))) c.R
          (t := ⟨s.1, s.2.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))⟩)
          (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last 0))⟩) s.2
          (fullSupport _) (fullSupport _) (fullSupport_compat _)
          ((s.1.codim : ℤ) - (σ 0).codim)
          (codim_dim t s.2.le (σ.monotone (Fin.zero_le (Fin.last 0))))
          (c.data.units t (σ (Fin.last 0)))
          (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
          (betaRel c t (consFlag s.1 σ s.2)
            (fun H => by have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
            (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β)) =
      -(((eqToHom (by rw [heq]; rfl :
          (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
            (c.data.units t (c.top t h))).obj (fullSupport _) =
          (virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
            (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _))).f (0 + 1)).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) := by
  intro htop heq
  have hsat : IsSaturated c t σ := ⟨htop, fun i => i.elim0⟩
  have hcomp := congrArg (component (bdDiag (c.coh t)) (0 + 1) 0 σ) hβ
  rw [component_inclSum_eq_zero (bdDiag (c.coh t)) (c.top t h) (0 + 1) 0 σ hσ κ,
    map_sub, map_neg, component_flagD_saturated c t σ hsat β] at hcomp
  let φ : (flagValue (bdDiag (c.coh t)) σ).X (0 + 1 + ((0 : ℕ) : ℤ)) →ₗ[c.R]
      ((virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
        (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _)).X (0 + 1) :=
    ((bdV c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))).XIsoOfEq
      (show (0 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 0 + 1 by simp)).hom.hom.comp
    (((eqToHom (bdTerm_top c.data t (σ.monotone (Fin.zero_le (Fin.last 0))) ⟨htop, htop⟩)).f
      (0 + 1 + ((0 : ℕ) : ℤ))).hom)
  have hφ := congrArg φ hcomp
  dsimp only [id] at hφ
  simp only [map_zero, map_sub, map_neg, map_add, map_sum] at hφ
  have hWterm : ∀ (σ' : BarFlag (c.F.X.Strata t) 0) (he : σ' = vertexFlag (c.top t h)),
      ((bdV c.data t (σ'.monotone (Fin.zero_le (Fin.last 0)))).XIsoOfEq
          (show (0 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 0 + 1 by simp)).hom.hom
        (((eqToHom (bdTerm_top c.data t (σ'.monotone (Fin.zero_le (Fin.last 0)))
            ⟨he ▸ c.codim_top t h, he ▸ c.codim_top t h⟩)).f (0 + 1 + ((0 : ℕ) : ℤ))).hom
          (component (bdDiag (c.coh t)) (0 + 1) 0 σ'
            (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
              (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1))) =
      ((eqToHom (by rw [he]; rfl :
          (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
            (c.data.units t (c.top t h))).obj (fullSupport _) =
          (virtualBd (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last 0)))) c.R
            (c.data.units t (σ' (Fin.last 0)))).obj (fullSupport _))).f (0 + 1)).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 := by
    rintro _ rfl
    change ((bdV c.data t (le_refl (c.top t h))).XIsoOfEq _).hom.hom
      (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
          ⟨c.codim_top t h, c.codim_top t h⟩)).f (0 + 1 + ((0 : ℕ) : ℤ))).hom
        (component (bdDiag (c.coh t)) (0 + 1) 0 (vertexFlag (c.top t h))
          (vertexInclAux (bdDiag (c.coh t)) (c.top t h) (0 + 1)
            (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
              ⟨c.codim_top t h, c.codim_top t h⟩).symm).f (0 + 1)).hom
              (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)))) = _
    rw [component_vertexInclAux_zero]
    have haux : ∀ (q1 q2 : ℤ) (hq : q1 = q2)
        (a : (bdV c.data t (le_refl (c.top t h))).X q1),
        ((bdV c.data t (le_refl (c.top t h))).XIsoOfEq hq.symm).hom.hom
          (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
              ⟨c.codim_top t h, c.codim_top t h⟩)).f q2).hom
            (castX (flagValue (bdDiag (c.coh t)) (vertexFlag (c.top t h))) hq
              (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
                ⟨c.codim_top t h, c.codim_top t h⟩).symm).f q1).hom a))) = a := by
      rintro q1 _ rfl a
      exact eqToHom_f_cancel _ _ q1 a
    simpa using haux (0 + 1) (0 + 1 + ((0 : ℕ) : ℤ)) (by simp)
      (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1
  have hdterm : φ (((-1 : c.R) ^ 0) •
      ((flagValue (bdDiag (c.coh t)) σ).d (0 + ((0 : ℕ) : ℤ)) (0 + 1 + ((0 : ℕ) : ℤ))).hom
        (component (bdDiag (c.coh t)) 0 0 σ β)) =
      (((virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
        (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _)).d 0 (0 + 1)).hom
        (betaTop c t σ htop β) := by
    simp only [pow_zero, one_smul]
    exact comp_eqToHom_d (bdTerm_top c.data t (σ.monotone (Fin.zero_le (Fin.last 0))) ⟨htop, htop⟩)
      (by simp) (by simp) _
  have hsum : ∀ s : {s : c.F.X.Strata t // s < σ 0},
      φ (((cofaceMap (bdDiag (c.coh t)) σ (consFlag s.1 σ s.2) s.2.le
          (by rw [consFlag_last])).f (0 + 1 + ((0 : ℕ) : ℤ))).hom
        (castX (flagValue (bdDiag (c.coh t)) (consFlag s.1 σ s.2)) (flag_succ_eq 0 0)
          (component (bdDiag (c.coh t)) 0 1 (consFlag s.1 σ s.2) β))) =
      pushBdy (c.subB.atlas t (σ (Fin.last 0))) (c.data.valid t (σ (Fin.last 0))) c.R
        (t := ⟨s.1, s.2.le.trans (σ.monotone (Fin.zero_le (Fin.last 0)))⟩)
        (s := ⟨σ 0, σ.monotone (Fin.zero_le (Fin.last 0))⟩) s.2
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.1.codim : ℤ) - (σ 0).codim)
        (codim_dim t s.2.le (σ.monotone (Fin.zero_le (Fin.last 0))))
        (c.data.units t (σ (Fin.last 0)))
        (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (0 + 1) (by omega)
        (betaRel c t (consFlag s.1 σ s.2)
          (fun H => by have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
          (1 - ((s.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β) :=
    fun s => coface_top_eq_pushBdy c t σ htop s.1 s.2 β
  rw [hdterm] at hφ
  simp_rw [hsum] at hφ
  have hW' : φ (component (bdDiag (c.coh t)) (0 + 1) 0 σ
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)) =
      ((eqToHom (by rw [heq]; rfl :
          (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
            (c.data.units t (c.top t h))).obj (fullSupport _) =
          (virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
            (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _))).f (0 + 1)).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 := hWterm σ heq
  rw [hW'] at hφ
  exact (eq_of_sub_eq_zero hφ.symm).symm

/-- `IsCornerRefMap` holds at `s = u` for `c.hc t u`. -/
theorem isCornerRefMap_refl (u : c.F.X.Strata t) :
    IsCornerRefMap c t (le_refl u) (fun I =>
      ⟨fun y => c.hc t u I y.val, (c.hc t u I).continuous.comp continuous_subtype_val⟩) := by
  intro I y hl
  have h1 := CoherenceProd.restr_self' c t u (I.image (Resolution.incIdx c.e t u))
    (c.hc t u I y.val) hl
  exact h1.symm

/-- At `s = u = c.top t h`, any local cone `0`-cycle `W0` homologous to `res_{pointK z} W`
inherits `HasCornerBdValueAt` with value `stepSign 0 ⊗ₜ ω(z)`. -/
theorem hasCornerBdValueAt_top
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0) (hW : ConeValueHyp c t h u W)
    (z : ↥(VA.closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨c.top t h, le_refl _⟩))
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
      (c.data.units t (c.top t h))).app (pointK z))).cycles 0)
    (hhom : (HomologicalComplex.homologyMap
        ((HA.kCone (virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
          (c.data.units t (c.top t h)))).res ⟨Set.univ, isCompact_univ⟩ (pointK z)
          (Set.subset_univ _)) 0).hom
        (((HA.cone (c.vArrow t h)).homologyπ 0).hom W) =
      ((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
        (c.data.units t (c.top t h))).app (pointK z))).homologyπ 0).hom W0)
    (uTop : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R) :
    HasCornerBdValueAt c t (le_refl (c.top t h)) uTop z z.val.property
      ((stepSign c t 0 : c.R) ⊗ₜ[ℤ] c.ω.ω t h z.val) W0 := by
  have hu : uTop = u := Subsingleton.elim uTop u
  subst hu
  have hsig : GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h) =
      (stepSign c t 0 : c.R) ⊗ₜ[ℤ] c.ω.ω t h z.val := by
    unfold GeomContext.sigma stepSign
    change (((t.vdim.negOnePow : ℤˣ) : ℤ) • ((1 : c.R) ⊗ₜ[ℤ] c.ω.ω t h z.val)) = _
    rw [TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
  refine ⟨⟨fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
      (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩,
    isCornerRefMap_refl c t (c.top t h), ?_⟩⟩
  intro I y p hM a Wx' hWx' hEq w cc hbdv v ζ hζ
  refine (hW z).2 I y p hM a Wx' hWx' (hhom.trans hEq) w cc ?_ v ζ hζ
  rw [hsig]
  exact hbdv

/-- Restriction of `pushBdy` at `k = 0` equals `localPush` at `k = 0`. -/
theorem resBd_pushBdy_eq_localPush
    {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
    (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
    (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))
    (β : flagSum (bdDiag (c.coh t)) 0)
    (s : c.F.X.Strata t) (hlt : s < tailFlag τ 0 (Nat.zero_le _) 0)
    (hxs : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s) :
    (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _)
        (pointK (closedPt c t (tailFlag_le_last τ 0 (Nat.zero_le _)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ 0 (Nat.zero_le _)))))
        (Set.subset_univ _)).f (0 + 1)).hom
      (pushBdy (c.subB.atlas t (τ (Fin.last (p + 1)))) (c.data.valid t (τ (Fin.last (p + 1)))) c.R
        (t := ⟨s, hlt.le.trans (tailFlag_le_last τ 0 (Nat.zero_le _))⟩)
        (s := ⟨tailFlag τ 0 (Nat.zero_le _) 0, tailFlag_le_last τ 0 (Nat.zero_le _)⟩) hlt
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((s.codim : ℤ) - (tailFlag τ 0 (Nat.zero_le _) 0).codim)
        (codim_dim t hlt.le (tailFlag_le_last τ 0 (Nat.zero_le _)))
        (c.data.units t (τ (Fin.last (p + 1))))
        (1 - ((s.codim : ℤ) - (tailFlag τ 0 (Nat.zero_le _) 0).codim)) (0 + 1) (by omega)
        (betaRelAt c t (consFlag s (tailFlag τ 0 (Nat.zero_le _)) hlt) (τ (Fin.last (p + 1)))
          (by rw [consFlag_last, tailFlag_last])
          (fun H => by
            have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega)
          (1 - ((s.codim : ℤ) - (tailFlag τ 0 (Nat.zero_le _) 0).codim))
          (by
            have h0c := tailFlag_codim c t h τ hτ hc 0 (Nat.zero_le _)
            simp only [consFlag_zero]
            omega) β)) =
    localPush c t h τ hτ hc x β 0 (Nat.zero_le p) s hlt hxs :=
  pushBdy_res (c.subB.atlas t (τ (Fin.last (p + 1)))) (c.data.valid t (τ (Fin.last (p + 1)))) c.R
    hlt (fullSupport _) (fullSupport _) (fullSupport_compat _)
    ((s.codim : ℤ) - (tailFlag τ 0 (Nat.zero_le _) 0).codim)
    (codim_dim t hlt.le (tailFlag_le_last τ 0 (Nat.zero_le _)))
    (c.data.units t (τ (Fin.last (p + 1))))
    (pointK (closedPt c t (hlt.le.trans (tailFlag_le_last τ 0 (Nat.zero_le _))) x.val.val hxs))
    (pointK (closedPt c t (tailFlag_le_last τ 0 (Nat.zero_le _)) x.val.val
      (x.val.property.trans (tailFlag_zero_le τ 0 (Nat.zero_le _)))))
    (pointK_compat _ _ _ rfl) (Set.subset_univ _) (Set.subset_univ _)
    (1 - ((s.codim : ℤ) - (tailFlag τ 0 (Nat.zero_le _) 0).codim)) (0 + 1) (by omega) _

end BetaTopEq

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
