import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaRel

/-!
`BetaEq` projected onto one-step prepended saturated flags (`betaEq_cons_saturated`, `betaEq_cons_saturated_at`).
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

/-- `BetaEq` projected onto `σ' = consFlag s σ hlt` (for `σ` saturated of length `m` with
`(σ 0).codim = m`): expresses `d(betaRel σ' β)` in terms of `r < s` (`relBdy`) and `s < u < σ 0`. -/
theorem betaEq_cons_saturated (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hσ_last : σ (Fin.last m) = c.top t h) (hsat : IsSaturated c t σ)
    (hcodim : (σ 0).codim = m) (s : c.F.X.Strata t) (hlt : s < σ 0) :
    let σ' := consFlag s σ hlt
    have hnot' : ¬ ((σ' 0).codim = 0 ∧ (σ' (Fin.last (m + 1))).codim = 0) :=
      fun H => by have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp [σ'] at this; omega
    let q : ℤ := 1 - ((s.codim : ℤ) - (σ 0).codim)
    ((((virtualRel (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))) c.R
        (c.data.units t (σ' (Fin.last (m + 1))))).obj (fullSupport _)).d q (q + 1)).hom
        (betaRel c t σ' hnot' q (by simp [σ', q]; omega) β)) =
      ((-1 : c.R) ^ m) •
        ((∑ r : {r : c.F.X.Strata t // r < s},
          relBdy (c.subB.atlas t (σ' (Fin.last (m + 1))))
            (c.data.valid t (σ' (Fin.last (m + 1)))) c.R
            (t := ⟨r.1, r.2.le.trans (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))⟩)
            (s := ⟨σ' 0, σ'.monotone (Fin.zero_le (Fin.last (m + 1)))⟩) r.2
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((r.1.codim : ℤ) - (σ' 0).codim)
            (codim_dim t r.2.le (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))))
            (c.data.units t (σ' (Fin.last (m + 1))))
            (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (q + 1) (by simp [σ', q]; omega)
            (betaRel c t (consFlag r.1 σ' r.2)
              (fun H => by
                have := FModule.Strata.codim_strictAnti (r.2.trans hlt)
                have := H.1; simp at this; omega)
              (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β)) -
        (∑ u : {u : c.F.X.Strata t // s < u ∧ u < σ 0},
          ((eqToHom (show
              (virtualRel (closedA c.data t
                ((consFlag s (consFlag u.1 σ u.2.2) u.2.1).monotone (Fin.zero_le (Fin.last (m + 2)))))
                c.R (c.data.units t ((consFlag s (consFlag u.1 σ u.2.2) u.2.1) (Fin.last (m + 2))))).obj
                (fullSupport _) =
              (virtualRel (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))))
                c.R (c.data.units t (σ' (Fin.last (m + 1))))).obj (fullSupport _) by
                have haux : ∀ (s1 s2 u1 u2 : c.F.X.Strata t) (h1 : s1 ≤ u1) (h2 : s2 ≤ u2),
                    s1 = s2 → u1 = u2 →
                    (virtualRel (closedA c.data t h1) c.R (c.data.units t u1)).obj (fullSupport _) =
                    (virtualRel (closedA c.data t h2) c.R (c.data.units t u2)).obj (fullSupport _) := by
                  rintro _ _ _ _ _ _ rfl rfl; rfl
                exact haux _ _ _ _ _ _ rfl (by simp [σ', consFlag_last]))).f (q + 1)).hom
            (betaRel c t (consFlag s (consFlag u.1 σ u.2.2) u.2.1)
              (fun H => by
                have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega)
              (q + 1) (by simp [q]; omega) β))) := by
  intro σ' hnot' q
  have hσ'_last : σ' (Fin.last (m + 1)) = c.top t h := by
    rw [show σ' (Fin.last (m + 1)) = σ (Fin.last m) from consFlag_last s σ hlt, hσ_last]
  have hcomp := congrArg (component (bdDiag (c.coh t)) (0 + 1) (m + 1) σ') hβ
  rw [component_inclSum_eq_zero (bdDiag (c.coh t)) (c.top t h) (0 + 1) (m + 1) σ' hσ'_last κ,
    map_sub, map_neg, component_flagD_cons_saturated c t σ hsat s hlt β] at hcomp
  have hW0 : component (bdDiag (c.coh t)) (0 + 1) (m + 1) σ'
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) = 0 :=
    component_vertexInclAux_succ (bdDiag (c.coh t)) (c.top t h) (0 + 1) (m + 1) (by omega) σ' _
  dsimp only [id] at hcomp
  rw [hW0, neg_zero, zero_sub, eq_comm, neg_eq_zero] at hcomp
  let φ : (flagValue (bdDiag (c.coh t)) σ').X (0 + 1 + ((m + 1 : ℕ) : ℤ)) →ₗ[c.R]
      ((virtualRel (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))) c.R
        (c.data.units t (σ' (Fin.last (m + 1))))).obj (fullSupport _)).X (q + 1) :=
    ((relV c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))).XIsoOfEq
      (show (0 : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) - ((σ' 0).codim : ℤ) = q + 1 by
        simp [σ', q]; omega)).hom.hom.comp
    (((eqToHom (bdTerm_of_not c.data t
      (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))) hnot')).f
      (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom)
  have hφ := congrArg φ hcomp
  rw [φ.map_zero, map_sub, map_add, map_smul, map_sum, map_sum] at hφ
  have hdterm : φ (((flagValue (bdDiag (c.coh t)) σ').d (0 + ((m + 1 : ℕ) : ℤ))
        (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
        (component (bdDiag (c.coh t)) 0 (m + 1) σ' β)) =
      (((virtualRel (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))) c.R
        (c.data.units t (σ' (Fin.last (m + 1))))).obj (fullSupport _)).d q (q + 1)).hom
        (betaRel c t σ' hnot' q (by simp [σ', q]; omega) β) :=
    comp_eqToHom_shiftCx_d (bdTerm_of_not c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))) hnot')
      (by simp [σ', q]; omega) (by simp [σ', q]; omega) _
  have hrsum : ∀ r : {r : c.F.X.Strata t // r < s},
      φ (((cofaceMap (bdDiag (c.coh t)) σ' (consFlag r.1 σ' r.2) r.2.le
          (by simp [σ', consFlag_last])).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
        (castX (flagValue (bdDiag (c.coh t)) (consFlag r.1 σ' r.2)) (flag_succ_eq 0 (m + 1))
          (component (bdDiag (c.coh t)) 0 (m + 2) (consFlag r.1 σ' r.2) β))) =
      relBdy (c.subB.atlas t (σ' (Fin.last (m + 1))))
        (c.data.valid t (σ' (Fin.last (m + 1)))) c.R
        (t := ⟨r.1, r.2.le.trans (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))⟩)
        (s := ⟨σ' 0, σ'.monotone (Fin.zero_le (Fin.last (m + 1)))⟩) r.2
        (fullSupport _) (fullSupport _) (fullSupport_compat _)
        ((r.1.codim : ℤ) - (σ' 0).codim)
        (codim_dim t r.2.le (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))))
        (c.data.units t (σ' (Fin.last (m + 1))))
        (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (q + 1) (by simp [σ', q]; omega)
        (betaRel c t (consFlag r.1 σ' r.2)
          (fun H => by
            have := FModule.Strata.codim_strictAnti (r.2.trans hlt)
            have := H.1; simp at this; omega)
          (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β) :=
    fun r => coface_rel_eq_relBdy c t σ' hnot' r.1 r.2
      (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (q + 1) (by omega) (by simp [σ', q]; omega) β
  have husum : ∀ u : {u : c.F.X.Strata t // s < u ∧ u < σ 0},
      φ (((eqToHom (show flagValue (bdDiag (c.coh t)) (consFlag s (consFlag u.1 σ u.2.2) u.2.1) =
            flagValue (bdDiag (c.coh t)) σ' by
              unfold flagValue; simp [σ', consFlag_last])).f (0 + 1 + ((m + 1 : ℕ) : ℤ))).hom
          (castX (flagValue (bdDiag (c.coh t)) (consFlag s (consFlag u.1 σ u.2.2) u.2.1))
            (flag_succ_eq 0 (m + 1))
            (component (bdDiag (c.coh t)) 0 (m + 2)
              (consFlag s (consFlag u.1 σ u.2.2) u.2.1) β))) =
      ((eqToHom (show
          (virtualRel (closedA c.data t
            ((consFlag s (consFlag u.1 σ u.2.2) u.2.1).monotone (Fin.zero_le (Fin.last (m + 2)))))
            c.R (c.data.units t ((consFlag s (consFlag u.1 σ u.2.2) u.2.1) (Fin.last (m + 2))))).obj
            (fullSupport _) =
          (virtualRel (closedA c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))))
            c.R (c.data.units t (σ' (Fin.last (m + 1))))).obj (fullSupport _) by
            have haux : ∀ (s1 s2 u1 u2 : c.F.X.Strata t) (h1 : s1 ≤ u1) (h2 : s2 ≤ u2),
                s1 = s2 → u1 = u2 →
                (virtualRel (closedA c.data t h1) c.R (c.data.units t u1)).obj (fullSupport _) =
                (virtualRel (closedA c.data t h2) c.R (c.data.units t u2)).obj (fullSupport _) := by
              rintro _ _ _ _ _ _ rfl rfl; rfl
            exact haux _ _ _ _ _ _ rfl (by simp [σ', consFlag_last]))).f (q + 1)).hom
        (betaRel c t (consFlag s (consFlag u.1 σ u.2.2) u.2.1)
          (fun H => by
            have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega)
          (q + 1) (by simp [q]; omega) β) := by
    intro u
    let τu := consFlag s (consFlag u.1 σ u.2.2) u.2.1
    have hnotu : ¬ ((τu 0).codim = 0 ∧ (τu (Fin.last (m + 2))).codim = 0) :=
      fun H => by have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp [τu] at this; omega
    have haux : ∀ (a1 a2 : ℤ) (ha : a1 = a2)
        (z : (flagValue (bdDiag (c.coh t)) τu).X a1)
        (ha1 : a1 - ((τu 0).codim : ℤ) = q + 1) (ha2 : a2 - ((σ' 0).codim : ℤ) = q + 1),
        ((relV c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1))))).XIsoOfEq ha2).hom.hom
          (((eqToHom (bdTerm_of_not c.data t _ hnot')).f a2).hom
            (((eqToHom (show flagValue (bdDiag (c.coh t)) τu =
                flagValue (bdDiag (c.coh t)) σ' by
                  unfold flagValue; simp [τu, σ', consFlag_last])).f a2).hom
              (castX (flagValue (bdDiag (c.coh t)) τu) ha z))) =
        ((eqToHom (show relV c.data t (τu.monotone (Fin.zero_le (Fin.last (m + 2)))) =
            relV c.data t (σ'.monotone (Fin.zero_le (Fin.last (m + 1)))) by
              simp only [τu, σ', consFlag_zero, consFlag_last])).f (q + 1)).hom
          (((relV c.data t (τu.monotone (Fin.zero_le (Fin.last (m + 2))))).XIsoOfEq ha1).hom.hom
            (((eqToHom (bdTerm_of_not c.data t _ hnotu)).f a1).hom z)) := by
      rintro a1 _ rfl z ha1 ha2
      have hcomm : ∀ (b1 b2 : c.F.X.Strata t) (hb : b1 = b2)
          (p1 : s ≤ b1) (p2 : s ≤ b2)
          (hn1 : ¬ (s.codim = 0 ∧ b1.codim = 0)) (hn2 : ¬ (s.codim = 0 ∧ b2.codim = 0))
          (w : (bdTerm c.data t p1).X a1),
          ((relV c.data t p2).XIsoOfEq ha2).hom.hom
            (((eqToHom (bdTerm_of_not c.data t p2 hn2)).f a1).hom
              (((eqToHom (by subst hb; rfl : bdTerm c.data t p1 = bdTerm c.data t p2)).f a1).hom
                w)) =
          ((eqToHom (by subst hb; rfl : relV c.data t p1 = relV c.data t p2)).f (q + 1)).hom
            (((relV c.data t p1).XIsoOfEq ha1).hom.hom
              (((eqToHom (bdTerm_of_not c.data t p1 hn1)).f a1).hom w)) := by
        rintro b1 _ rfl p1 p2 hn1 hn2 w
        simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe,
          id_eq]
        rfl
      exact hcomm (τu (Fin.last (m + 2))) (σ' (Fin.last (m + 1)))
        (by simp [τu, σ', consFlag_last]) _ _ hnotu hnot' z
    exact haux (0 + ((m + 2 : ℕ) : ℤ)) (0 + 1 + ((m + 1 : ℕ) : ℤ)) (flag_succ_eq 0 (m + 1)) _
      (by simp [τu, q]; omega) (by simp [σ', q]; omega)
  rw [hdterm] at hφ
  dsimp only [σ'] at hrsum husum hφ ⊢
  rw [Finset.sum_congr rfl (fun r _ => hrsum r),
    Finset.sum_congr rfl (fun u _ => husum u)] at hφ
  exact solve_cons_eq m _ _ _ hφ

/-- Transported `betaEq_cons_saturated` at an explicit upper stratum `uTop = σ (Fin.last m)`. -/
theorem betaEq_cons_saturated_at (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ)
    {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (uTop : c.F.X.Strata t) (hu : σ (Fin.last m) = uTop) (huTop : uTop = c.top t h)
    (hsat : IsSaturated c t σ) (hcodim : (σ 0).codim = m)
    (s : c.F.X.Strata t) (hlt : s < σ 0) :
    let σ' := consFlag s σ hlt
    have hle : s ≤ uTop := hlt.le.trans (hu ▸ σ.monotone (Fin.zero_le (Fin.last m)))
    have hnot' : ¬ ((σ' 0).codim = 0 ∧ (σ' (Fin.last (m + 1))).codim = 0) :=
      fun H => by have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp [σ'] at this; omega
    let q : ℤ := 1 - ((s.codim : ℤ) - (σ 0).codim)
    ((((virtualRel (closedA c.data t hle) c.R (c.data.units t uTop)).obj
        (fullSupport _)).d q (q + 1)).hom
        (betaRelAt c t σ' uTop (by rw [consFlag_last, hu]) hnot' q (by simp [σ', q]; omega) β)) =
      ((-1 : c.R) ^ m) •
        ((∑ r : {r : c.F.X.Strata t // r < s},
          relBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨r.1, r.2.le.trans hle⟩)
            (s := ⟨s, hle⟩) r.2
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((r.1.codim : ℤ) - s.codim) (codim_dim t r.2.le hle)
            (c.data.units t uTop)
            (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (q + 1) (by omega)
            (betaRelAt c t (consFlag r.1 σ' r.2) uTop (by simp [σ', consFlag_last, hu])
              (fun H => by
                have := FModule.Strata.codim_strictAnti (r.2.trans hlt)
                have := H.1; simp at this; omega)
              (2 - ((r.1.codim : ℤ) - (σ 0).codim)) (by simp; omega) β)) -
        (∑ u : {u : c.F.X.Strata t // s < u ∧ u < σ 0},
          betaRelAt c t (consFlag s (consFlag u.1 σ u.2.2) u.2.1) uTop
            (by simp [consFlag_last, hu])
            (fun H => by
              have := FModule.Strata.codim_strictAnti hlt; have := H.1; simp at this; omega)
            (q + 1) (by simp [q]; omega) β)) := by
  subst hu
  simpa only [betaRelAt_rfl] using
    betaEq_cons_saturated c t h W β κ hβ σ huTop hsat hcodim s hlt

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
