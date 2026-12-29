import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.BetaTop

/-!
Step A (`step0_exists`): builds the base local cone `0`-cycle `W_0` at `k = 0`
together with its boundary-component formula and `HasCornerBdValueAt`.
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

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- Step A: Build `W_0` at `k = 0`, with its boundary-component formula and `HasCornerBdValueAt`. -/
theorem step0_exists
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0) (hW : ConeValueHyp c t h u W)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1))
    (hβ : BetaEq c t h W β κ) :
    ∃ W0 : (HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).app
        (pointK (closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ 0 (by omega))))))).cycles 0,
      (((HA.cone ((virtualBoundaryArrow
          (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
          (c.data.units t (τ (Fin.last (p + 1))))).app
          (pointK (closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ 0 (by omega))))))).iCycles 0).hom W0).1 =
        stepSigma c.R 0 •
          ∑ s : {s : c.F.X.Strata t // s < tailFlag τ 0 (by omega) 0 ∧
              (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
            localPush c t h τ hτ hc x β 0 (Nat.zero_le p) s.1 s.2.1 s.2.2 ∧
      (∀ uTopL : GA.NormalProductLaws
          (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R,
        HasCornerBdValueAt c t (tailFlag_le_last τ 0 (by omega)) uTopL
          (closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ 0 (by omega))))
          (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
          ((stepSign c t 0 : c.R) ⊗ₜ[ℤ]
            cornerSection c t h 0 (tailFlag τ 0 (by omega))
              ((tailFlag_last τ 0 (by omega)).trans hτ)
              ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ 0 (by omega))⟩)
          W0) := by
  let uTop := τ (Fin.last (p + 1))
  let σ0 := tailFlag τ 0 (by omega)
  have hσ0_eq : σ0 0 = c.top t h := (tailFlag_last τ 0 (by omega)).trans hτ
  have hσ0_last : σ0 (Fin.last 0) = uTop := tailFlag_last τ 0 (by omega)
  have htop0 : (σ0 0).codim = 0 := hσ0_eq ▸ c.codim_top t h
  let x0 := closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
    (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
  let arr0 := virtualBoundaryArrow (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
    (c.data.units t uTop)
  have hbd_eq :
      (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
        (c.data.units t (c.top t h))).obj (fullSupport _) =
      (virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
        (c.data.units t uTop)).obj (fullSupport _) := by
    have haux : ∀ (s0 u0 : c.F.X.Strata t) (hsu : s0 ≤ u0),
        s0 = c.top t h → u0 = c.top t h →
        (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
          (c.data.units t (c.top t h))).obj (fullSupport _) =
        (virtualBd (closedA c.data t hsu) c.R (c.data.units t u0)).obj (fullSupport _) := by
      rintro _ _ _ rfl rfl; rfl
    exact haux (σ0 0) uTop (tailFlag_le_last τ 0 (by omega)) hσ0_eq hτ
  -- Transport `W` from `c.vArrow t h` to `arr0.app (fullSupport _)`
  have hW_trans : ∃ W_glob : (HA.cone (arr0.app (fullSupport _))).cycles 0,
      (((HA.cone (arr0.app (fullSupport _))).iCycles 0).hom W_glob).1 =
        ((eqToHom hbd_eq).f (0 + 1)).hom (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 ∧
      (∀ W0 : (HA.cone (arr0.app (pointK x0))).cycles 0,
        (HomologicalComplex.homologyMap
            ((HA.kCone arr0).res (fullSupport _) (pointK x0) (Set.subset_univ _)) 0).hom
            (((HA.cone (arr0.app (fullSupport _))).homologyπ 0).hom W_glob) =
          ((HA.cone (arr0.app (pointK x0))).homologyπ 0).hom W0 →
        ∀ uTopL : GA.NormalProductLaws
            (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R,
          HasCornerBdValueAt c t (tailFlag_le_last τ 0 (by omega)) uTopL x0
            (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
            ((stepSign c t 0 : c.R) ⊗ₜ[ℤ]
              cornerSection c t h 0 σ0 ((tailFlag_last τ 0 (by omega)).trans hτ)
                ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ 0 (by omega))⟩)
            W0) := by
    have hgen : ∀ (s0 u0 : c.F.X.Strata t) (hsu : s0 ≤ u0)
        (hs0 : s0 = c.top t h) (hu0 : u0 = c.top t h)
        (z0 : ↥(VA.closedStratum (c.subB.atlas t u0).baseStrata ⟨s0, hsu⟩))
        (hz0 : (c.F.toFlowCategoryDiagram.stratification t).level z0.val.val ≤ s0),
        ∃ W_glob : (HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
            (c.data.units t u0)).app (fullSupport _))).cycles 0,
          (((HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
              (c.data.units t u0)).app (fullSupport _))).iCycles 0).hom W_glob).1 =
            ((eqToHom (by subst hs0; subst hu0; rfl :
                (virtualBd (closedA c.data t (le_refl (c.top t h))) c.R
                  (c.data.units t (c.top t h))).obj (fullSupport _) =
                (virtualBd (closedA c.data t hsu) c.R
                  (c.data.units t u0)).obj (fullSupport _))).f (0 + 1)).hom
              (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 ∧
          (∀ W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
              (c.data.units t u0)).app (pointK z0))).cycles 0,
            (HomologicalComplex.homologyMap
                ((HA.kCone (virtualBoundaryArrow (closedA c.data t hsu) c.R
                  (c.data.units t u0))).res (fullSupport _) (pointK z0) (Set.subset_univ _))
                0).hom
                (((HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
                  (c.data.units t u0)).app (fullSupport _))).homologyπ 0).hom W_glob) =
              ((HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
                (c.data.units t u0)).app (pointK z0))).homologyπ 0).hom W0 →
            ∀ uTopL : GA.NormalProductLaws (closedA c.data t hsu) c.R,
              HasCornerBdValueAt c t hsu uTopL z0 hz0
                ((stepSign c t 0 : c.R) ⊗ₜ[ℤ]
                  ((hs0 ▸ c.ω.ω t h : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t s0,
                    ↥((c.ω.O t s0).fiber z)) ⟨z0.val.val, hz0⟩))
                W0) := by
      rintro _ _ _ rfl rfl z0 hz0
      exact ⟨W, rfl, fun W0 hhom uTopL => hasCornerBdValueAt_top c t h u W hW z0 W0 hhom uTopL⟩
    exact hgen (σ0 0) uTop (tailFlag_le_last τ 0 (by omega)) hσ0_eq hτ x0
      (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
  obtain ⟨W_glob, hW_glob1, hW_glob_val⟩ := hW_trans
  let resCone := (HA.kCone arr0).res (fullSupport _) (pointK x0) (Set.subset_univ _)
  let W_loc : (HA.cone (arr0.app (pointK x0))).cycles 0 :=
    (HomologicalComplex.cyclesMap resCone 0).hom W_glob
  let b0_glob : ((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
      (c.data.units t uTop)).obj (fullSupport _)).X 0 :=
    ((eqToHom (show
        (virtualBd (closedA c.data t (σ0.monotone (Fin.zero_le (Fin.last 0)))) c.R
          (c.data.units t (σ0 (Fin.last 0)))).obj (fullSupport _) =
        (virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
          (c.data.units t uTop)).obj (fullSupport _) by
        have haux : ∀ (u1 u2 : c.F.X.Strata t) (h1 : σ0 0 ≤ u1) (h2 : σ0 0 ≤ u2), u1 = u2 →
            (virtualBd (closedA c.data t h1) c.R (c.data.units t u1)).obj (fullSupport _) =
            (virtualBd (closedA c.data t h2) c.R (c.data.units t u2)).obj (fullSupport _) := by
          rintro _ _ _ _ rfl; rfl
        exact haux _ _ _ _ hσ0_last)).f 0).hom
      (betaTop c t σ0 htop0 β)
  let b0 : ((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
      (c.data.units t uTop)).obj (pointK x0)).X 0 :=
    (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
        (c.data.units t uTop)).res (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom b0_glob
  let y_cob : (HA.cone (arr0.app (pointK x0))).X (-1) := (-b0, 0)
  let z0_val : (HA.cone (arr0.app (pointK x0))).X 0 :=
    ((HA.cone (arr0.app (pointK x0))).iCycles 0).hom W_loc +
      ((HA.cone (arr0.app (pointK x0))).d (-1) 0).hom y_cob
  have hz0_closed : ((HA.cone (arr0.app (pointK x0))).d 0 (0 + 1)).hom z0_val = 0 :=
    add_d_closed (C := HA.cone (arr0.app (pointK x0))) W_loc y_cob
  obtain ⟨W0, hW0_eq⟩ := exists_cycle (C := HA.cone (arr0.app (pointK x0))) 0 z0_val hz0_closed
  have hhom_W0 : (HomologicalComplex.homologyMap resCone 0).hom
      (((HA.cone (arr0.app (fullSupport _))).homologyπ 0).hom W_glob) =
      ((HA.cone (arr0.app (pointK x0))).homologyπ 0).hom W0 :=
    (map_homologyπ resCone 0 W_glob).trans (homologyπ_add_d W_loc W0 y_cob hW0_eq)
  have hW0_fst : (((HA.cone (arr0.app (pointK x0))).iCycles 0).hom W0).1 =
      stepSigma c.R 0 •
        ∑ s : {s : c.F.X.Strata t // s < σ0 0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
          localPush c t h τ hτ hc x β 0 (Nat.zero_le p) s.1 s.2.1 s.2.2 := by
    rw [hW0_eq]
    let resBd := (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
        (c.data.units t uTop)).res (fullSupport _) (pointK x0) (Set.subset_univ _)).f (0 + 1)).hom
    have hloc1 : (((HA.cone (arr0.app (pointK x0))).iCycles 0).hom W_loc).1 =
        resBd (((HA.cone (arr0.app (fullSupport _))).iCycles 0).hom W_glob).1 :=
      congrArg Prod.fst (iCycles_map resCone 0 W_glob)
    have hcob1 : (((HA.cone (arr0.app (pointK x0))).d (-1) 0).hom y_cob).1 =
        (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R
            (c.data.units t uTop)).obj (pointK x0)).d 0 (0 + 1)).hom b0 :=
      cone_d_neg_fst (arr0.app (pointK x0)) b0
    have hstep1 : z0_val.1 =
        resBd (((eqToHom hbd_eq).f (0 + 1)).hom (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) +
        (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
            (c.data.units t uTop)).obj (pointK x0)).d 0 (0 + 1)).hom b0 :=
      (cone_fst_add (arr0.app (pointK x0)) _ _).trans
        (congrArg₂ (· + ·) (hloc1.trans (congrArg resBd hW_glob1)) hcob1)
    have hres_d : (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
          (c.data.units t uTop)).obj (pointK x0)).d 0 (0 + 1)).hom b0 =
        resBd ((((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
            (c.data.units t uTop)).obj (fullSupport _)).d 0 (0 + 1)).hom b0_glob) :=
      (hom_comm_apply ((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
        (c.data.units t uTop)).res (fullSupport _) (pointK x0) (Set.subset_univ _))
        0 (0 + 1) b0_glob).symm
    refine hstep1.trans ?_
    refine (congrArg _ hres_d).trans ?_
    refine (lin_map_add_symm resBd _ _).trans ?_
    -- Transport `betaEq_top` from `σ0 (Fin.last 0)` to `uTop`
    have hbd_u' : ∀ (a b : c.F.X.Strata t) (hab : a ≤ b) (a' b' : c.F.X.Strata t) (hab' : a' ≤ b'),
        a = a' → b = b' →
        (virtualBd (closedA c.data t hab) c.R (c.data.units t b)).obj (fullSupport _) =
        (virtualBd (closedA c.data t hab') c.R (c.data.units t b')).obj (fullSupport _) := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    have hadd : ((eqToHom hbd_eq).f (0 + 1)).hom (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 +
        (((virtualBd (closedA c.data t (tailFlag_le_last τ 0 (Nat.zero_le _))) c.R
          (c.data.units t uTop)).obj (fullSupport _)).d 0 (0 + 1)).hom b0_glob =
        -(∑ s : {s : c.F.X.Strata t // s < σ0 0},
          pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨s.1, s.2.le.trans (tailFlag_le_last τ 0 (Nat.zero_le _))⟩)
            (s := ⟨σ0 0, tailFlag_le_last τ 0 (Nat.zero_le _)⟩) s.2
            (fullSupport _) (fullSupport _) (fullSupport_compat _)
            ((s.1.codim : ℤ) - (σ0 0).codim)
            (codim_dim t s.2.le (tailFlag_le_last τ 0 (Nat.zero_le _)))
            (c.data.units t uTop)
            (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (0 + 1) (by omega)
            (betaRelAt c t (consFlag s.1 σ0 s.2) uTop (by rw [consFlag_last, hσ0_last])
              (fun H => by
                have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
              (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (by simp; omega) β)) := by
      have haux : ∀ (u' : c.F.X.Strata t) (hu' : σ0 (Fin.last 0) = u') (hu'top : u' = c.top t h),
          let hle : σ0 0 ≤ u' := hu' ▸ σ0.monotone (Fin.zero_le (Fin.last 0))
          ((eqToHom (hbd_u' (c.top t h) (c.top t h) (le_refl _) (σ0 0) u' hle
              hσ0_eq.symm hu'top.symm)).f (0 + 1)).hom
            (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 +
          (((virtualBd (closedA c.data t hle) c.R (c.data.units t u')).obj
              (fullSupport _)).d 0 (0 + 1)).hom
            (((eqToHom (hbd_u' (σ0 0) (σ0 (Fin.last 0)) (σ0.monotone (Fin.zero_le (Fin.last 0)))
                (σ0 0) u' hle rfl hu')).f 0).hom
              (betaTop c t σ0 htop0 β)) =
          -(∑ s : {s : c.F.X.Strata t // s < σ0 0},
            pushBdy (c.subB.atlas t u') (c.data.valid t u') c.R
              (t := ⟨s.1, s.2.le.trans hle⟩) (s := ⟨σ0 0, hle⟩) s.2
              (fullSupport _) (fullSupport _) (fullSupport_compat _)
              ((s.1.codim : ℤ) - (σ0 0).codim) (codim_dim t s.2.le hle)
              (c.data.units t u')
              (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (0 + 1) (by omega)
              (betaRelAt c t (consFlag s.1 σ0 s.2) u' (by rw [consFlag_last, hu'])
                (fun H => by
                  have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
                (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (by simp; omega) β)) := by
        rintro _ rfl hu'top
        simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
          betaRelAt_rfl]
        have hbeq := betaEq_top c t h W β κ hβ σ0 hσ0_eq
        exact add_eq_neg_of_add_eq_neg hbeq
      exact haux uTop hσ0_last hτ
    refine (congrArg resBd hadd).trans ?_
    refine (lin_map_neg_sum Finset.univ resBd _).trans ?_
    have hsig0 : (-1 : c.R) = stepSigma c.R 0 := by simp [stepSigma]
    refine (congrArg (· • _) hsig0).trans ?_
    refine congrArg (stepSigma c.R 0 • ·) ?_
    refine (Finset.sum_bij_ne_zero
      (fun (s : {s : c.F.X.Strata t // s < σ0 0 ∧
          (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s}) _ _ =>
        (⟨s.1, s.2.1⟩ : {s : c.F.X.Strata t // s < σ0 0}))
      (fun _ _ _ => Finset.mem_univ _)
      (fun s1 _ _ s2 _ _ heq => by dsimp only at heq; exact Subtype.ext (Subtype.mk.inj heq))
      (fun s _ hne => ?_)
      (fun s _ _ => ?_)).symm
    · by_cases hxs : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s.1
      · refine ⟨⟨s.1, s.2, hxs⟩, Finset.mem_univ _, ?_, rfl⟩
        intro h0
        apply hne
        exact (resBd_pushBdy_eq_localPush c t h τ hτ hc x β s.1 s.2 hxs).trans h0
      · exfalso
        apply hne
        exact res_pointK_pushBdy_eq_zero (c.subB.atlas t uTop) (c.data.valid t uTop) c.R s.2
          ((s.1.codim : ℤ) - (σ0 0).codim) (codim_dim t s.2.le (tailFlag_le_last τ 0 (Nat.zero_le _)))
          (c.data.units t uTop) x0 (by
            have hy : x0.val = ⟨x.val.val,
              (x.val.property.trans (tailFlag_zero_le τ 0 (Nat.zero_le _))).trans
                (tailFlag_le_last τ 0 (Nat.zero_le _))⟩ := rfl
            change ¬ (c.subB.atlas t uTop).baseStrata.level x0.val ≤ ⟨s.1, _⟩
            rw [hy, c.subB.baseStrata_eq]; exact hxs)
          (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (0 + 1) (by omega)
          (betaRelAt c t (consFlag s.1 σ0 s.2) uTop (by rw [consFlag_last, hσ0_last])
            (fun H => by
              have := FModule.Strata.codim_strictAnti s.2; have := H.1; simp at this; omega)
            (1 - ((s.1.codim : ℤ) - (σ0 0).codim)) (by simp; omega) β)
    · exact (resBd_pushBdy_eq_localPush c t h τ hτ hc x β s.1 s.2.1 s.2.2).symm
  exact ⟨W0, hW0_fst, hW_glob_val W0 hhom_W0⟩

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
