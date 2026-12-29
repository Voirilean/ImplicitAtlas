import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Step0
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepPos
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.StepFinal

/-!
Proof of `StepAlgStatement` (`XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_ALG`):
constructs the algebraic tower of local cone `0`-cycles `W_0, ..., W_p` at an interior point `x`
of `τ 0` along a saturated chain `τ 0 < ⋯ < τ (p + 1) = top` of length `p + 1`, together with:
1. the base boundary value `HasCornerBdValueAt` at `k = 0`,
2. the codimension-one boundary-sum decompositions `HasCornerBdDecomp` for `0 ≤ k < p`, and
3. the final single-summand boundary relation `HasCornerFinalDecomp` at `k = p`.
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

private lemma smul_sum_univ_split {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {α : Type*} [Fintype α] [DecidableEq α] (r : R) (f : α → M) (a : α) :
    r • ∑ x : α, f x = r • f a + ∑ x ∈ Finset.univ.erase a, r • f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a), smul_add, Finset.smul_sum]

/-! ## Main Theorem: `StepAlgStatement` -/

theorem proved : StepAlgStatement := by
  intro c t h u W hW β κ hβ _ p hp τ hτ hc x hx
  let uTop : c.F.X.Strata t := τ (Fin.last (p + 1))
  obtain ⟨W0, hW0_fst, hW0_val⟩ := step0_exists c t h τ hτ hc x u W hW β κ hβ
  have hWk_pos := fun k hk1 hkp => stepPos_exists c t h τ hτ hc x W β κ hβ k hk1 hkp
  choose Wpos hWpos_fst hWpos_snd using hWk_pos
  let Wk : ∀ k : Fin (p + 1),
      (HA.cone ((virtualBoundaryArrow
        (closedA c.data t (tailFlag_le_last τ k.1 (by omega))) c.R
        (c.data.units t uTop)).app
        (pointK (closedPt c t (tailFlag_le_last τ k.1 (by omega)) x.val.val
          (x.val.property.trans (tailFlag_zero_le τ k.1 (by omega))))))).cycles 0 :=
    fun ⟨k, hk⟩ => match k, hk with
      | 0, _ => W0
      | k' + 1, hk => Wpos (k' + 1) (Nat.succ_pos k') (Nat.lt_succ_iff.mp hk)
  have hWk_fst : ∀ (k : ℕ) (hk : k ≤ p),
      (((HA.cone ((virtualBoundaryArrow
          (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
          (c.data.units t uTop)).app
          (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
            (x.val.property.trans (tailFlag_zero_le τ k (by omega))))))).iCycles 0).hom
          (Wk ⟨k, by omega⟩)).1 =
        stepSigma c.R k •
          ∑ s : {s : c.F.X.Strata t // s < tailFlag τ k (by omega) 0 ∧
              (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s},
            localPush c t h τ hτ hc x β k hk s.1 s.2.1 s.2.2 := by
    intro k hk
    cases k with
    | zero => exact hW0_fst
    | succ k' => exact hWpos_fst (k' + 1) (Nat.succ_pos k') hk
  refine ⟨Wk, ?_, ?_, ?_⟩
  · exact hW0_val
  · intro k hk
    let s1 := tailFlag τ k (by omega) 0
    let s0 := tailFlag τ (k + 1) (by omega) 0
    have hlt01 : s0 < s1 := tailFlag_lt_step τ k (Nat.lt_succ_of_lt hk)
    have hxs0 : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s0 :=
      x.val.property.trans (tailFlag_zero_le τ (k + 1) (Nat.succ_le_succ hk.le))
    have hcons_eq : consFlag s0 (tailFlag τ k (by omega)) hlt01 =
        tailFlag τ (k + 1) (by omega) := by
      have hsucc := tailFlag_succ τ k (Nat.succ_le_succ hk.le)
      ext j
      refine Fin.cases rfl (fun j' => ?_) j
      exact (DFunLike.congr_fun hsucc j').symm
    refine ⟨⟨fun s => stepSigma c.R k •
        ((((virtualRel (closedA c.data t (s.2.1.le.trans (tailFlag_le_last τ k (by omega)))) c.R
            (c.data.units t uTop)).res (fullSupport _)
            (pointK (closedPt c t (s.2.1.le.trans (tailFlag_le_last τ k (by omega)))
              x.val.val s.2.2.2))
            (Set.subset_univ _)).f (1 - ((s.1.codim : ℤ) - s1.codim))).hom
          (betaRelAt c t (consFlag s.1 (tailFlag τ k (by omega)) s.2.1) uTop
            (by rw [consFlag_last, tailFlag_last])
            (fun H => by
              have hst := FModule.Strata.codim_strictAnti s.2.1
              have h0 := H.1; simp only [consFlag_zero] at h0; omega)
            (1 - ((s.1.codim : ℤ) - s1.codim))
            (by
              have hkc : s1.codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
              simp only [consFlag_zero]; omega) β)), ?_⟩⟩
    refine (hWk_fst k hk.le).trans ?_
    let s0_elt : {s : c.F.X.Strata t // s < s1 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s} :=
      ⟨s0, hlt01, hxs0⟩
    refine (smul_sum_univ_split (stepSigma c.R k)
      (fun s : {s : c.F.X.Strata t // s < s1 ∧
          (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s} =>
        localPush c t h τ hτ hc x β k hk.le s.1 s.2.1 s.2.2) s0_elt).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (stepSigma c.R k • ·) ?_
      have hsnd : (((HA.cone ((virtualBoundaryArrow
          (closedA c.data t (tailFlag_le_last τ (k + 1) (by omega))) c.R
          (c.data.units t uTop)).app
          (pointK (closedPt c t (tailFlag_le_last τ (k + 1) (by omega)) x.val.val
            hxs0)))).iCycles 0).hom (Wk ⟨k + 1, Nat.succ_lt_succ hk⟩)).2 =
          (((virtualRel (closedA c.data t (tailFlag_le_last τ (k + 1) (by omega))) c.R
              (c.data.units t uTop)).res (fullSupport _)
              (pointK (closedPt c t (tailFlag_le_last τ (k + 1) (by omega)) x.val.val hxs0))
              (Set.subset_univ _)).f 0).hom
            (betaRelAt c t (tailFlag τ (k + 1) (by omega)) uTop
              (tailFlag_last τ (k + 1) (by omega))
              (fun H => by
                have hkc := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
                have := H.1; omega)
              0 (by have hkc := tailFlag_codim c t h τ hτ hc (k + 1) (by omega); omega) β) := by
        exact hWpos_snd (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
      rw [hsnd]
      have hdeg : (1 : ℤ) - ((s0.codim : ℤ) - s1.codim) = 0 := by
        have h1 : s1.codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
        have h2 : s0.codim = k + 1 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
        omega
      have haux : ∀ (η : BarFlag (c.F.X.Strata t) (k + 1))
          (hη : η = tailFlag τ (k + 1) (by omega))
          (hlt : η 0 < s1)
          (hxs : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ η 0)
          (hη_last : η (Fin.last (k + 1)) = uTop)
          (q : ℤ) (hq : q = 0),
          pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨η 0, hlt.le.trans (tailFlag_le_last τ k (by omega))⟩)
            (s := ⟨s1, tailFlag_le_last τ k (by omega)⟩) hlt
            (pointK (closedPt c t (hlt.le.trans (tailFlag_le_last τ k (by omega))) x.val.val hxs))
            (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
              (x.val.property.trans (tailFlag_zero_le τ k (by omega)))))
            (pointK_compat _ _ _ rfl)
            (((η 0).codim : ℤ) - s1.codim)
            (codim_dim t hlt.le (tailFlag_le_last τ k (by omega)))
            (c.data.units t uTop) q (0 + 1) (by
              rw [hη]
              have h1 : s1.codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
              have h2 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
              omega)
            ((((virtualRel (closedA c.data t (hlt.le.trans (tailFlag_le_last τ k (by omega)))) c.R
                (c.data.units t uTop)).res (fullSupport _)
                (pointK (closedPt c t (hlt.le.trans (tailFlag_le_last τ k (by omega))) x.val.val hxs))
                (Set.subset_univ _)).f q).hom
              (betaRelAt c t η uTop hη_last
                (fun H => by
                  rw [hη] at H
                  have h2 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
                  have := H.1; omega)
                q (by
                  rw [hη]
                  have h2 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
                  omega) β)) =
          pushBdy (c.subB.atlas t uTop) (c.data.valid t uTop) c.R
            (t := ⟨s0, tailFlag_le_last τ (k + 1) (by omega)⟩)
            (s := ⟨s1, tailFlag_le_last τ k (by omega)⟩) hlt01
            (pointK (closedPt c t (tailFlag_le_last τ (k + 1) (by omega)) x.val.val hxs0))
            (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
              (x.val.property.trans (tailFlag_zero_le τ k (by omega)))))
            (pointK_compat _ _ _ rfl)
            ((s0.codim : ℤ) - s1.codim)
            (codim_dim t hlt01.le (tailFlag_le_last τ k (by omega)))
            (c.data.units t uTop) 0 (0 + 1) (by
              have h1 : s1.codim = k := tailFlag_codim c t h τ hτ hc k (by omega)
              have h2 : s0.codim = k + 1 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
              omega)
            ((((virtualRel (closedA c.data t (tailFlag_le_last τ (k + 1) (by omega))) c.R
                (c.data.units t uTop)).res (fullSupport _)
                (pointK (closedPt c t (tailFlag_le_last τ (k + 1) (by omega)) x.val.val hxs0))
                (Set.subset_univ _)).f 0).hom
              (betaRelAt c t (tailFlag τ (k + 1) (by omega)) uTop
                (tailFlag_last τ (k + 1) (by omega))
                (fun H => by
                  have h2 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
                  have := H.1; omega)
                0 (by
                  have h2 := tailFlag_codim c t h τ hτ hc (k + 1) (by omega)
                  omega) β)) := by
        rintro _ rfl _ _ _ _ rfl
        rfl
      dsimp only [localPush]
      exact haux (consFlag s0 (tailFlag τ k (by omega)) hlt01) hcons_eq hlt01 hxs0
        (by rw [consFlag_last, tailFlag_last]) (1 - ((s0.codim : ℤ) - s1.codim)) hdeg
    · refine Finset.sum_bij
        (fun s hs => ⟨s.1, s.2.1, fun heq => (Finset.mem_erase.mp hs).1 (Subtype.ext heq), s.2.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => let h := congrArg Subtype.val heq; Subtype.ext h)
        (fun s _ => ⟨⟨s.1, s.2.1, s.2.2.2⟩,
          Finset.mem_erase.mpr ⟨fun heq => s.2.2.1 (congrArg Subtype.val heq), Finset.mem_univ _⟩,
          rfl⟩)
        (fun s _ => by dsimp only [localPush]; exact (LinearMap.map_smul _ _ _).symm)
  · exact stepFinal_decomp c t h τ hτ hc x W β κ hβ hx (Wk ⟨p, Nat.lt_succ_self p⟩) (hWk_fst p le_rfl)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
