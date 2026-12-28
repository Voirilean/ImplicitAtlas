import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.AugTop

/-!
# The boundary projection of the pushforward into the top stratum
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

local instance (priority := high) decEqProperPush : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

attribute [local irreducible] ImplicitAtlas.Full.VA.StratumTotal.regradeShift
  ImplicitAtlas.Full.VA.StratumTotal.fixStratumBdy

/-- The boundary projection of the pushforward of a codimension one stratum. -/
theorem push_low (a : Proper c.F.X h) (ha : a.1.codim = 1)
    (h1 : cs c t h a.1 < cs c t h (c.top t h))
    (h2 : (topAtlas c t h).baseStrata.dim (cs c t h (c.top t h)) =
      (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1)
    (m : ℤ) (pf : m + 1 = m + (a.1.codim : ℤ)) (w : HA.flagSum (dRel c t h a.1) m) :
    (spl c t h).fwd₁ m (lowBdyOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
        (fullSupport _) h1 h2 m w) =
      (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) •
        bdFlag c.data t (top_lt c t h a) le_rfl (top_codim c t h) m (m+1) pf w := by
  have h3 : (topAtlas c t h).baseStrata.dim (cs c t h (c.top t h)) =
      (topAtlas c t h).baseStrata.dim (cs c t h a.1) + (0+1) := by omega
  refine LinearMap.congr_fun (show ((spl c t h).fwd₁ m).comp (lowBdyOp (topAtlas c t h)
      (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _) h1 h2 m) =
      (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) •
        bdFlag c.data t (top_lt c t h a) le_rfl (top_codim c t h) m (m+1) pf from
    flagSum_linearMap_ext fun p σ x => ?_) w
  rw [LinearMap.comp_apply]
  erw [LinearMap.smul_apply]
  rw [lowBdyOp_eq (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
    (fullSupport _) h1 h2 h3]
  unfold bdFlag
  rw [flagShift_in, LongExact.Split.fwd₁_in]
  refine Eq.trans ?_ (congrArg (fun z => (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • z)
    (flagShift_in _ _ m (m+1) pf p σ x)).symm
  have key : ∀ (m1 : ℤ) (e1 : m1 = m + 1 + (p : ℤ)) (pf' : m1 = m + (p : ℤ) + (a.1.codim : ℤ)),
      HA.castX ((boundaryK (closedT c t h) c.R (σ 0) (σ (Fin.last p))).obj (topK c t h)) e1
          (bdVertex c.data t (top_lt c t h a) le_rfl (top_codim c t h) (σ 0) (σ (Fin.last p))
            (m + (p : ℤ)) m1 pf' x) =
        bdVertex c.data t (top_lt c t h a) le_rfl (top_codim c t h) (σ 0) (σ (Fin.last p))
          (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega) x := by
    intro m1 e1 pf'
    subst e1
    exact castX_id c _ _ _
  have hl : lowComp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (fullSupport _) h1 0 h3
        (σ 0) (σ (Fin.last p)) (m + (p : ℤ)) (m + (p : ℤ)) (by omega) x =
      HA.shiftSign c.R (m + (p : ℤ)) • LinearMap.inl c.R _ _
        (bdVertex c.data t (top_lt c t h a) le_rfl (top_codim c t h) (σ 0) (σ (Fin.last p))
          (m + (p : ℤ)) (m + (p : ℤ) + 1) (by omega) x) := by
    unfold lowComp bdVertex
    rfl
  have hα : (spl c t h).α (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (m + (p : ℤ))
        (m + 1 + (p : ℤ)) (by omega)
        (lowComp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (fullSupport _) h1 0 h3
          (σ 0) (σ (Fin.last p)) (m + (p : ℤ)) (m + (p : ℤ)) (by omega) x) =
      HA.shiftSign c.R (m + (p : ℤ)) •
        bdVertex c.data t (top_lt c t h a) le_rfl (top_codim c t h) (σ 0) (σ (Fin.last p))
          (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega) x := by
    rw [hl, map_smul]
    exact congrArg (fun z => HA.shiftSign c.R (m + (p : ℤ)) • z)
      (key (m + (p : ℤ) + 1) (by ring) (by omega))
  refine (congrArg (fun z => ((-1 : c.R) ^ p) • HA.flagSumIn _ p (m+1)
    (HA.flagIn _ p (m + 1 + (p : ℤ)) σ z)) hα).trans ?_
  rw [map_smul, map_smul, smul_smul]
  have hs : ((-1 : c.R) ^ p) * HA.shiftSign c.R (m + (p : ℤ)) =
      ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : c.R) := by
    have hp : ((-1 : c.R) ^ p) = ((((-1 : ℤˣ) ^ (p : ℤ) : ℤˣ) : ℤ) : c.R) := by simp
    rw [shiftSign_eq_zpow, hp, ← Int.cast_mul, ← Units.val_mul, ← zpow_add,
      neg_one_zpow_congr (a := (p : ℤ) + (m + (p : ℤ))) (b := m) ⟨(p : ℤ), by ring⟩]
  rw [hs]
  exact Int.cast_smul_eq_zsmul c.R _ _

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
