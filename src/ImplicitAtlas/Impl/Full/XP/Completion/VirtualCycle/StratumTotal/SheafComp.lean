import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafBase
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.LowProj

/-! Ranks of the strata and components of the stratified complex. -/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

/-! ## The filtration of the stratified complex by up-closed families of strata -/

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

scoped instance : Fintype (LinearExtension S) := inferInstanceAs (Fintype S)

variable (S) in
/-- A linear extension of the strata. -/
def rankIso : Fin (Fintype.card S) ≃o LinearExtension S :=
  Fintype.orderIsoFinOfCardEq (LinearExtension S) rfl

/-- The position of a stratum in the linear extension. -/
def rank (s : S) : ℕ := ((rankIso S).symm (toLinearExtension s)).val

theorem rank_mono {s t : S} (h : s ≤ t) : rank s ≤ rank t :=
  (rankIso S).symm.monotone (toLinearExtension.monotone h)

theorem rank_lt (s : S) : rank s < Fintype.card S := ((rankIso S).symm (toLinearExtension s)).isLt

theorem rank_injective : Function.Injective (rank (S := S)) := fun _ _ h =>
  (rankIso S).symm.injective (Fin.val_injective h)

/-- The stratum in position `m`. -/
def atRank (m : Fin (Fintype.card S)) : S := rankIso S m

theorem rank_atRank (m : Fin (Fintype.card S)) : rank (atRank (S := S) m) = m.val := by
  show ((rankIso S).symm (rankIso S m)).val = m.val
  rw [OrderIso.symm_apply_apply]

variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

theorem component_stratumIn_self (K : KSet X) (s : S) (q : ℤ)
    (z : stratumSummand SA hv R h K s q) :
    DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s
      (stratumIn SA hv R h K s q z) = z := by
  rw [DirectSum.component.of, dif_pos rfl]

theorem component_stratumIn_ne (K : KSet X) {s t : S} (hst : s ≠ t) (q : ℤ)
    (z : stratumSummand SA hv R h K s q) :
    DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) t
      (stratumIn SA hv R h K s q z) = 0 := by
  rw [DirectSum.component.of, dif_neg hst]

/-- The component of the differential on the stratum `s`. -/
theorem component_stratumD (K : KSet X) (s : S) (q : ℤ) (x : StratumTerm SA hv R h K q) :
    DirectSum.component R S (fun s => stratumSummand SA hv R h K s (q+1)) s
        (stratumD SA hv R h K q x) =
      TensorProduct.map (HA.flagD (stratumDiagram SA hv R h K s) q) LinearMap.id
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x) +
        HA.shiftSign R q • ∑ r : S,
          if h' : r ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim r + 1 then
            TensorProduct.map (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl)
              (coboundaryR SA R h'.1 h'.2)
              (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) r x)
          else 0 := by
  have key : (DirectSum.component R S (fun s => stratumSummand SA hv R h K s (q+1)) s).comp
        (stratumD SA hv R h K q) =
      (TensorProduct.map (HA.flagD (stratumDiagram SA hv R h K s) q) LinearMap.id).comp
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s) +
        HA.shiftSign R q • ∑ r : S,
          if h' : r ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim r + 1 then
            (TensorProduct.map (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl)
              (coboundaryR SA R h'.1 h'.2)).comp
              (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) r)
          else 0 := by
    refine DirectSum.linearMap_ext R fun u => ?_
    refine line_ext fun γ v => ?_
    change DirectSum.component R S (fun s => stratumSummand SA hv R h K s (q+1)) s
        (stratumD SA hv R h K q
          (stratumIn SA hv R h K u q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      TensorProduct.map (HA.flagD (stratumDiagram SA hv R h K s) q) LinearMap.id
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s
            (stratumIn SA hv R h K u q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) +
        (HA.shiftSign R q • ∑ r : S,
          if h' : r ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim r + 1 then
            (TensorProduct.map (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl)
              (coboundaryR SA R h'.1 h'.2)).comp
              (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) r)
          else 0) (stratumIn SA hv R h K u q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))
    rw [stratumD_tmul, map_add, map_smul, map_sum, LinearMap.smul_apply, LinearMap.coeFn_sum,
      Finset.sum_apply]
    refine congrArg₂ (· + ·) ?_ (congrArg (HA.shiftSign R q • ·) ?_)
    · by_cases hus : u = s
      · subst hus
        rw [component_stratumIn_self, component_stratumIn_self]
        rfl
      · rw [component_stratumIn_ne SA hv R h K hus, component_stratumIn_ne SA hv R h K hus,
          map_zero]
    · rw [Finset.sum_eq_single s, Finset.sum_eq_single u]
      · by_cases h' : u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1
        · rw [dif_pos h', dif_pos h', component_stratumIn_self, LinearMap.comp_apply,
            component_stratumIn_self]
          rfl
        · rw [dif_neg h', dif_neg h', map_zero, LinearMap.zero_apply]
      · intro r _ hr
        split_ifs with h'
        · rw [LinearMap.comp_apply, component_stratumIn_ne SA hv R h K (Ne.symm hr), map_zero]
        · rfl
      · intro hu
        exact absurd (Finset.mem_univ u) hu
      · intro r _ hr
        split_ifs with h'
        · rw [component_stratumIn_ne SA hv R h K hr]
        · rw [map_zero]
      · intro hs
        exact absurd (Finset.mem_univ s) hs
  have e := LinearMap.congr_fun key x
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.coeFn_sum, Finset.sum_apply] at e
  refine e.trans (congrArg _ (congrArg (HA.shiftSign R q • ·)
    (Finset.sum_congr rfl fun r _ => ?_)))
  split_ifs <;> rfl

theorem component_resTerm {K L : KSet X} (hKL : L.1 ⊆ K.1) (s : S) (q : ℤ)
    (x : StratumTerm SA hv R h K q) :
    DirectSum.component R S (fun s => stratumSummand SA hv R h L s q) s
        (resTerm SA hv R h hKL q x) =
      TensorProduct.map (HA.flagSumMap (strataRes SA hv R h hKL s) q) LinearMap.id
        (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x) := by
  have key : (DirectSum.component R S (fun s => stratumSummand SA hv R h L s q) s).comp
        (resTerm SA hv R h hKL q) =
      (TensorProduct.map (HA.flagSumMap (strataRes SA hv R h hKL s) q) LinearMap.id).comp
        (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s) := by
    refine DirectSum.linearMap_ext R fun u => ?_
    refine LinearMap.ext fun z => ?_
    change DirectSum.component R S (fun s => stratumSummand SA hv R h L s q) s
        (resTerm SA hv R h hKL q (stratumIn SA hv R h K u q z)) =
      TensorProduct.map (HA.flagSumMap (strataRes SA hv R h hKL s) q) LinearMap.id
        (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s
          (stratumIn SA hv R h K u q z))
    rw [resTerm_in]
    by_cases hus : u = s
    · subst hus
      rw [component_stratumIn_self, component_stratumIn_self]
    · rw [component_stratumIn_ne SA hv R h L hus, component_stratumIn_ne SA hv R h K hus,
        map_zero]
  exact LinearMap.congr_fun key x


end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
