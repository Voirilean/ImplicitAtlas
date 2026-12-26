import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafFil

/-! The filtration of the stratified complex by up-closed families of strata. -/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof


variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

variable (hA : CoboundaryAnticommute SA)

theorem stageIncLin_injective (j : ℕ) (K : KSet X) (q : ℤ) :
    Function.Injective (stageIncLin SA hv R h j K q) :=
  fun x y hab => by
    have e : (stageIncLin SA hv R h j K q x).val = (stageIncLin SA hv R h j K q y).val :=
      congrArg Subtype.val hab
    exact Subtype.ext e

theorem gradedLin_exact (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) (K : KSet X)
    (q : ℤ) : Function.Exact (stageIncLin SA hv R h j K q) (gradedLin SA hv R h j s K q) := by
  intro x
  constructor
  · intro hx
    have hc : DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x.val = 0 := by
      apply contractLine_injective R (lineTriv SA s)
      rw [map_zero]
      exact hx
    have hm : x.val ∈ stageSub SA hv R h j K q := by
      intro r hr
      by_cases h1 : rank r + (j+1) < Fintype.card S
      · exact x.property r h1
      · have : r = s := rank_injective (by omega)
        rw [this]
        exact hc
    exact ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
  · rintro ⟨a, rfl⟩
    have val : (stageIncLin SA hv R h j K q a).val = a.val := rfl
    rw [gradedLin_apply, val, a.property s (show rank s + j < Fintype.card S by omega), map_zero]

theorem gradedLin_surjective (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S)
    (K : KSet X) (q : ℤ) : Function.Surjective (gradedLin SA hv R h j s K q) := by
  intro y
  let z : stratumSummand SA hv R h K s q := y ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] (lineTriv SA s).symm 1)
  have hm : stratumIn SA hv R h K s q z ∈ stageSub SA hv R h (j+1) K q := by
    intro r hr
    refine component_stratumIn_ne SA hv R h K (fun e => ?_) q z
    subst e
    omega
  refine ⟨⟨_, hm⟩, ?_⟩
  rw [gradedLin_apply]
  change contractLine R (lineTriv SA s) (DirectSum.component R S
    (fun s => stratumSummand SA hv R h K s q) s (stratumIn SA hv R h K s q z)) = y
  rw [component_stratumIn_self]
  refine (contractLine_tmul R (lineTriv SA s) y _).trans ?_
  rw [LinearEquiv.apply_symm_apply, Int.cast_one, one_smul]

theorem stageK_zero_subsingleton (K : KSet X) (i : ℤ) :
    Subsingleton (stageSub SA hv R h 0 K i) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have zero : ∀ x : stageSub SA hv R h 0 K i, x.val = 0 := fun x =>
    DirectSum.ext_component R fun s => by
      rw [map_zero]
      exact x.property s (by have := rank_lt s; omega)
  exact (zero a).trans (zero b).symm

theorem rank_step (j : Fin (Fintype.card S)) :
    rank (atRank (S := S) ⟨Fintype.card S - 1 - j.val, by omega⟩) + (j.val+1) =
      Fintype.card S := by
  rw [rank_atRank]
  show Fintype.card S - 1 - j.val + (j.val+1) = _
  omega

/-- The filtration of the stratified complex by the linear extension of the strata. -/
def stratumFiltration :
    KFiltration (stageK SA hv R h hA (Fintype.card S)) (Fintype.card S) where
  stage j := stageK SA hv R h hA j.val
  start K i := stageK_zero_subsingleton SA hv R h K i
  finish := rfl
  graded j := gradedK SA hv R h (atRank ⟨Fintype.card S - 1 - j.val, by omega⟩)
  inc j := stageArrow SA hv R h hA j.val
  proj j := gradedArrow SA hv R h hA j.val
    (atRank ⟨Fintype.card S - 1 - j.val, by omega⟩) (rank_step j)
  exactStep j K q :=
    ⟨stageIncLin_injective SA hv R h j.val K q,
      gradedLin_exact SA hv R h j.val _ (rank_step j) K q,
      gradedLin_surjective SA hv R h j.val _ (rank_step j) K q⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
