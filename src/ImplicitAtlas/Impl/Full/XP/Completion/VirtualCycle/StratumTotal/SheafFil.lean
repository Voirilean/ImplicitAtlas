import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafStage

/-! The inclusions and graded projections of the filtration of the stratified complex. -/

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

theorem gradedK_d (s : S) (K : KSet X) (i : ℤ) :
    ((gradedK SA hv R h s).obj K).d i (i+1) =
      ModuleCat.ofHom (HA.flagD (stratumDiagram SA hv R h K s) i) :=
  HA.totalDiagram_d (stratumDiagram SA hv R h K s) i

theorem gradedK_res (s : S) (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (gradedK SA hv R h s).res K L hKL = HA.totalMap (strataRes SA hv R h hKL s) := rfl

/-- The projection of a step of the filtration to its new graded piece, on one degree. -/
def gradedLin (j : ℕ) (s : S) (K : KSet X) (q : ℤ) :
    stageSub SA hv R h (j+1) K q →ₗ[R] HA.flagSum (stratumDiagram SA hv R h K s) q :=
  ((contractLine R (lineTriv SA s)).comp
    (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s)).comp
    (stageSub SA hv R h (j+1) K q).subtype

theorem gradedLin_apply (j : ℕ) (s : S) (K : KSet X) (q : ℤ)
    (x : stageSub SA hv R h (j+1) K q) :
    gradedLin SA hv R h j s K q x = contractLine R (lineTriv SA s)
      (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x.val) := rfl

theorem gradedLin_d (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) (K : KSet X) (i : ℤ)
    (x : stageSub SA hv R h (j+1) K i) :
    HA.flagD (stratumDiagram SA hv R h K s) i (gradedLin SA hv R h j s K i x) =
      gradedLin SA hv R h j s K (i+1) (stageD SA hv R h (j+1) K i x) := by
  have val : (stageD SA hv R h (j+1) K i x).val = stratumD SA hv R h K i x.val := rfl
  rw [gradedLin_apply, gradedLin_apply, val, component_stratumD, Finset.sum_eq_zero, smul_zero,
    add_zero]
  · exact (contractLine_map R (lineTriv SA s) _ _).symm
  intro r _
  split_ifs with h'
  · have hr : rank r + (j+1) < Fintype.card S := by
      have h1 : rank r ≤ rank s := rank_mono h'.1
      have h2 : rank r ≠ rank s := fun e => by
        have := rank_injective e
        subst this
        omega
      omega
    rw [x.property r hr, map_zero]
  · rfl

/-- The projection of a step of the filtration to its new graded piece, on one compactum. -/
def gradedHom (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) (K : KSet X) :
    stageC SA hv R h hA (j+1) K ⟶ (gradedK SA hv R h s).obj K where
  f q := ModuleCat.ofHom (gradedLin SA hv R h j s K q)
  comm' i k hik := by
    rw [ComplexShape.up_Rel] at hik
    subst hik
    rw [stageC_d, gradedK_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => gradedLin_d SA hv R h j s hs K i x)

/-- The inclusion of consecutive steps of the filtration, on one degree. -/
def stageIncLin (j : ℕ) (K : KSet X) (q : ℤ) :
    stageSub SA hv R h j K q →ₗ[R] stageSub SA hv R h (j+1) K q :=
  Submodule.inclusion (fun x (hx : x ∈ stageSub SA hv R h j K q) s hs => hx s (by omega))

/-- The inclusion of consecutive steps of the filtration. -/
def stageInc (j : ℕ) (K : KSet X) : stageC SA hv R h hA j K ⟶ stageC SA hv R h hA (j+1) K where
  f q := ModuleCat.ofHom (stageIncLin SA hv R h j K q)
  comm' i k hik := by
    rw [ComplexShape.up_Rel] at hik
    subst hik
    rw [stageC_d, stageC_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)

theorem stageInc_val (j : ℕ) (K : KSet X) (q : ℤ) (x : stageSub SA hv R h j K q) :
    (((stageInc SA hv R h hA j K).f q).hom x).val = x.val := rfl

theorem stageRes_val (j : ℕ) {K L : KSet X} (hKL : L.1 ⊆ K.1) (q : ℤ)
    (x : stageSub SA hv R h j K q) :
    (((stageResHom SA hv R h hA j hKL).f q).hom x).val = resTerm SA hv R h hKL q x.val := rfl

theorem gradedHom_apply (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) (K : KSet X)
    (q : ℤ) (x : stageSub SA hv R h (j+1) K q) :
    ((gradedHom SA hv R h hA j s hs K).f q).hom x = gradedLin SA hv R h j s K q x := rfl

theorem stageInc_res (j : ℕ) {K L : KSet X} (hKL : L.1 ⊆ K.1) :
    stageResHom SA hv R h hA j hKL ≫ stageInc SA hv R h hA j L =
      stageInc SA hv R h hA j K ≫ stageResHom SA hv R h hA (j+1) hKL := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  refine (stageInc_val SA hv R h hA j L q _).trans ?_
  refine (stageRes_val SA hv R h hA j hKL q x).trans ?_
  refine Eq.trans ?_ (stageRes_val SA hv R h hA (j+1) hKL q _).symm
  exact congrArg _ (stageInc_val SA hv R h hA j K q x).symm

theorem gradedHom_res (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) {K L : KSet X}
    (hKL : L.1 ⊆ K.1) :
    stageResHom SA hv R h hA (j+1) hKL ≫ gradedHom SA hv R h hA j s hs L =
      gradedHom SA hv R h hA j s hs K ≫ (gradedK SA hv R h s).res K L hKL := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, gradedK_res]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  refine (gradedHom_apply SA hv R h hA j s hs L q _).trans ?_
  change gradedLin SA hv R h j s L q (((stageResHom SA hv R h hA (j+1) hKL).f q).hom x) =
    HA.flagSumMap (strataRes SA hv R h hKL s) q
      (((gradedHom SA hv R h hA j s hs K).f q).hom x)
  rw [gradedHom_apply, gradedLin_apply, gradedLin_apply, stageRes_val, component_resTerm]
  exact contractLine_map R (lineTriv SA s) _ _

/-- The inclusion of consecutive steps as a morphism of presheaves. -/
def stageArrow (j : ℕ) : KArrow (stageK SA hv R h hA j) (stageK SA hv R h hA (j+1)) where
  app K := stageInc SA hv R h hA j K
  naturality _ _ hKL := stageInc_res SA hv R h hA j hKL

/-- The graded projection as a morphism of presheaves. -/
def gradedArrow (j : ℕ) (s : S) (hs : rank s + (j+1) = Fintype.card S) :
    KArrow (stageK SA hv R h hA (j+1)) (gradedK SA hv R h s) where
  app K := gradedHom SA hv R h hA j s hs K
  naturality _ _ hKL := gradedHom_res SA hv R h hA j s hs hKL

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
