import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafComp

/-! The stages of the filtration of the stratified complex. -/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof


variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

/-- The elements supported on the last `j` strata of the linear extension. -/
def stageSub (j : ℕ) (K : KSet X) (q : ℤ) : Submodule R (StratumTerm SA hv R h K q) where
  carrier := {x | ∀ s : S, rank s + j < Fintype.card S →
    DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x = 0}
  add_mem' ha hb s hs := by rw [map_add, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := map_zero _
  smul_mem' c x hx s hs := by rw [map_smul, hx s hs, smul_zero]

theorem stageSub_d (j : ℕ) (K : KSet X) (q : ℤ) (x : StratumTerm SA hv R h K q)
    (hx : x ∈ stageSub SA hv R h j K q) :
    stratumD SA hv R h K q x ∈ stageSub SA hv R h j K (q+1) := by
  intro s hs
  rw [component_stratumD, hx s hs, map_zero, zero_add, Finset.sum_eq_zero, smul_zero]
  intro r _
  split_ifs with h'
  · rw [hx r (lt_of_le_of_lt (Nat.add_le_add_right (rank_mono h'.1) j) hs), map_zero]
  · rfl

theorem stageSub_res (j : ℕ) {K L : KSet X} (hKL : L.1 ⊆ K.1) (q : ℤ)
    (x : StratumTerm SA hv R h K q) (hx : x ∈ stageSub SA hv R h j K q) :
    resTerm SA hv R h hKL q x ∈ stageSub SA hv R h j L q := by
  intro s hs
  rw [component_resTerm, hx s hs, map_zero]

/-- The differential on a step of the filtration. -/
def stageD (j : ℕ) (K : KSet X) (q : ℤ) :
    stageSub SA hv R h j K q →ₗ[R] stageSub SA hv R h j K (q+1) :=
  (stratumD SA hv R h K q).restrict (stageSub_d SA hv R h j K q)

variable (hA : CoboundaryAnticommute SA)

/-- A step of the filtration on one compactum. -/
def stageC (j : ℕ) (K : KSet X) : ComplexOf R :=
  CochainComplex.of (fun q => ModuleCat.of R (stageSub SA hv R h j K q))
    (fun q => ModuleCat.ofHom (stageD SA hv R h j K q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (stratumD_sq SA hv R h K hA q x.val))

theorem stageC_d (j : ℕ) (K : KSet X) (q : ℤ) :
    (stageC SA hv R h hA j K).d q (q+1) = ModuleCat.ofHom (stageD SA hv R h j K q) :=
  CochainComplex.of_d _ _ _ q

/-- Restriction on a step of the filtration. -/
def stageResHom (j : ℕ) {K L : KSet X} (hKL : L.1 ⊆ K.1) :
    stageC SA hv R h hA j K ⟶ stageC SA hv R h hA j L where
  f q := ModuleCat.ofHom ((resTerm SA hv R h hKL q).restrict
    (stageSub_res SA hv R h j hKL q))
  comm' i k hik := by
    rw [ComplexShape.up_Rel] at hik
    subst hik
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [stageC_d, stageC_d]
    exact Subtype.ext (resTerm_stratumD SA hv R h hKL i x.val).symm

/-- A step of the filtration as a presheaf on compacta. -/
def stageK (j : ℕ) : KComplex R X where
  obj K := stageC SA hv R h hA j K
  res K L hKL := stageResHom SA hv R h hA j hKL
  res_id K := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (resTerm_id SA hv R h K q) x.val)
  res_comp K L M hKL hLM := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (resTerm_comp SA hv R h hKL hLM q x.val)

/-- The relative virtual cochains of `X_{≤ s}`, pushed forward to `X`. -/
def gradedK (s : S) : KComplex R X :=
  pushK (isClosed_closedStratum SA.baseStrata s) (virtualRel (closedAtlas SA hv s) R h)

/-- A trivialization of the orientation line of `s`. -/
def lineTriv (s : S) : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ :=
  Classical.choice (SA.orientData.line s).rankOne

theorem contractLine_map {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {L : Type} [AddCommGroup L] (lam : L ≃ₗ[ℤ] ℤ) (f : M →ₗ[R] N)
    (w : M ⊗[R] (R ⊗[ℤ] L)) :
    contractLine R lam (TensorProduct.map f LinearMap.id w) = f (contractLine R lam w) := by
  have key : (contractLine R lam).comp (TensorProduct.map f LinearMap.id) =
      f.comp (contractLine R (M := M) lam) := by
    refine line_ext fun m l => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      contractLine_tmul, contractLine_tmul, map_smul]
  exact LinearMap.congr_fun key w

theorem contractLine_injective {M : Type} [AddCommGroup M] [Module R M] {L : Type}
    [AddCommGroup L] (lam : L ≃ₗ[ℤ] ℤ) : Function.Injective (contractLine R (M := M) lam) := by
  let inv : M →ₗ[R] M ⊗[R] (R ⊗[ℤ] L) :=
    (TensorProduct.mk R M (R ⊗[ℤ] L)).flip ((1 : R) ⊗ₜ[ℤ] lam.symm 1)
  have key : inv.comp (contractLine R (M := M) lam) = LinearMap.id := by
    refine line_ext fun m l => ?_
    rw [LinearMap.comp_apply, contractLine_tmul, LinearMap.id_apply]
    show ((((lam l : ℤ)) : R) • m) ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] lam.symm 1) =
      m ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] l)
    rw [Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
    congr 2
    rw [← map_zsmul lam.symm, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  intro a b hab
  have ha := LinearMap.congr_fun key a
  have hb := LinearMap.congr_fun key b
  rw [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]


end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
