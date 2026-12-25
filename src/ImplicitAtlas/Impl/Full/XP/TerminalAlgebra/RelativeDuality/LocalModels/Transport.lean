import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Euclidean

/-!
# Transport of the Euclidean local model from the origin to arbitrary points

Translation is a homeomorphism of `EuclideanSpace ℝ (Fin n)`, and point local
homology is invariant under homeomorphisms.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section

namespace ImplicitAtlas.Full.XP.LocalModels

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- Translation by `x` as a homeomorphism of Euclidean space. -/
def translateHomeomorph (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun y := y + x
  invFun y := y - x
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- An isomorphism of `ModuleCat` from an equivalence of the underlying types. -/
def isoOfLinearEquiv (R : Type) [CommRing R] (M N : ModuleCat.{0} R)
    (e : ↥M ≃ₗ[R] ↥N) : M ≅ N where
  hom := ModuleCat.ofHom (e : ↥M →ₗ[R] ↥N)
  inv := ModuleCat.ofHom (e.symm : ↥N →ₗ[R] ↥M)
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x

/-- Local homology of `ℝ^{m+1}` at any point is `R` in top degree. -/
theorem euclidean_point_iso (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    Nonempty (pointH R x n ≅ ModuleCat.of R R) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨iso0⟩ := euclidean_zero_iso R m
  let e := translateHomeomorph (m+1) x
  have he0 : e 0 = x := by
    show (0 : EuclideanSpace ℝ (Fin (m+1))) + x = x
    exact zero_add x
  have hL : pointH R (0 : EuclideanSpace ℝ (Fin (m+1))) (m+1) ≃ₗ[R] pointH R x (m+1) := by
    have h := pointHomeomorph R e 0 (m+1)
    rwa [he0] at h
  exact ⟨(isoOfLinearEquiv R (pointH R 0 (m+1)) (pointH R x (m+1)) hL).symm.trans iso0⟩

/-- Local homology of `ℝ^{m+1}` at any point vanishes in all degrees other than `n`. -/
theorem euclidean_point_vanish (R : Type) [CommRing R] {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≠ n) :
    Subsingleton ↥(pointH R x k) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : Subsingleton ↥(pointH R (0 : EuclideanSpace ℝ (Fin (m+1))) k) :=
    euclidean_zero_vanish R m k hk
  let e := translateHomeomorph (m+1) x
  have he0 : e 0 = x := by
    show (0 : EuclideanSpace ℝ (Fin (m+1))) + x = x
    exact zero_add x
  have hL : pointH R (0 : EuclideanSpace ℝ (Fin (m+1))) k ≃ₗ[R] pointH R x k := by
    have h := pointHomeomorph R e 0 k
    rwa [he0] at h
  exact ⟨fun a b => hL.symm.injective (Subsingleton.elim (hL.symm a) (hL.symm b))⟩

end ImplicitAtlas.Full.XP.LocalModels
end
