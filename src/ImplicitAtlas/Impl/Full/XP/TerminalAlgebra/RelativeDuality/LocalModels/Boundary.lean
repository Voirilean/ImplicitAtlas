import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.HalfSpace
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.ZeroDim

/-!
# The boundary of the half-space as `ℝ^{n-1}`

The boundary of `EuclideanHalfSpace (m+1)` is the set of points with vanishing
first coordinate, homeomorphic to `EuclideanSpace ℝ (Fin m)` by dropping the
first coordinate.  Hence its point local homology is that of `ℝ^{n-1}`
(including the zero-dimensional case `n = 1`).
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section

namespace ImplicitAtlas.Full.XP.LocalModels

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.PointHomotopy

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- The boundary points of the half-space `EuclideanHalfSpace (m+1)` are the points
whose first coordinate vanishes. -/
theorem boundaryPoints_halfspace_eq_succ (m : ℕ) :
    boundaryPoints (m+1) (EuclideanHalfSpace (m+1)) =
      {y : EuclideanHalfSpace (m+1) | y.1 0 = 0} := by
  ext y
  simp only [boundaryPoints, interiorPoints, Set.mem_compl_iff, Set.mem_setOf_eq]
  constructor
  · intro hy
    by_contra hne
    have hpos : 0 < y.1 0 := lt_of_le_of_ne y.2 (Ne.symm hne)
    apply hy
    refine ⟨PartialHomeomorph.refl (EuclideanHalfSpace (m+1)), ?_, ?_, ?_⟩
    · exact chartedSpaceSelf_atlas.mpr rfl
    · simp
    · simpa using hpos
  · intro hy hmem
    obtain ⟨e, he, -, hpos⟩ := hmem
    rw [chartedSpaceSelf_atlas.mp he] at hpos
    simp at hpos
    rw [hy] at hpos
    exact lt_irrefl _ hpos

/-- Dropping the first coordinate gives a homeomorphism from the boundary of the
`(m+1)`-dimensional half-space to `ℝ^m`. -/
def boundaryHomeomorph (m : ℕ) :
    ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) ≃ₜ EuclideanSpace ℝ (Fin m) where
  toFun y := eucOfFun (fun i : Fin m => y.1.1 i.succ)
  invFun z :=
    ⟨⟨eucOfFun (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ))), by
        show 0 ≤ (eucOfFun (n := m+1)
          (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)))) (0 : Fin (m+1))
        change 0 ≤ (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)) : Fin (m+1) → ℝ) 0
        rw [Fin.cons_zero]⟩, by
        rw [boundaryPoints_halfspace_eq_succ m]
        show (eucOfFun (n := m+1)
          (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)))) (0 : Fin (m+1)) = 0
        change (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)) : Fin (m+1) → ℝ) 0 = 0
        rw [Fin.cons_zero]⟩
  left_inv y := by
    apply Subtype.ext
    apply EuclideanHalfSpace.ext
    apply (WithLp.equiv 2 (Fin (m+1) → ℝ)).injective
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have hy0 : y.1.1 0 = 0 := by
        have hy : y.1 ∈ boundaryPoints (m+1) (EuclideanHalfSpace (m+1)) := y.2
        exact (Set.ext_iff.mp (boundaryPoints_halfspace_eq_succ m) y.1).mp hy
      show (Fin.cons (0 : ℝ) (fun i : Fin m =>
          eucOfFun (fun k : Fin m => y.1.1 k.succ) i) : Fin (m+1) → ℝ) 0 = y.1.1 0
      rw [Fin.cons_zero, hy0]
    · show (Fin.cons (0 : ℝ) (fun i : Fin m =>
          eucOfFun (fun k : Fin m => y.1.1 k.succ) i) : Fin (m+1) → ℝ) i.succ = y.1.1 i.succ
      rw [Fin.cons_succ]
      rfl
  right_inv z := by
    apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    funext i
    change eucOfFun (fun k : Fin m =>
      (eucOfFun (n := m+1) (Fin.cons (0 : ℝ) (fun j : Fin m => (z j : ℝ)))) k.succ) i = z i
    change (Fin.cons (0 : ℝ) (fun j : Fin m => (z j : ℝ)) : Fin (m+1) → ℝ) i.succ = z i
    rw [Fin.cons_succ]
  continuous_toFun := by
    apply continuous_pi
    intro i
    show Continuous fun y : ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1))) =>
      y.1.1 i.succ
    exact (EuclideanSpace.proj i.succ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · show Continuous fun z : EuclideanSpace ℝ (Fin m) =>
        (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)) : Fin (m+1) → ℝ) 0
      simp only [Fin.cons_zero]
      exact continuous_const
    · show Continuous fun z : EuclideanSpace ℝ (Fin m) =>
        (Fin.cons (0 : ℝ) (fun i : Fin m => (z i : ℝ)) : Fin (m+1) → ℝ) i.succ
      simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj i).continuous

/-- Local homology of the boundary of the half-space in degree `n-1` is `R`. -/
theorem boundary_point_iso (R : Type) [CommRing R] (m : ℕ)
    (y : ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1)))) :
    Nonempty (pointH R y m ≅ ModuleCat.of R R) := by
  let e := boundaryHomeomorph m
  let z : EuclideanSpace ℝ (Fin m) := e y
  have hL : pointH R y m ≃ₗ[R] pointH R z m := pointHomeomorph R e y m
  cases m with
  | zero =>
    obtain ⟨iso1⟩ := zero_dim_iso R
    have hz : z = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim z 0
    refine ⟨(isoOfLinearEquiv R (pointH R y 0) (pointH R z 0) hL).trans ?_⟩
    rw [hz]
    exact iso1
  | succ m' =>
    haveI : NeZero (m'+1) := ⟨Nat.succ_ne_zero m'⟩
    obtain ⟨iso1⟩ := euclidean_point_iso R z
    exact ⟨(isoOfLinearEquiv R (pointH R y (m'+1)) (pointH R z (m'+1)) hL).trans iso1⟩

/-- Local homology of the boundary vanishes in degrees other than `n-1`. -/
theorem boundary_point_vanish (R : Type) [CommRing R] (m : ℕ)
    (y : ↥(boundaryPoints (m+1) (EuclideanHalfSpace (m+1)))) (k : ℕ) (hk : k ≠ m) :
    Subsingleton ↥(pointH R y k) := by
  let e := boundaryHomeomorph m
  let z : EuclideanSpace ℝ (Fin m) := e y
  have hL : pointH R y k ≃ₗ[R] pointH R z k := pointHomeomorph R e y k
  cases m with
  | zero =>
    have hz : z = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim z 0
    have h0 := zero_dim_vanish R k hk
    have h0' : Subsingleton ↥(pointH R z k) := by rw [hz]; exact h0
    exact ⟨fun a b => hL.injective (Subsingleton.elim (hL a) (hL b))⟩
  | succ m' =>
    haveI : NeZero (m'+1) := ⟨Nat.succ_ne_zero m'⟩
    have h0 := euclidean_point_vanish R z k hk
    exact ⟨fun a b => hL.injective (Subsingleton.elim (hL a) (hL b))⟩

end ImplicitAtlas.Full.XP.LocalModels
end
