import Mathlib
import VirtualFundamentalClass.Specs.BundleOrientation
import ImplicitAtlas.Impl.Full.HA.GenericShuffle.Main
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

/-!
# SA06B · the standard simplex and the half-space cocycle of `(ℝ^r, ℝ^r ∖ 0)`

Proofs used by `Specs/Full/SA/ThomEuler.lean`: the affine simplex `[-(e₁+…+e_r), e₁, …, e_r]`
is a relative cycle generating `H_r(ℝ^r, ℝ^r ∖ 0)`, and the determinant cochain supported on the
tuple `(ℝ^r, x₁ > 0, …, x_r > 0)` is closed.
-/

noncomputable section
namespace ImplicitAtlas.Full.SA

section Standard
variable (R : Type) [CommRing R] (r : ℕ)

/-- The vertices `-(e₁+…+e_r), e₁, …, e_r` of the standard simplex around the origin. -/
def standardVertices : Fin (r + 1) → VFC.Rn r :=
  Fin.cons (-∑ i, EuclideanSpace.single i (1 : ℝ)) (fun i => EuclideanSpace.single i 1)

theorem sum_standardVertices : ∑ i, standardVertices r i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [standardVertices]

theorem standardVertices_affineIndependent : AffineIndependent ℝ (standardVertices r) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have hj (j : Fin r) : w j.succ = w 0 := by
    have h' := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) h
    rw [Fin.sum_univ_succ] at h'
    simp only [standardVertices, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, map_neg,
      map_sum, map_zero, PiLp.proj_apply, EuclideanSpace.single_apply, smul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero] at h'
    linarith
  have h0 : w 0 = 0 := by
    rw [Fin.sum_univ_succ] at hw
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
    have : ((r : ℝ) + 1) * w 0 = 0 := by linear_combination hw
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  intro i
  refine Fin.cases h0 (fun j => (hj j).trans h0) i

theorem standardSimplex_barycentre :
    HA.GenericShuffle.affineSimplex (standardVertices r)
      (HA.GenericShuffle.barycentre r) = 0 := by
  change ∑ i, (((((r + 1 : ℕ) : NNReal)⁻¹ : NNReal)) : ℝ) • standardVertices r i = 0
  rw [← Finset.smul_sum, sum_standardVertices, smul_zero]

/-- The standard affine simplex is a relative cycle generating `H_r(ℝ^r, ℝ^r ∖ 0)`. -/
theorem exists_standardCycle :
    ∃ z : (HA.singularPair R ({0}ᶜ : Set (VFC.Rn r))).cycles r,
      (HA.singularPair R ({0}ᶜ : Set (VFC.Rn r))).iCycles r z =
        ((HA.singularPairProj R ({0}ᶜ : Set (VFC.Rn r))).f r).hom
          (Finsupp.single (HA.GenericShuffle.affineSimplex (standardVertices r)) (1 : R)) ∧
      Function.Bijective
        (fun a : R => a • (HA.singularPair R ({0}ᶜ : Set (VFC.Rn r))).homologyπ r z) :=
  HA.affineSimplex_generates R (VFC.Rn r) r finrank_euclideanSpace_fin (standardVertices r)
    (standardVertices_affineIndependent r) _ (fun _ => rfl) (HA.GenericShuffle.barycentre r)
    (HA.GenericShuffle.barycentre_ne_zero r) (standardSimplex_barycentre r)

end Standard

section HalfSpace
variable (r : ℕ)

/-- The tuple `(ℝ^r, x₁ > 0, …, x_r > 0)`. -/
def halfSpaceTop : Fin (r + 1) → Option (Fin r × Bool) := Fin.cons none (fun i => some (i, true))

theorem halfSpaceTop_injective : Function.Injective (halfSpaceTop r) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, fun i j h => ?_⟩
  · rintro ⟨i, hi⟩
    exact Option.some_ne_none _ hi
  · exact (Prod.mk.inj (Option.some.inj h)).1

/-- The incidence matrix of a tuple against `halfSpaceTop`; its determinant is the sign of the
permutation if the tuple is a permutation of `halfSpaceTop`, and `0` otherwise. -/
def halfSpaceMatrix (t : Fin (r + 1) → Option (Fin r × Bool)) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun j k => if t k = halfSpaceTop r j then 1 else 0

theorem halfSpace_boundary_det (t : Fin (r + 2) → Option (Fin r × Bool))
    (hopp : ∀ k m j, t k = some (j, false) → t m = some (j, true) → False) :
    ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) * (halfSpaceMatrix r (t ∘ i.succAbove)).det = 0 := by
  let N : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := Matrix.of fun a k =>
    Fin.cons (α := fun _ => ℤ) 1 (fun j => if t k = halfSpaceTop r j then 1 else 0) a
  have hexp : N.det =
      ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) * (halfSpaceMatrix r (t ∘ i.succAbove)).det := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : N 0 i = 1 := rfl
    have h2 : N.submatrix Fin.succ i.succAbove = halfSpaceMatrix r (t ∘ i.succAbove) := by
      ext j k
      rfl
    rw [h1, h2, mul_one]
  rw [← hexp]
  by_cases h : ∃ k j, t k = some (j, false)
  · obtain ⟨k, j, hk⟩ := h
    refine Matrix.det_eq_zero_of_row_eq_zero j.succ.succ fun m => ?_
    change (if t m = some (j, true) then (1 : ℤ) else 0) = 0
    exact if_neg fun hm => hopp k m j hk hm
  · have hrange (k : Fin (r + 2)) : ∃ j, t k = halfSpaceTop r j := by
      rcases hk : t k with _ | ⟨j, b⟩
      · exact ⟨0, rfl⟩
      · cases b
        · exact absurd ⟨k, j, hk⟩ h
        · exact ⟨j.succ, rfl⟩
    refine Matrix.exists_vecMul_eq_zero_iff.mp
      ⟨Fin.cons (α := fun _ => ℤ) (-1) (fun _ => 1), ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · funext k
      obtain ⟨j₀, hj₀⟩ := hrange k
      have hsum : ∑ j, (if t k = halfSpaceTop r j then (1 : ℤ) else 0) = 1 := by
        simp only [hj₀, (halfSpaceTop_injective r).eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      change ∑ a, (Fin.cons (α := fun _ => ℤ) (-1) (fun _ => 1) a) * N a k = 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
      change (-1 : ℤ) * 1 + ∑ j, (if t k = halfSpaceTop r j then (1 : ℤ) else 0) = 0
      rw [hsum]
      norm_num

end HalfSpace

end ImplicitAtlas.Full.SA
end
