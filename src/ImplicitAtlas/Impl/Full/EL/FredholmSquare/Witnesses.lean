import Mathlib
import ImplicitAtlas.Specs.Full.EL.FredholmSquare

/-!
# Witnesses for `Specs.Full.EL.FredholmSquare` (card EL04K)

Sanity checks of the definitions of Pardon, Lemma B.5.2 (B.5.7)--(B.5.9), pp. 145--146:

* the identity is Fredholm of index `0`;
* every operator between finite dimensional spaces is Fredholm, of index `dim W - dim Y`;
* the identity square satisfies all hypotheses of `comparison_criterion`;
* an explicit commutative square with injective, dense verticals and Fredholm rows whose kernel map
  is **not** surjective and whose rows have different indices.  So a commutative square alone never
  gives isomorphisms; the lifting property of p. 146 is a genuine hypothesis.

None of these is a regularity or Lockhart--McOwen statement; they only show that the definitions
have the intended meaning.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

section Identity

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem fredholmCondition_id : fredholmCondition (ContinuousLinearMap.id ℝ W) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · have : LinearMap.ker (ContinuousLinearMap.id ℝ W).toLinearMap = ⊥ := by
      ext x; simp
    rw [this]
    infer_instance
  · have : LinearMap.range (ContinuousLinearMap.id ℝ W).toLinearMap = ⊤ := by
      ext x; simp
    rw [this]
    haveI : Subsingleton (W ⧸ (⊤ : Submodule ℝ W)) := Submodule.subsingleton_quotient_iff_eq_top.mpr rfl
    infer_instance

theorem operatorIndex_id : operatorIndex (ContinuousLinearMap.id ℝ W) = 0 := by
  have hk : LinearMap.ker (ContinuousLinearMap.id ℝ W).toLinearMap = ⊥ := by
    ext x; simp
  have hr : LinearMap.range (ContinuousLinearMap.id ℝ W).toLinearMap = ⊤ := by
    ext x; simp
  unfold operatorIndex
  rw [hk, hr]
  haveI : Subsingleton (W ⧸ (⊤ : Submodule ℝ W)) := Submodule.subsingleton_quotient_iff_eq_top.mpr rfl
  simp [Module.finrank_zero_of_subsingleton]

end Identity

section FiniteDimensional

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Between finite dimensional spaces every bounded operator is Fredholm. -/
theorem fredholmCondition_of_finiteDimensional (D : W →L[ℝ] Y) : fredholmCondition D := by
  refine ⟨?_, inferInstance, inferInstance⟩
  have e : (LinearMap.range D.toLinearMap : Set Y) = Set.range D := LinearMap.range_coe _
  rw [← e]
  exact Submodule.closed_of_finiteDimensional _

/-- Rank--nullity: the index of an operator between finite dimensional spaces is
`dim W - dim Y`. -/
theorem operatorIndex_of_finiteDimensional (D : W →L[ℝ] Y) :
    operatorIndex D = (Module.finrank ℝ W : ℤ) - (Module.finrank ℝ Y : ℤ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range D.toLinearMap)
  unfold operatorIndex
  omega

end FiniteDimensional

section IdentitySquare

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The identity square satisfies every hypothesis of the comparison criterion of p. 146. -/
theorem identitySquare_bijective :
    Function.Bijective (squareKernelMap (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ W)
        (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ W) (fun _ => rfl)) ∧
      Function.Bijective (squareCokernelMap (ContinuousLinearMap.id ℝ W)
        (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.id ℝ W)
        (fun _ => rfl)) :=
  squareMaps_bijective_of_lift _ _ _ _ _ Function.injective_id Function.injective_id
    denseRange_id (fredholmCondition_id W) (fun x _ => ⟨x, rfl⟩)

end IdentitySquare

section Counterexample

/-- `D = id : ℝ → ℝ`, `D' = fst : ℝ × ℝ → ℝ`, `i = inl`, `j = id`: a commutative square. -/
theorem counterSquare_comm (x : ℝ) :
    (ContinuousLinearMap.fst ℝ ℝ ℝ) ((ContinuousLinearMap.inl ℝ ℝ ℝ) x) =
      (ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.id ℝ ℝ) x) := rfl

/-- Both verticals injective, `j` dense, both rows Fredholm, and nevertheless the induced map on
kernels is not surjective: the kernel of `D'` contains `(0, 1)`.  The lifting property
`D' x ∈ range j → x ∈ range i` fails at `x = (0, 1)`. -/
theorem counterSquare_kernelMap_not_surjective :
    ¬ Function.Surjective (squareKernelMap (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) counterSquare_comm) := by
  intro hs
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap := by
    simp
  obtain ⟨x, hx⟩ := hs ⟨((0 : ℝ), (1 : ℝ)), hmem⟩
  have hv := congrArg Subtype.val hx
  rw [squareKernelMap_val] at hv
  simp at hv

/-- The two rows of the same square have different indices (`0` and `1`), so no isomorphism of
kernels and cokernels can hold here. -/
theorem counterSquare_index_ne :
    operatorIndex (ContinuousLinearMap.id ℝ ℝ) ≠ operatorIndex (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rw [operatorIndex_of_finiteDimensional, operatorIndex_of_finiteDimensional]
  simp [Module.finrank_prod]

end Counterexample

end ImplicitAtlas.Full.EL
end
