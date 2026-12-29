import ImplicitAtlas.Specs.Full.EL.FredholmLine

/-! Comparison across two admissible weights using the stabilization exact sequence. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL

theorem surj_of_index_comparison {W Y U V F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {L : F →ₗ[ℝ] Y} {M : F →ₗ[ℝ] V}
    (hA : fredholmCondition A) (hB : fredholmCondition B) (hi : operatorIndex A = operatorIndex B)
    (j : W →ₗ[ℝ] U) (hj : Function.Injective j)
    (hc : ∀ w a, A w = L a → B (j w) = M a)
    (hs : Function.Surjective (stabilizedValue B M)) :
    Function.Surjective (stabilizedValue A L) := by
  haveI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  haveI : FiniteDimensional ℝ (operatorKernel B) := hB.2.1
  haveI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  haveI : FiniteDimensional ℝ (operatorCokernel B) := hB.2.2
  let k : operatorKernel A →ₗ[ℝ] operatorKernel B :=
    (j.comp (LinearMap.ker A.toLinearMap).subtype).codRestrict _ (by
      intro w
      change B (j w) = 0
      rw [← M.map_zero]
      have hw : A w = 0 := w.property
      exact hc _ 0 (hw.trans L.map_zero.symm))
  have hk : Function.Injective k := by
    intro x y h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  have hk' := LinearMap.finrank_le_finrank_of_injective hk
  change (Module.finrank ℝ (operatorKernel A) : ℤ) - Module.finrank ℝ (operatorCokernel A) =
    (Module.finrank ℝ (operatorKernel B) : ℤ) - Module.finrank ℝ (operatorCokernel B) at hi
  have hr : Module.finrank ℝ (operatorCokernel A) ≤ Module.finrank ℝ (operatorCokernel B) := by
    omega
  let a := stabilizationBoundary A L
  let b := stabilizationBoundary B M
  have hker : LinearMap.ker a ≤ LinearMap.ker b := by
    intro x hx
    change (LinearMap.range A.toLinearMap).mkQ (L x) = 0 at hx
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨j w,hc w x hw⟩
  have hβ : LinearMap.range b = ⊤ := LinearMap.range_eq_top.mpr
    ((stabilization_surjective_iff B M).mp hs)
  have hα := a.finrank_range_add_finrank_ker
  have hβ' := b.finrank_range_add_finrank_ker
  rw [hβ, finrank_top] at hβ'
  have hle := Submodule.finrank_mono hker
  apply (stabilization_surjective_iff A L).mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℝ (LinearMap.range a) = _
  have hu := (LinearMap.range a).finrank_le
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
