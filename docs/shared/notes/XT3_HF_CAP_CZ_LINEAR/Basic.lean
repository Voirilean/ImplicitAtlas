import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.SmoothRegular
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.CanonicalIndex

/-!
# Proof of `CZLinearStep` (`XT3_HF_CAP_CZ_LINEAR`)

Assembles linear Conley–Zehnder index theory on `CZ.V n = Fin n → ℂ` (Pardon Def. 10.2.3(ii) &
§10.5; Robbin–Salamon 1993; Salamon–Zehnder 1992):
1. Existence and uniqueness of `CZ.index A k` for every continuous symplectic path with `A 0 = id`
   and `¬ CZ.crossing A 1`.
2. Homotopy invariance across continuous families keeping `B s 0 = id` and `¬ CZ.crossing (B s) 1`.
3. Unitary loop shift `j - i = 2 w` under `A(t) ↦ U(t) A(t) U(0)⁻¹`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Basic

open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.CappedGeometrySplit

theorem proved : CZLinearStep := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Existence and uniqueness of `CZ.index A k`
    intro A hcont hsymp h0 h1
    obtain ⟨k, hk⟩ := exists_index A hcont hsymp h0 h1
    refine ⟨k, hk, fun j hj => ?_⟩
    have hk_eq := index_eq_canonIndexVal h0 h1 hk
    have hj_eq := index_eq_canonIndexVal h0 h1 hj
    exact_mod_cast (hj_eq.trans hk_eq.symm)
  · -- Part 2: Homotopy invariance
    intro B hcont hsymp hend i j hi hj
    have hi_eq := index_eq_canonIndexVal (hend 0 (Set.left_mem_Icc.mpr zero_le_one)).1
      (hend 0 (Set.left_mem_Icc.mpr zero_le_one)).2 hi
    have hj_eq := index_eq_canonIndexVal (hend 1 (Set.right_mem_Icc.mpr zero_le_one)).1
      (hend 1 (Set.right_mem_Icc.mpr zero_le_one)).2 hj
    have hhom := canonIndexVal_homotopy hcont hsymp hend
    exact_mod_cast (hi_eq.trans (hhom.trans hj_eq.symm))
  · -- Part 3: Unitary loop shift
    intro A U θ w hAcont hAsymp hA0 hA1 hUcont hUsymp hUloop hθcont hθexp hθw i j hi hj
    have hshift0 : (((U 0).toLinearMap.restrictScalars ℝ).comp (A 0)).comp
        ((U 0).symm.toLinearMap.restrictScalars ℝ) = LinearMap.id := by
      ext v; simp [hA0]
    have hshift1 : ¬ CZ.crossing (fun t =>
        (((U t).toLinearMap.restrictScalars ℝ).comp (A t)).comp
          ((U 0).symm.toLinearMap.restrictScalars ℝ)) 1 := by
      rintro ⟨v, hv0, hv⟩
      apply hA1
      refine ⟨(U 0).symm v, fun h0 => hv0 (by
        have := congrArg (U 0) h0
        simpa only [LinearEquiv.apply_symm_apply, map_zero] using this), ?_⟩
      have h1 : U 0 (A 1 ((U 0).symm v)) = v := by
        simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
          hUloop] using hv
      have h2 := congrArg (U 0).symm h1
      simpa only [LinearEquiv.symm_apply_apply] using h2
    have hi_eq := index_eq_canonIndexVal hA0 hA1 hi
    have hj_eq := index_eq_canonIndexVal hshift0 hshift1 hj
    have hshift := canonIndexVal_unitary_shift A U θ w hAcont hAsymp hA0 hA1
      hUcont hUsymp hUloop hθcont hθexp hθw
    have hreal : ((j - i : ℤ) : ℝ) = ((2 * w : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Basic
end
