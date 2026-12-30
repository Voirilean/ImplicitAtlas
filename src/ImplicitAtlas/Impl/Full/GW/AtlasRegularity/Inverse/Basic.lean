import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.AN.NeumannCorrection.Uniform

/-!
# Pardon B.7: Approximate right inverse, corrected right inverse, and evaluation kernel

Proves `ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck.Inverse`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Inverse.Basic

open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck

private lemma kernelEvaluationIso_of_index
    {B : Type 1} [TopologicalSpace B]
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (s : Family B Z)
    (hL0 : ∀ κ : s.K, s.L 0 κ.val = κ) :
    KernelEvaluationIso (s.f 0).F (s.L 0) := by
  constructor
  · intro a b hab
    have ha : s.L 0 a.val = ⟨a.val, LinearMap.mem_ker.mpr a.property⟩ :=
      hL0 ⟨a.val, LinearMap.mem_ker.mpr a.property⟩
    have hb : s.L 0 b.val = ⟨b.val, LinearMap.mem_ker.mpr b.property⟩ :=
      hL0 ⟨b.val, LinearMap.mem_ker.mpr b.property⟩
    have heq : (⟨a.val, LinearMap.mem_ker.mpr a.property⟩ : s.K) =
        ⟨b.val, LinearMap.mem_ker.mpr b.property⟩ := by
      rw [← ha, ← hb]
      exact hab
    exact Subtype.ext (congrArg Subtype.val heq)
  · intro κ
    refine ⟨⟨κ.val, mem_basedKernel.mpr (LinearMap.mem_ker.mp κ.property)⟩, ?_⟩
    exact hL0 κ

private lemma approximateEstimates_of_transport
    {B : Type 1} [TopologicalSpace B]
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (s : Family B Z)
    (A : (s.f 0).H →L[ℝ] (s.f 0).X)
    (hA : normalizedInverse (s.f 0).D A (s.L 0))
    (hTrans : s.Transport) :
    ApproximateEstimates (𝓝 0) s.f s.eval (s.approx A) := by
  obtain ⟨CT, hCT_pos, hTrans_ev, hDefect⟩ := hTrans
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨CT * (‖A‖ + 1) * CT, by positivity, ?_⟩
    filter_upwards [hTrans_ev] with p ⟨hback, hfwd, _⟩
    calc ‖s.approx A p‖
        = ‖(s.forward p).comp (A.comp (s.back p))‖ := rfl
      _ ≤ ‖s.forward p‖ * ‖A.comp (s.back p)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖s.forward p‖ * (‖A‖ * ‖s.back p‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ CT * ((‖A‖ + 1) * CT) := by
          apply mul_le_mul hfwd _ (by positivity) hCT_pos.le
          exact mul_le_mul (by linarith) hback (norm_nonneg _) (by positivity)
      _ = CT * (‖A‖ + 1) * CT := by ring
  · have hdef := hDefect A hA
    refine hdef.congr fun p => ?_
    change ‖(s.f p).D.comp (s.approx A p) - 1‖ = ‖1 - (s.f p).D.comp (s.approx A p)‖
    exact norm_sub_rev _ _
  · filter_upwards [hTrans_ev] with p ⟨_, _, hL_fwd⟩ y
    change s.L p (s.forward p (A (s.back p y))) = 0
    rw [hL_fwd, hA.2]

private lemma range_eq_ker_eval
    {B : Type 1} [TopologicalSpace B]
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (s : Family B Z) (p : s.P) (Q : (s.f p).H →L[ℝ] (s.f p).X)
    [FiniteDimensional ℝ s.K]
    (hQ : normalizedInverse (s.f p).D Q (s.eval p))
    (hpre : ∀ κ : s.K, s.L p (s.pre p κ) = κ)
    (hdim : Function.Surjective (s.f p).D →
      FiniteDimensional ℝ (BasedDirections (s.f p).F) ∧
      Module.finrank ℝ (BasedDirections (s.f p).F) = Module.finrank ℝ s.K) :
    Set.range Q = {ξ | s.L p ξ = 0} := by
  have hD_surj : Function.Surjective (s.f p).D := fun y => ⟨Q y, hQ.1 y⟩
  obtain ⟨hfin_p, hrank_eq⟩ := hdim hD_surj
  letI : FiniteDimensional ℝ (BasedDirections (s.f p).F) := hfin_p
  let φ : BasedDirections (s.f p).F →ₗ[ℝ] s.K :=
    (s.L p).toLinearMap.comp (BasedDirections (s.f p).F).subtype
  have hφ_surj : Function.Surjective φ := by
    intro κ
    let v : (s.f p).X := s.pre p κ - Q ((s.f p).D (s.pre p κ))
    have hv_ker : v ∈ BasedDirections (s.f p).F := by
      change (s.f p).D v = 0
      simp only [v, map_sub, hQ.1, sub_self]
    refine ⟨⟨v, hv_ker⟩, ?_⟩
    change s.L p v = κ
    simp only [v, map_sub, hpre]
    have hLQ0 : s.L p (Q ((s.f p).D (s.pre p κ))) = 0 := hQ.2 _
    rw [hLQ0, sub_zero]
  have hφ_inj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mpr hφ_surj
  ext ξ
  constructor
  · rintro ⟨y, rfl⟩
    exact hQ.2 y
  · intro hLξ
    let w : (s.f p).X := ξ - Q ((s.f p).D ξ)
    have hw_ker : w ∈ BasedDirections (s.f p).F := by
      change (s.f p).D w = 0
      simp only [w, map_sub, hQ.1, sub_self]
    have hφw : φ ⟨w, hw_ker⟩ = φ 0 := by
      rw [map_zero]
      change s.L p w = 0
      simp only [w, map_sub]
      have hLQ0 : s.L p (Q ((s.f p).D ξ)) = 0 := hQ.2 _
      rw [hLξ, hLQ0, sub_self]
    have hw0 : (⟨w, hw_ker⟩ : BasedDirections (s.f p).F) = 0 := hφ_inj hφw
    have hw_val : w = 0 := congrArg Subtype.val hw0
    exact ⟨(s.f p).D ξ, (sub_eq_zero.mp hw_val).symm⟩

/-- Proof of `ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck.Inverse`. -/
theorem proved : Inverse := by
  intro B _ Z _ _ _ s S H π x d m hInput
  obtain ⟨hcomp, _, _, _, _, _, _, _, hIndex, _, hTrans, _, _, _⟩ := hInput
  obtain ⟨hfinK, hD0_surj, hL0_id, ⟨_, _, hLp_ev⟩, _, _, _⟩ := hIndex
  letI : CompleteSpace (s.f 0).X := hcomp 0
  letI : FiniteDimensional ℝ s.K := hfinK
  letI : CompleteSpace s.K := FiniteDimensional.complete ℝ s.K
  have hIso : KernelEvaluationIso (s.f 0).F (s.L 0) :=
    kernelEvaluationIso_of_index s hL0_id
  let A : (s.f 0).H →L[ℝ] (s.f 0).X :=
    initialInverse (s.f 0).F (s.L 0) hD0_surj hIso
  have hA : normalizedInverse (s.f 0).D A (s.L 0) :=
    (initialInverse_spec (s.f 0).F (s.L 0) hD0_surj hIso).1
  let T : s.Operators := s.approx A
  have hApprox : ApproximateEstimates (𝓝 0) s.f s.eval T :=
    approximateEstimates_of_transport s A hA hTrans
  have hCorr : CorrectedEstimates (𝓝 0) s.f s.eval T :=
    corrected_of_approximate (𝓝 0) s.f s.eval T hApprox
  refine ⟨T, ⟨A, hA, rfl⟩, hApprox, hCorr, ?_⟩
  obtain ⟨_, _, hCorr_ev⟩ := hCorr
  filter_upwards [hCorr_ev, hLp_ev] with p ⟨hconv, _, hnorm⟩ ⟨_, hpre, hdim⟩
  have hQ_eq : iterationInverse s.f T p = correctedOperator (s.f p).D (T p) hconv := by
    unfold iterationInverse
    exact dif_pos hconv
  rw [hQ_eq]
  exact range_eq_ker_eval s p (correctedOperator (s.f p).D (T p) hconv) hnorm hpre hdim

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Inverse.Basic
