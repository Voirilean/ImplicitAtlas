import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechHom

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section EndSheafIso

variable {R : Type} [CommRing R]
  {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    have hne : (x.val : ℝ) ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        isOpen_Iio.preimage continuous_subtype_val,
        isOpen_Ioi.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show x.val < (x.val + y.val) / 2; linarith
      · show (x.val + y.val) / 2 < y.val; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : z.val < _) (hz2 : _ < z.val) => by linarith
    · refine ⟨Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        isOpen_Ioi.preimage continuous_subtype_val,
        isOpen_Iio.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show (x.val + y.val) / 2 < x.val; linarith
      · show y.val < (x.val + y.val) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : _ < z.val) (hz2 : z.val < _) => by linarith⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

/-- Backward section-preservation helper for gluing `φ_inv`. -/
theorem endSheaf_isSection_bwd
    {Z_bd : Type} [TopologicalSpace Z_bd]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (t₀ : Set.Icc (0 : ℝ) 1) (s₀ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₀)]
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (ι_bd : C(Z_bd, ↥(famZeros S)))
    (j : C(↥(VFC.zeros s₀), Z_bd)) (hj : IsOpenEmbedding j)
    (hj_val : ∀ x : ↥(VFC.zeros s₀), ι_bd (j x) = ⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩)
    (σ : ℤˣ)
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (θtilde : CylFibreComparison R S Otilde)
    (hθtilde : IsCylStalkComparison R S Otilde θtilde)
    (Obd : GA.OrientationSystem Z_bd R)
    (fb : ∀ z : Z_bd, Otilde.fiber (ι_bd z) ≃ₗ[R] Obd.fiber z)
    (ψbd : Otilde.openModule.Hom (HA.directOpen ι_bd Obd.openModule))
    (hψbd : ∀ (U : Opens ↥(famZeros S)) (b : Otilde.openModule.obj U) (z : Z_bd) (hz : ι_bd z ∈ U),
      HA.openGerm Obd.openModule (Opens.comap ι_bd U) z hz ((ψbd.app (op U)).hom b) =
        fb z (HA.openGerm Otilde.openModule U (ι_bd z) hz b))
    (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
    (θ : FibreComparison R s₀ O)
    (hθ : IsStalkComparison R s₀ O θ)
    (τ : ∀ x : ↥(VFC.zeros s₀), (pullbackOrientationSystem j hj Obd).fiber x ≃ₗ[R] O.fiber x)
    (hτ : ∀ x v, θ x (τ x v) = (σ : ℤ) •
      castHomFiber R (n := n) (r := r) (E := E) (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x))
        (θtilde (ι_bd (j x)) ((fb (j x)).symm
          ((pullbackStalkEquiv j hj Obd.openModule x).symm v))))
    (U : Opens ↥(VFC.zeros s₀)) (c : O.openModule.obj U) :
    GA.IsSection (pullbackOrientationSystem j hj Obd) (ContinuousMap.id _ ⁻¹' U.1)
      (fun y => (τ y.val).symm (HA.openGerm O.openModule U y.val y.property c)) := by
  let O_end := pullbackOrientationSystem j hj Obd
  have hfib_eq : ∀ (x : ↥(VFC.zeros s₀)), (ι_bd (j x)).val.1 = x.val :=
    fun x => congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x)
  intro x₀
  obtain ⟨W₁, hxW₁, β, hβ⟩ := Data.local_ext (R := R) (s := s₀) (O := O) (θ := θ) hθ x₀.val U
    x₀.property c
  let βinv : homFamilies R n r (E := E) (ContinuousMap.id B) W₁ := (((σ⁻¹ : ℤˣ) : ℤ) : R) • β
  have hxW₁' : (ι_bd (j x₀.val)).val.1 ∈ W₁ := (hfib_eq x₀.val).symm ▸ hxW₁
  obtain ⟨W₂, hW₂₁, hxW₂', b_tilde, hb_tilde⟩ := hθtilde W₁ βinv (ι_bd (j x₀.val)) hxW₁'
  have hxW₂ : x₀.val.val ∈ W₂ := (hfib_eq x₀.val) ▸ hxW₂'
  let sec_bd : Obd.openModule.obj (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂)) :=
    (ψbd.app (op (preOpen (cylZeroBase S) W₂))).hom b_tilde
  let sec_end : O_end.openModule.obj
      (Opens.comap j (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂))) :=
    ((pullbackOpenHom j hj Obd.openModule).app
      (op (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂)))).hom sec_bd
  let N : Opens ↥(VFC.zeros s₀) :=
    U ⊓ Opens.comap j (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂))
  have hxN : x₀.val ∈ N := ⟨x₀.property, hxW₂'⟩
  refine ⟨N, hxN, (O_end.openModule.res _ N inf_le_right).hom sec_end, fun y hy => ?_⟩
  have hyW₂' : (ι_bd (j y.val)).val.1 ∈ W₂ := hy.2
  have hyW₂ : y.val.val ∈ W₂ := (hfib_eq y.val) ▸ hyW₂'
  obtain ⟨hyU, hβy⟩ := hβ y.val (hW₂₁ hyW₂)
  rw [HA.openGerm_res]
  have hpb : HA.openGerm O_end.openModule
      (Opens.comap j (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂)))
      y.val hyW₂' sec_end =
      pullbackStalkEquiv j hj Obd.openModule y.val
        (HA.openGerm Obd.openModule (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂))
          (j y.val) hyW₂' sec_bd) :=
    (pullbackStalkEquiv_openGerm j hj Obd y.val _ hyW₂' sec_bd).symm
  have hbd : HA.openGerm Obd.openModule (Opens.comap ι_bd (preOpen (cylZeroBase S) W₂))
      (j y.val) hyW₂' sec_bd =
      fb (j y.val) (HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₂)
        (ι_bd (j y.val)) hyW₂' b_tilde) :=
    hψbd (preOpen (cylZeroBase S) W₂) b_tilde (j y.val) hyW₂'
  have hβ_tr : castHomFiber R (n := n) (r := r) (E := E) (hfib_eq y.val)
      (βinv.1 ⟨(ι_bd (j y.val)).val.1, hW₂₁ hyW₂'⟩) =
      βinv.1 ⟨y.val.val, hW₂₁ hyW₂⟩ := by
    have aux : ∀ (p₁ p₂ : ↥(famZeros S)) (hp : p₁ = p₂) (h1 : p₁.val.1 ∈ W₁) (h2 : p₂.val.1 ∈ W₁),
        castHomFiber R (n := n) (r := r) (E := E) (congrArg (fun p : ↥(famZeros S) => p.val.1) hp)
          (βinv.1 ⟨p₁.val.1, h1⟩) = βinv.1 ⟨p₂.val.1, h2⟩ := by
      rintro p₁ _ rfl _ _; rfl
    exact aux _ _ (hj_val y.val) _ _
  have hb1 : (fb (j y.val)).symm ((pullbackStalkEquiv j hj Obd.openModule y.val).symm
      (pullbackStalkEquiv j hj Obd.openModule y.val
        (fb (j y.val) (HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₂)
          (ι_bd (j y.val)) hyW₂' b_tilde)))) =
      HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₂)
        (ι_bd (j y.val)) hyW₂' b_tilde := by
    rw [(pullbackStalkEquiv j hj Obd.openModule y.val).symm_apply_apply,
      (fb (j y.val)).symm_apply_apply]
  have hb2 : θ y.val (τ y.val (pullbackStalkEquiv j hj Obd.openModule y.val
      (fb (j y.val) (HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₂)
        (ι_bd (j y.val)) hyW₂' b_tilde)))) =
      (σ : ℤ) • βinv.1 ⟨y.val.val, hW₂₁ hyW₂⟩ := by
    rw [hτ y.val, hb1, hb_tilde (ι_bd (j y.val)) hyW₂', hβ_tr]
  rw [hpb, hbd]
  apply (τ y.val).injective
  rw [(τ y.val).apply_symm_apply]
  apply (θ y.val).injective
  rw [hb2, hβy, ← Int.cast_smul_eq_zsmul R (σ : ℤ)]
  symm
  show ((σ : ℤ) : R) • (((σ⁻¹ : ℤˣ) : ℤ) : R) • β.1 ⟨y.val.val, hW₂₁ hyW₂⟩ =
    β.1 ⟨y.val.val, hW₂₁ hyW₂⟩
  rw [smul_smul]
  have h1Z : (σ : ℤ) * ((σ⁻¹ : ℤˣ) : ℤ) = 1 := by exact_mod_cast Units.mul_inv σ
  have h1 : ((σ : ℤ) : R) * (((σ⁻¹ : ℤˣ) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, h1Z, Int.cast_one]
  rw [h1, one_smul]


end EndSheafIso

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
