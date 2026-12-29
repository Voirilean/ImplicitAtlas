import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCompat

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

/-- Local extension of a section of `Otilde` near `(x, t₀)` to a section of `Hom(o_E, o_B)` on
an open subset of `B`. -/
theorem cyl_local_ext_at_end
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (θtilde : CylFibreComparison R S Otilde)
    (hθtilde : IsCylStalkComparison R S Otilde θtilde)
    (t₀ : Set.Icc (0 : ℝ) 1) (s₀ : VFC.Sec n r E) (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (x : ↥(VFC.zeros s₀))
    (V₀ : Opens ↥(famZeros S))
    (hx : (⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩ : ↥(famZeros S)) ∈ V₀)
    (a : Otilde.openModule.obj V₀) :
    ∃ (W : Opens B) (_ : x.val ∈ W)
      (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
      ∀ (y : ↥(VFC.zeros s₀)) (hy : y.val ∈ W),
        ∃ hy' : (⟨(y.val, t₀), (hs₀ y.val).trans y.property⟩ : ↥(famZeros S)) ∈ V₀,
          θtilde ⟨(y.val, t₀), (hs₀ y.val).trans y.property⟩
            (HA.openGerm Otilde.openModule V₀ _ hy' a) = β.1 ⟨y.val, hy⟩ := by
  let xq : ↥(famZeros S) := ⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩
  obtain ⟨W₀, hx₀, β₀, hβ₀⟩ := Data.exists_homFamily (B := B) (E := E) R r n x.val
    (θtilde xq (HA.openGerm Otilde.openModule V₀ xq hx a))
  obtain ⟨W₁, hW, hx₁, a₁, ha₁⟩ := hθtilde W₀ β₀ xq hx₀
  have e : HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₁) xq hx₁ a₁ =
      HA.openGerm Otilde.openModule V₀ xq hx a :=
    (θtilde xq).injective ((ha₁ xq hx₁).trans hβ₀)
  let P := preOpen (cylZeroBase S) W₁ ⊓ V₀
  have hP1 : P ≤ preOpen (cylZeroBase S) W₁ := inf_le_left
  have hP2 : P ≤ V₀ := inf_le_right
  have hdiff : HA.openGerm Otilde.openModule P xq ⟨hx₁, hx⟩
      ((Otilde.openModule.res _ P hP1).hom a₁ - (Otilde.openModule.res _ P hP2).hom a) = 0 := by
    rw [map_sub, HA.openGerm_res, HA.openGerm_res, e, sub_self]
  obtain ⟨N, hxN, hNP, h0⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff Otilde.openModule P xq ⟨hx₁, hx⟩ _).mp hdiff
  obtain ⟨M, hM, hMN⟩ := isOpen_induced_iff.mp N.2
  have hxM : (x.val, t₀) ∈ M := (Set.ext_iff.mp hMN xq).mpr hxN
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, htU₂, hU12⟩ := isOpen_prod_iff.mp hM x.val t₀ hxM
  have hres : (Otilde.openModule.res _ N (hNP.trans hP1)).hom a₁ =
      (Otilde.openModule.res _ N (hNP.trans hP2)).hom a := by
    rw [map_sub, sub_eq_zero] at h0
    have e1 := ConcreteCategory.congr_hom (Otilde.openModule.res_comp _ P N hP1 hNP) a₁
    have e2 := ConcreteCategory.congr_hom (Otilde.openModule.res_comp _ P N hP2 hNP) a
    exact e1.symm.trans (h0.trans e2)
  have hle : W₁ ⊓ ⟨U₁, hU₁⟩ ≤ W₀ := inf_le_left.trans hW
  refine ⟨W₁ ⊓ ⟨U₁, hU₁⟩, ⟨hx₁, hxU₁⟩,
    ((homOrientation R n r (E := E) (ContinuousMap.id B)).res W₀ _ hle).hom β₀, fun y hy => ?_⟩
  let yq : ↥(famZeros S) := ⟨(y.val, t₀), (hs₀ y.val).trans y.property⟩
  have hyN : yq ∈ N := (Set.ext_iff.mp hMN yq).mp (hU12 ⟨hy.2, htU₂⟩)
  have hy' : yq ∈ V₀ := (hNP.trans hP2) hyN
  refine ⟨hy', ?_⟩
  have g1 : HA.openGerm Otilde.openModule V₀ yq hy' a =
      HA.openGerm Otilde.openModule (preOpen (cylZeroBase S) W₁) yq hy.1 a₁ := by
    rw [← HA.openGerm_res Otilde.openModule (hNP.trans hP2) yq hyN a, ← hres,
      HA.openGerm_res Otilde.openModule (hNP.trans hP1) yq hyN a₁]
  rw [g1]
  exact ha₁ yq hy.1

/-- Forward section-preservation helper for gluing `φ_end`. -/
theorem endSheaf_isSection_fwd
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
    (U : Opens ↥(VFC.zeros s₀)) (a : (pullbackOrientationSystem j hj Obd).openModule.obj U) :
    GA.IsSection O (ContinuousMap.id _ ⁻¹' U.1)
      (fun y => τ y.val (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule U y.val y.property a)) := by
  let O_end := pullbackOrientationSystem j hj Obd
  have hfib_eq : ∀ (x : ↥(VFC.zeros s₀)), (ι_bd (j x)).val.1 = x.val :=
    fun x => congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x)
  intro x₀
  let W_bd := imgOpen j hj U
  have hz₀ : j x₀.val ∈ W_bd := ⟨x₀.val, x₀.property, rfl⟩
  let t₀_fib : Otilde.fiber (ι_bd (j x₀.val)) :=
    (fb (j x₀.val)).symm (HA.openGerm Obd.openModule W_bd (j x₀.val) hz₀ a)
  obtain ⟨U_tilde, hx_tilde, b_tilde, hb_tilde⟩ :=
    HA.Impl.AroundKernel.exists_rep (F := Otilde.openModule) (S := {ι_bd (j x₀.val)}) t₀_fib
  have hxU_tilde : ι_bd (j x₀.val) ∈ U_tilde := Set.singleton_subset_iff.mp hx_tilde
  have hb_tilde' : HA.openGerm Otilde.openModule U_tilde (ι_bd (j x₀.val)) hxU_tilde b_tilde =
      t₀_fib := hb_tilde
  have hbd_germ : HA.openGerm Obd.openModule (Opens.comap ι_bd U_tilde)
      (j x₀.val) hxU_tilde ((ψbd.app (op U_tilde)).hom b_tilde) =
      HA.openGerm Obd.openModule W_bd (j x₀.val) hz₀ a := by
    rw [hψbd U_tilde b_tilde (j x₀.val) hxU_tilde, hb_tilde']
    exact (fb (j x₀.val)).apply_symm_apply _
  let P_bd := W_bd ⊓ Opens.comap ι_bd U_tilde
  have hdiff : HA.openGerm Obd.openModule P_bd (j x₀.val) ⟨hz₀, hxU_tilde⟩
      ((Obd.openModule.res W_bd P_bd inf_le_left).hom a -
        (Obd.openModule.res _ P_bd inf_le_right).hom ((ψbd.app (op U_tilde)).hom b_tilde)) = 0 := by
    rw [map_sub, HA.openGerm_res, HA.openGerm_res, hbd_germ, sub_self]
  obtain ⟨W₁, hz₀W₁, hW₁P, hW₁_eq⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff Obd.openModule P_bd (j x₀.val)
      ⟨hz₀, hxU_tilde⟩ _).mp hdiff
  have hW₁_res : (Obd.openModule.res W_bd W₁ (hW₁P.trans inf_le_left)).hom a =
      (Obd.openModule.res _ W₁ (hW₁P.trans inf_le_right)).hom ((ψbd.app (op U_tilde)).hom b_tilde) := by
    rw [map_sub, sub_eq_zero] at hW₁_eq
    have e1 := ConcreteCategory.congr_hom (Obd.openModule.res_comp _ P_bd W₁ inf_le_left hW₁P) a
    have e2 := ConcreteCategory.congr_hom (Obd.openModule.res_comp _ P_bd W₁ inf_le_right hW₁P)
      ((ψbd.app (op U_tilde)).hom b_tilde)
    exact e1.symm.trans (hW₁_eq.trans e2)
  have hxU_tilde' : (⟨(x₀.val.val, t₀), (hs₀ x₀.val.val).trans x₀.val.property⟩ : ↥(famZeros S)) ∈ U_tilde :=
    hj_val x₀.val ▸ hxU_tilde
  obtain ⟨W₂, hxW₂, β, hβ⟩ := cyl_local_ext_at_end S Otilde θtilde hθtilde t₀ s₀ hs₀ x₀.val
    U_tilde hxU_tilde' b_tilde
  let βσ : homFamilies R n r (E := E) (ContinuousMap.id B) W₂ := ((σ : ℤ) : R) • β
  obtain ⟨W₃, hW₃₂, hxW₃, c, hc⟩ := hθ W₂ βσ x₀.val hxW₂
  let N : Opens ↥(VFC.zeros s₀) := U ⊓ Opens.comap j W₁ ⊓ preOpen (zerosIncl s₀) W₃
  have hxN : x₀.val ∈ N := ⟨⟨x₀.property, hz₀W₁⟩, hxW₃⟩
  refine ⟨N, hxN, (O.openModule.res (preOpen (zerosIncl s₀) W₃) N inf_le_right).hom c, fun y hy => ?_⟩
  have hyW₁ : j y.val ∈ W₁ := hy.1.2
  have hyW₃ : y.val.val ∈ W₃ := hy.2
  obtain ⟨hyU_tilde', hβy⟩ := hβ y.val (hW₃₂ hyW₃)
  have hyU_tilde : ι_bd (j y.val) ∈ U_tilde := (hj_val y.val).symm ▸ hyU_tilde'
  have hgerm_a : HA.openGerm Obd.openModule W_bd (j y.val) ⟨y.val, y.property, rfl⟩ a =
      fb (j y.val) (HA.openGerm Otilde.openModule U_tilde (ι_bd (j y.val)) hyU_tilde b_tilde) := by
    rw [← HA.openGerm_res Obd.openModule (hW₁P.trans inf_le_left) (j y.val) hyW₁ a, hW₁_res,
      HA.openGerm_res Obd.openModule (hW₁P.trans inf_le_right) (j y.val) hyW₁ _]
    exact hψbd U_tilde b_tilde (j y.val) hyU_tilde
  have hgerm_pb : (pullbackStalkEquiv j hj Obd.openModule y.val).symm
      (HA.openGerm O_end.openModule U y.val y.property a) =
      HA.openGerm Obd.openModule W_bd (j y.val) ⟨y.val, y.property, rfl⟩ a :=
    pullbackStalkInv_openGerm j hj Obd.openModule y.val U y.property a
  have hθ_tr : castHomFiber R (n := n) (r := r) (E := E) (hfib_eq y.val)
      (θtilde (ι_bd (j y.val))
        (HA.openGerm Otilde.openModule U_tilde (ι_bd (j y.val)) hyU_tilde b_tilde)) =
      β.1 ⟨y.val.val, hW₃₂ hyW₃⟩ := by
    have aux : ∀ (p₁ p₂ : ↥(famZeros S)) (hp : p₁ = p₂) (h1 : p₁ ∈ U_tilde) (h2 : p₂ ∈ U_tilde),
        castHomFiber R (n := n) (r := r) (E := E) (congrArg (fun p : ↥(famZeros S) => p.val.1) hp)
          (θtilde p₁ (HA.openGerm Otilde.openModule U_tilde p₁ h1 b_tilde)) =
        θtilde p₂ (HA.openGerm Otilde.openModule U_tilde p₂ h2 b_tilde) := by
      rintro p₁ _ rfl _ _; rfl
    exact (aux _ _ (hj_val y.val) hyU_tilde hyU_tilde').trans hβy
  have hstep1 : (fb (j y.val)).symm ((pullbackStalkEquiv j hj Obd.openModule y.val).symm
      (HA.openGerm O_end.openModule U y.val y.property a)) =
      HA.openGerm Otilde.openModule U_tilde (ι_bd (j y.val)) hyU_tilde b_tilde := by
    rw [hgerm_pb, hgerm_a, (fb (j y.val)).symm_apply_apply]
  have hstep2 : θ y.val (τ y.val (HA.openGerm O_end.openModule U y.val y.property a)) =
      (σ : ℤ) • β.1 ⟨y.val.val, hW₃₂ hyW₃⟩ := by
    rw [hτ y.val, hstep1, hθ_tr]
  have hstep3 : θ y.val (HA.openGerm O.openModule N y.val hy
      ((O.openModule.res (preOpen (zerosIncl s₀) W₃) N inf_le_right).hom c)) =
      βσ.1 ⟨y.val.val, hW₃₂ hyW₃⟩ := by
    rw [HA.openGerm_res, hc y.val hyW₃]
  show τ y.val (HA.openGerm O_end.openModule U y.val y.property a) = _
  apply (θ y.val).injective
  rw [hstep2, hstep3]
  exact (Int.cast_smul_eq_zsmul R (σ : ℤ) (β.1 ⟨y.val.val, hW₃₂ hyW₃⟩)).symm


end EndSheafIso

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
