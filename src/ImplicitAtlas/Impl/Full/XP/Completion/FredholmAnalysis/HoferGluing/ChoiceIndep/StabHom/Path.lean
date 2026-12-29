import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

/-!
# Fixed-diagram homotopy orientation comparison for affine stabilization homotopy

Proves the fixed-diagram homotopy orientation comparison step for `XT3_FA2_HOFER_GLUE_INDEP_STAB_HOM`:
given a gluing diagram `d` (`d.L2Sub = ⊤`), endpoint stabilizations `(S₀, κ₀, Φ₀)` matching
`(C₁.addZero C₁'.n, C₂.addZero C₂'.n)` and `(S₁, κ₁, Φ₁)` matching `(C₁.append C₁', C₂.append C₂')`
with the standard Euclidean auxiliary inner product, if the `L²` pairing between the preglued kernel
elements and `stabilizedKernel d.glued.op ((1 - τ) • L₃₀ + τ • L₃₁)` is non-degenerate for every
`τ ∈ [0, 1]`, then `Φ₀ = Φ₁`.
-/

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

set_option maxHeartbeats 4000000

/-! ## 1. Affine kernel trivialization and constancy of `stabilizationScalar` -/

section AffineTriv

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Given a Fredholm operator `D`, a decomposition `Aux n ≃ₗ[ℝ] Aux n₀ × Aux n₁`, and two
stabilization maps `L₀, L₁ : Aux n →ₗ[ℝ] Y` such that `L₀` is surjective with `D`, vanishes on
the `Aux n₁` summand, and agrees with `L₁` on the `Aux n₀` summand, there exists an affine family
of kernel isomorphisms `ψ(τ) : stabilizedKernel D L₀ ≃ₗ[ℝ] stabilizedKernel D ((1 - τ) • L₀ + τ • L₁)`
and unipotent auxiliary shears `T(τ) : Aux n ≃ₗ[ℝ] Aux n` (with `ψ 0 = refl`, `T 0 = refl`,
`det (T τ) > 0`, and `stabilizationScalar` invariant up to a positive factor). -/
structure AffineStabData (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (L₀ L₁ : Aux n →ₗ[ℝ] Y) (hs₀ : Function.Surjective (stabilizedValue D L₀)) where
  B : Aux n →ₗ[ℝ] Aux n
  Wlift : Aux n →ₗ[ℝ] W
  B_sq : ∀ a, B (B a) = 0
  Wlift_B : ∀ a, Wlift (B a) = 0
  lift_eq : ∀ a, L₀ (B a) + D (Wlift a) = -(L₁ a - L₀ a)
  L₁_B : ∀ a, L₁ (B a) = L₀ (B a)

namespace AffineStabData

variable {D : W →L[ℝ] Y} {hD : fredholmCondition D} {n : ℕ}
    {L₀ L₁ : Aux n →ₗ[ℝ] Y} {hs₀ : Function.Surjective (stabilizedValue D L₀)}
    (dat : AffineStabData D hD L₀ L₁ hs₀)

/-- Affine interpolation `(1 - τ) • L₀ + τ • L₁` between two stabilization maps on `Aux n`. -/
def affineMap {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}
    (L₀ L₁ : Aux n →ₗ[ℝ] Y) (τ : ℝ) : Aux n →ₗ[ℝ] Y :=
  (1 - τ) • L₀ + τ • L₁

/-- The affine stabilization map `L(τ) = (1 - τ) • L₀ + τ • L₁`. -/
def L (_ : AffineStabData D hD L₀ L₁ hs₀) (τ : ℝ) : Aux n →ₗ[ℝ] Y :=
  affineMap L₀ L₁ τ

lemma L_apply (dat : AffineStabData D hD L₀ L₁ hs₀) (τ : ℝ) (a : Aux n) :
    dat.L τ a = L₀ a + τ • (L₁ a - L₀ a) := by
  change (1 - τ) • L₀ a + τ • L₁ a = L₀ a + τ • (L₁ a - L₀ a)
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- The unipotent shear `T(τ) = id + τ • B` on `Aux n`. -/
def T (τ : ℝ) : Aux n ≃ₗ[ℝ] Aux n where
  toFun a := a + τ • dat.B a
  invFun a := a - τ • dat.B a
  left_inv a := by
    simp only [map_add, map_smul, dat.B_sq, smul_zero, add_zero, add_sub_cancel_right]
  right_inv a := by
    simp only [map_sub, map_smul, dat.B_sq, smul_zero, sub_zero, sub_add_cancel]
  map_add' a b := by
    simp only [map_add, smul_add]
    abel
  map_smul' c a := by
    simp only [map_smul, smul_add, RingHom.id_apply, smul_comm c τ]

lemma L_T (τ : ℝ) (a : Aux n) :
    dat.L τ (dat.T τ a) = L₀ a - τ • D (dat.Wlift a) := by
  rw [dat.L_apply]
  change L₀ (a + τ • dat.B a) + τ • (L₁ (a + τ • dat.B a) - L₀ (a + τ • dat.B a)) = _
  rw [map_add, map_smul, map_add, map_smul, dat.L₁_B]
  have hcancel : L₁ a + τ • L₀ (dat.B a) - (L₀ a + τ • L₀ (dat.B a)) = L₁ a - L₀ a := by abel
  rw [hcancel]
  have hlift := dat.lift_eq a
  have h1 : L₀ (dat.B a) + (L₁ a - L₀ a) = -D (dat.Wlift a) := by
    have := eq_neg_of_add_eq_zero_left (show (L₀ (dat.B a) + (L₁ a - L₀ a)) + D (dat.Wlift a) = 0 by
      calc (L₀ (dat.B a) + (L₁ a - L₀ a)) + D (dat.Wlift a)
          = (L₀ (dat.B a) + D (dat.Wlift a)) + (L₁ a - L₀ a) := by abel
        _ = -(L₁ a - L₀ a) + (L₁ a - L₀ a) := by rw [hlift]
        _ = 0 := neg_add_cancel _)
    exact this
  calc L₀ a + τ • L₀ (dat.B a) + τ • (L₁ a - L₀ a)
      = L₀ a + τ • (L₀ (dat.B a) + (L₁ a - L₀ a)) := by rw [smul_add, add_assoc]
    _ = L₀ a + τ • (-D (dat.Wlift a)) := by rw [h1]
    _ = L₀ a - τ • D (dat.Wlift a) := by rw [smul_neg, sub_eq_add_neg]

lemma surj (τ : ℝ) : Function.Surjective (stabilizedValue D (dat.L τ)) := by
  intro y
  obtain ⟨⟨a, w⟩, h⟩ := hs₀ y
  refine ⟨⟨dat.T τ a, w + τ • dat.Wlift a⟩, ?_⟩
  change dat.L τ (dat.T τ a) + D (w + τ • dat.Wlift a) = y
  rw [dat.L_T, map_add, map_smul]
  calc L₀ a - τ • D (dat.Wlift a) + (D w + τ • D (dat.Wlift a))
      = L₀ a + D w := by abel
    _ = y := h

/-- The affine kernel trivialization `ψ(τ) : stabilizedKernel D L₀ ≃ₗ[ℝ] stabilizedKernel D (L τ)`. -/
def ψ (τ : ℝ) : stabilizedKernel D L₀ ≃ₗ[ℝ] stabilizedKernel D (dat.L τ) where
  toFun x := ⟨(dat.T τ x.1.1, x.1.2 + τ • dat.Wlift x.1.1), by
    change dat.L τ (dat.T τ x.1.1) + D (x.1.2 + τ • dat.Wlift x.1.1) = 0
    rw [dat.L_T, map_add, map_smul]
    have hx : L₀ x.1.1 + D x.1.2 = 0 := x.2
    calc L₀ x.1.1 - τ • D (dat.Wlift x.1.1) + (D x.1.2 + τ • D (dat.Wlift x.1.1))
        = L₀ x.1.1 + D x.1.2 := by abel
      _ = 0 := hx⟩
  invFun z := ⟨((dat.T τ).symm z.1.1, z.1.2 - τ • dat.Wlift z.1.1), by
    change L₀ ((dat.T τ).symm z.1.1) + D (z.1.2 - τ • dat.Wlift z.1.1) = 0
    have hT := dat.L_T τ ((dat.T τ).symm z.1.1)
    rw [(dat.T τ).apply_symm_apply] at hT
    have hW : dat.Wlift ((dat.T τ).symm z.1.1) = dat.Wlift z.1.1 := by
      change dat.Wlift (z.1.1 - τ • dat.B z.1.1) = dat.Wlift z.1.1
      rw [map_sub, map_smul, dat.Wlift_B, smul_zero, sub_zero]
    rw [hW] at hT
    have hz : dat.L τ z.1.1 + D z.1.2 = 0 := z.2
    rw [hT] at hz
    rw [map_sub, map_smul]
    calc L₀ ((dat.T τ).symm z.1.1) + (D z.1.2 - τ • D (dat.Wlift z.1.1))
        = L₀ ((dat.T τ).symm z.1.1) - τ • D (dat.Wlift z.1.1) + D z.1.2 := by abel
      _ = 0 := hz⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (dat.T τ).symm_apply_apply x.1.1
    · change x.1.2 + τ • dat.Wlift x.1.1 - τ • dat.Wlift (x.1.1 + τ • dat.B x.1.1) = x.1.2
      rw [map_add, map_smul, dat.Wlift_B, smul_zero, add_zero, add_sub_cancel_right]
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (dat.T τ).apply_symm_apply z.1.1
    · change z.1.2 - τ • dat.Wlift z.1.1 + τ • dat.Wlift (z.1.1 - τ • dat.B z.1.1) = z.1.2
      rw [map_sub, map_smul, dat.Wlift_B, smul_zero, sub_zero, sub_add_cancel]
  map_add' x y := Subtype.ext (Prod.ext (map_add (dat.T τ) x.1.1 y.1.1) (by
    change x.1.2 + y.1.2 + τ • dat.Wlift (x.1.1 + y.1.1) =
      (x.1.2 + τ • dat.Wlift x.1.1) + (y.1.2 + τ • dat.Wlift y.1.1)
    rw [map_add, smul_add]; abel))
  map_smul' c x := Subtype.ext (Prod.ext (map_smul (dat.T τ) c x.1.1) (by
    change c • x.1.2 + τ • dat.Wlift (c • x.1.1) = c • (x.1.2 + τ • dat.Wlift x.1.1)
    rw [map_smul, smul_add, smul_comm τ c]))

lemma T_det_pos (τ : ℝ) : 0 < LinearMap.det (dat.T τ).toLinearMap := by
  let γ : Interval → (Aux n →L[ℝ] Aux n) := fun t =>
    ContinuousLinearMap.id ℝ (Aux n) + (t.val * τ) • dat.B.toContinuousLinearMap
  have hγ : Continuous γ :=
    continuous_const.add
      ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  have hγ_eq : ∀ t : Interval, (γ t : Aux n →ₗ[ℝ] Aux n) = (dat.T (t.val * τ)).toLinearMap := by
    intro t
    ext a
    rfl
  have hb : ∀ t : Interval, Function.Bijective (γ t) := by
    intro t
    have : (γ t : Aux n → Aux n) = (dat.T (t.val * τ) : Aux n → Aux n) := by
      funext a; rfl
    rw [this]
    exact (dat.T (t.val * τ)).bijective
  have h0 : γ ⟨0, by norm_num⟩ = (ContinuousLinearEquiv.refl ℝ (Aux n)).toContinuousLinearMap := by
    ext a
    simp [γ]
  have h1 : γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ =
      (dat.T τ).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext a
    simp [γ, T]
  have hpos := det_pos_of_path (ContinuousLinearEquiv.refl ℝ (Aux n))
    (dat.T τ).toContinuousLinearEquiv γ hγ hb h0 h1
  simpa using hpos

lemma stabilizationBoundary_T (τ : ℝ) (a : Aux n) :
    stabilizationBoundary D (dat.L τ) (dat.T τ a) = stabilizationBoundary D L₀ a := by
  change Submodule.Quotient.mk (dat.L τ (dat.T τ a)) = Submodule.Quotient.mk (L₀ a)
  rw [dat.L_T, Submodule.Quotient.eq]
  change (L₀ a - τ • D (dat.Wlift a)) - L₀ a ∈ LinearMap.range D.toLinearMap
  refine ⟨-(τ • dat.Wlift a), ?_⟩
  change D (-(τ • dat.Wlift a)) = L₀ a - τ • D (dat.Wlift a) - L₀ a
  rw [map_neg, map_smul]
  abel

/-- `T(τ)` restricts to an isomorphism `stabilizationImage D L₀ ≃ₗ[ℝ] stabilizationImage D (L τ)`. -/
def Timg (τ : ℝ) : stabilizationImage D L₀ ≃ₗ[ℝ] stabilizationImage D (dat.L τ) where
  toFun β := ⟨dat.T τ β.1, by
    rw [stabilization_exact_aux, LinearMap.mem_ker, dat.stabilizationBoundary_T]
    let v : Aux n := β.1
    have hmem : v ∈ LinearMap.range (stabilizationProjection D L₀) := β.2
    rw [stabilization_exact_aux, LinearMap.mem_ker] at hmem
    exact hmem⟩
  invFun β := ⟨(dat.T τ).symm β.1, by
    rw [stabilization_exact_aux, LinearMap.mem_ker, ← dat.stabilizationBoundary_T τ,
      (dat.T τ).apply_symm_apply]
    let v : Aux n := β.1
    have hmem : v ∈ LinearMap.range (stabilizationProjection D (dat.L τ)) := β.2
    rw [stabilization_exact_aux, LinearMap.mem_ker] at hmem
    exact hmem⟩
  left_inv β := Subtype.ext ((dat.T τ).symm_apply_apply β.1)
  right_inv β := Subtype.ext ((dat.T τ).apply_symm_apply β.1)
  map_add' _ _ := Subtype.ext (map_add (dat.T τ) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (dat.T τ) _ _)

/-- `stabilizationScalar` on `(push k₀ (ψ τ), f₀)` equals `det (T τ)⁻¹ • stabilizationScalar` on
`(k₀, f₀)`. -/
theorem stabilizationScalar_push (τ : ℝ)
    (k₀ : Frame (stabilizedKernel D L₀)) (f₀ : Frame (Aux n)) (y : determinantModel D) :
    stabilizationScalar D hD (dat.L τ) (dat.surj τ) (push k₀ (dat.ψ τ)) f₀ y =
      (LinearMap.det (dat.T τ).toLinearMap)⁻¹ *
        stabilizationScalar D hD L₀ hs₀ k₀ f₀ y := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  letI : FiniteDimensional ℝ (stabilizedKernel D L₀) := stabilized_finite D L₀ hD
  letI : FiniteDimensional ℝ (stabilizedKernel D (dat.L τ)) := stabilized_finite D (dat.L τ) hD
  let a : Frame (operatorKernel D) := Module.finBasis ℝ _
  let b₀ : Frame (stabilizationImage D L₀) := Module.finBasis ℝ _
  let c : Frame (operatorCokernel D) := Module.finBasis ℝ _
  let s₀ : Lift (projectImage D L₀) := projectionLift D L₀
  let t₀ : Lift (stabilizationBoundary D L₀) := boundaryLift D L₀ hs₀
  let bτ : Frame (stabilizationImage D (dat.L τ)) := push b₀ (dat.Timg τ)
  let sτ : Lift (projectImage D (dat.L τ)) :=
    ⟨(dat.ψ τ).toLinearMap ∘ₗ s₀.val ∘ₗ (dat.Timg τ).symm.toLinearMap, by
      apply LinearMap.ext; intro β
      have h0 : projectImage D L₀ (s₀.val ((dat.Timg τ).symm β)) = (dat.Timg τ).symm β :=
        LinearMap.congr_fun s₀.property _
      apply Subtype.ext
      change dat.T τ ((s₀.val ((dat.Timg τ).symm β)).1.1) = β.1
      have h0' : (s₀.val ((dat.Timg τ).symm β)).1.1 = ((dat.Timg τ).symm β).1 :=
        congrArg Subtype.val h0
      rw [h0']
      exact (dat.T τ).apply_symm_apply β.1⟩
  let tτ : Lift (stabilizationBoundary D (dat.L τ)) :=
    ⟨(dat.T τ).toLinearMap ∘ₗ t₀.val, by
      apply LinearMap.ext; intro γ
      change stabilizationBoundary D (dat.L τ) (dat.T τ (t₀.val γ)) = γ
      rw [dat.stabilizationBoundary_T]
      exact LinearMap.congr_fun t₀.property γ⟩
  let k_ad0 := append b₀ a (kernelSplit D L₀ s₀)
  let f_ad0 := append b₀ c (auxiliarySplit D L₀ t₀)
  let k_adτ := append bτ a (kernelSplit D (dat.L τ) sτ)
  let f_adτ := append bτ c (auxiliarySplit D (dat.L τ) tτ)
  have hk_push : k_adτ = push k_ad0 (dat.ψ τ) := by
    have hcompat : ∀ p : stabilizationImage D L₀ × operatorKernel D,
        kernelSplit D (dat.L τ) sτ (dat.Timg τ p.1, p.2) = dat.ψ τ (kernelSplit D L₀ s₀ p) := by
      rintro ⟨β, α⟩
      apply Subtype.ext
      apply Prod.ext
      · change dat.T τ ((s₀.val ((dat.Timg τ).symm (dat.Timg τ β))).1.1) + 0 =
          dat.T τ ((s₀.val β).1.1 + 0)
        rw [(dat.Timg τ).symm_apply_apply, add_zero, add_zero]
      · change ((s₀.val ((dat.Timg τ).symm (dat.Timg τ β))).1.2 +
            τ • dat.Wlift (s₀.val ((dat.Timg τ).symm (dat.Timg τ β))).1.1) + α.1 =
          ((s₀.val β).1.2 + α.1) + τ • dat.Wlift ((s₀.val β).1.1 + 0)
        rw [(dat.Timg τ).symm_apply_apply, add_zero]
        abel
    have h1 := push_append_compat (kernelSplit D L₀ s₀) (kernelSplit D (dat.L τ) sτ)
      (dat.Timg τ) (LinearEquiv.refl ℝ _) (dat.ψ τ) b₀ a (fun p => (hcompat p).symm)
    rw [push_refl_frame] at h1
    exact h1.symm
  have hf_push : f_adτ = push f_ad0 (dat.T τ) := by
    have hcompat : ∀ p : stabilizationImage D L₀ × operatorCokernel D,
        auxiliarySplit D (dat.L τ) tτ (dat.Timg τ p.1, p.2) = dat.T τ (auxiliarySplit D L₀ t₀ p) := by
      rintro ⟨β, γ⟩
      change dat.T τ (t₀.val γ) + dat.T τ β.1 = dat.T τ (t₀.val γ + β.1)
      rw [map_add]
    have h1 := push_append_compat (auxiliarySplit D L₀ t₀) (auxiliarySplit D (dat.L τ) tτ)
      (dat.Timg τ) (LinearEquiv.refl ℝ _) (dat.T τ) b₀ c (fun p => (hcompat p).symm)
    rw [push_refl_frame] at h1
    exact h1.symm
  have hbase0 : stabilizationScalar D hD L₀ hs₀ k_ad0 f_ad0 y = coord a c y := by
    rw [stabilizationScalar, LinearEquiv.trans_apply,
      chartChoices_spec D L₀ hD hs₀ a b₀ c s₀ t₀]
    exact adaptedChart_coordinate D L₀ hD a b₀ c s₀ t₀ y
  have hbaseτ : stabilizationScalar D hD (dat.L τ) (dat.surj τ) k_adτ f_adτ y = coord a c y := by
    rw [stabilizationScalar, LinearEquiv.trans_apply,
      chartChoices_spec D (dat.L τ) hD (dat.surj τ) a bτ c sτ tτ]
    exact adaptedChart_coordinate D (dat.L τ) hD a bτ c sτ tτ y
  have h0_fc := stabilizationScalar_frameChange D hD L₀ hs₀ k_ad0 k₀ f_ad0 f₀ y
  have hτ_fc := stabilizationScalar_frameChange D hD (dat.L τ) (dat.surj τ)
    k_adτ (push k₀ (dat.ψ τ)) f_adτ f₀ y
  rw [hbase0] at h0_fc
  rw [hbaseτ, hk_push, hf_push] at hτ_fc
  have hdet_k : (push k₀ (dat.ψ τ)).det (push k_ad0 (dat.ψ τ)) = k₀.det k_ad0 := by
    rw [det_push]
  have hdet_f : (push f_ad0 (dat.T τ)).det f₀ =
      (LinearMap.det (dat.T τ).toLinearMap)⁻¹ * f_ad0.det f₀ := by
    have hmul := det_frame_mul (push f_ad0 (dat.T τ)) f_ad0 f₀
    have hTdet : f_ad0.det (push f_ad0 (dat.T τ)) = LinearMap.det (dat.T τ).toLinearMap := by
      have h := det_push_push f_ad0 (LinearEquiv.refl ℝ (Aux n)) (dat.T τ)
      rw [push_refl_frame] at h
      simpa using h
    have hswap := det_frame_swap f_ad0 (push f_ad0 (dat.T τ))
    rw [hTdet] at hswap
    have hinv : (push f_ad0 (dat.T τ)).det f_ad0 = (LinearMap.det (dat.T τ).toLinearMap)⁻¹ :=
      eq_inv_of_mul_eq_one_right hswap
    rw [hmul, hinv]
  rw [hdet_k, hdet_f] at hτ_fc
  rw [hτ_fc, h0_fc]
  ring

theorem stabilizationScalar_push_symm_one (τ : ℝ)
    (k₀ : Frame (stabilizedKernel D L₀)) (f₀ : Frame (Aux n)) :
    (stabilizationScalar D hD (dat.L τ) (dat.surj τ) (push k₀ (dat.ψ τ)) f₀).symm 1 =
      (LinearMap.det (dat.T τ).toLinearMap) •
        (stabilizationScalar D hD L₀ hs₀ k₀ f₀).symm 1 := by
  have hpos := dat.T_det_pos τ
  have h := linearEquiv_symm_one_of_apply_eq
    (stabilizationScalar D hD L₀ hs₀ k₀ f₀)
    (stabilizationScalar D hD (dat.L τ) (dat.surj τ) (push k₀ (dat.ψ τ)) f₀)
    (LinearMap.det (dat.T τ).toLinearMap)⁻¹
    (inv_ne_zero hpos.ne')
    (dat.stabilizationScalar_push τ k₀ f₀)
  simpa [inv_inv] using h

end AffineStabData

/-- Construct `AffineStabData` from a direct-sum projection `P : Aux n →ₗ[ℝ] Aux n` (`P ∘ P = P`)
such that `L₀ ∘ P = L₀`, `L₁ ∘ P = L₀ ∘ P`, and `(D, L₀)` is surjective. -/
def mkAffineStabData (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (L₀ L₁ : Aux n →ₗ[ℝ] Y) (hs₀ : Function.Surjective (stabilizedValue D L₀))
    (P : Aux n →ₗ[ℝ] Aux n)
    (hP_idem : ∀ a, P (P a) = P a)
    (hL₀_P : ∀ a, L₀ (P a) = L₀ a)
    (hL₁_P : ∀ a, L₁ (P a) = L₀ (P a)) :
    AffineStabData D hD L₀ L₁ hs₀ := by
  let Q : Aux n →ₗ[ℝ] Aux n := LinearMap.id - P
  have hQP : ∀ a, Q (P a) = 0 := fun a => by
    change P a - P (P a) = 0
    rw [hP_idem, sub_self]
  have hsolve : ∀ i : Fin n, ∃ p : Aux n × W, L₀ (P p.1) + D p.2 = -(L₁ (Q (Pi.single i 1)) - L₀ (Q (Pi.single i 1))) := by
    intro i
    obtain ⟨⟨a, w⟩, h⟩ := hs₀ (-(L₁ (Q (Pi.single i 1)) - L₀ (Q (Pi.single i 1))))
    exact ⟨(a, w), by rw [hL₀_P]; exact h⟩
  let b_vec : Fin n → Aux n := fun i => P (Classical.choose (hsolve i)).1
  let w_vec : Fin n → W := fun i => (Classical.choose (hsolve i)).2
  let B₀ : Aux n →ₗ[ℝ] Aux n :=
    { toFun := fun a => ∑ i : Fin n, a i • b_vec i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let W₀ : Aux n →ₗ[ℝ] W :=
    { toFun := fun a => ∑ i : Fin n, a i • w_vec i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let B : Aux n →ₗ[ℝ] Aux n := B₀.comp Q
  let Wlift : Aux n →ₗ[ℝ] W := W₀.comp Q
  have hPB : ∀ a, P (B a) = B a := by
    intro a
    change P (∑ i : Fin n, Q a i • b_vec i) = ∑ i : Fin n, Q a i • b_vec i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    exact hP_idem _
  refine
    { B := B
      Wlift := Wlift
      B_sq := fun a => by
        change B₀ (Q (B a)) = 0
        rw [← hPB a, hQP, map_zero]
      Wlift_B := fun a => by
        change W₀ (Q (B a)) = 0
        rw [← hPB a, hQP, map_zero]
      lift_eq := fun a => by
        have hQa : Q a = ∑ i : Fin n, Q a i • (Pi.single i (1 : ℝ) : Aux n) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : L₀ (B a) + D (Wlift a) =
            ∑ i : Fin n, Q a i • (L₀ (b_vec i) + D (w_vec i)) := by
          change L₀ (∑ i : Fin n, Q a i • b_vec i) + D (∑ i : Fin n, Q a i • w_vec i) = _
          rw [map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, smul_add]
        rw [h1]
        have h2 : ∀ i : Fin n, L₀ (b_vec i) + D (w_vec i) =
            -(L₁ (Q (Pi.single i 1)) - L₀ (Q (Pi.single i 1))) := fun i =>
          Classical.choose_spec (hsolve i)
        simp_rw [h2]
        have h3 : ∑ i : Fin n, Q a i • (-(L₁ (Q (Pi.single i 1)) - L₀ (Q (Pi.single i 1)))) =
            -(L₁ (Q (Q a)) - L₀ (Q (Q a))) := by
          conv_rhs => rw [hQa, map_sum, map_sum, map_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, map_smul, ← smul_sub, ← smul_neg]
        rw [h3]
        have hQQ : Q (Q a) = Q a := by
          change (a - P a) - P (a - P a) = a - P a
          rw [map_sub, hP_idem, sub_self, sub_zero]
        rw [hQQ]
        have hdiff : L₁ (Q a) - L₀ (Q a) = L₁ a - L₀ a := by
          change L₁ (a - P a) - L₀ (a - P a) = L₁ a - L₀ a
          rw [map_sub, map_sub, hL₁_P]
          abel
        rw [hdiff]
      L₁_B := fun a => by
        rw [← hPB a, hL₁_P] }

end AffineTriv

/-! ## 2. Helper lemmas for orientations and target models -/

section Helpers

private theorem orientation_equiv_eq_of_eval_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    {Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation}
    (v : determinantModel d.glued.op) (hv : v ≠ 0)
    (heq : ∀ (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      ((Φ (x₁ ⊗ₜ[ℤ] x₂)).val v : ℝ) = ((Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v : ℝ)) :
    Φ = Φ' := by
  have hfr : Module.finrank ℝ (determinantModel d.glued.op) = 1 :=
    determinantModel_rank d.glued.op d.glued.fredholm
  haveI : FiniteDimensional ℝ (determinantModel d.glued.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact one_pos)
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x₁ x₂
  apply (orientationEvalEquiv hfr v hv).injective
  change (Φ (x₁ ⊗ₜ[ℤ] x₂)).val v = (Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v
  exact Int.cast_injective (α := ℝ) (heq x₁ x₂)

private theorem targetModel_eq_of_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w w' : Y} {η η' : FloerForms x.raw}
    (h : m.rel w η) (h' : m.rel w' η') (hae : AEEqOnPlane η η') : w = w' := by
  have hcar : η' ∈ m.choice.targetCarrier := m.isRealization.rep_mem w' η' h'
  exact m.rel_injective (m.ae_rep w η η' h hae hcar) h'

private theorem L3_eq_of_L1_L2_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (S S' : FloerStabilization d)
    (a₁ : Aux S.n₁) (a₂ : Aux S.n₂) (a₁' : Aux S'.n₁) (a₂' : Aux S'.n₂)
    (h₁ : S.L₁ a₁ = S'.L₁ a₁') (h₂ : S.L₂ a₂ = S'.L₂ a₂') :
    S.L₃ (S.e.toLinearMap (a₁, a₂)) = S'.L₃ (S'.e.toLinearMap (a₁', a₂')) := by
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (S.L₁ a₁)
  obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (S.L₂ a₂)
  obtain ⟨η₃, hη₃, hae₃⟩ := S.Λ_glued a₁ a₂ η₁ η₂ hη₁ hη₂
  obtain ⟨η₃', hη₃', hae₃'⟩ := S'.Λ_glued a₁' a₂' η₁ η₂ (h₁ ▸ hη₁) (h₂ ▸ hη₂)
  exact targetModel_eq_of_ae d.glued.tgt hη₃ hη₃'
    (Filter.EventuallyEq.trans hae₃ (Filter.EventuallyEq.symm hae₃'))

/-- Projection onto the first `n` coordinates of `Aux (n + n')`. -/
private def projFirst (n n' : ℕ) : Aux (n + n') →ₗ[ℝ] Aux (n + n') where
  toFun a i := Fin.addCases (fun j => a (Fin.castAdd n' j)) (fun _ => (0 : ℝ)) i
  map_add' a b := by
    ext i
    refine Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_smul' c a := by
    ext i
    refine Fin.addCases (fun j => by simp) (fun j => by simp) i

private lemma projFirst_idem (n n' : ℕ) (a : Aux (n + n')) :
    projFirst n n' (projFirst n n' a) = projFirst n n' a := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [projFirst]
  · simp [projFirst]

private lemma projFirst_castAdd (n n' : ℕ) (a : Aux (n + n')) (j : Fin n) :
    projFirst n n' a (Fin.castAdd n' j) = a (Fin.castAdd n' j) := by
  simp [projFirst]

private lemma projFirst_natAdd (n n' : ℕ) (a : Aux (n + n')) (j : Fin n') :
    projFirst n n' a (Fin.natAdd n j) = 0 := by
  simp [projFirst]

private def prodEquiv {A B A' B' : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup B'] [Module ℝ B']
    (e₁ : A ≃ₗ[ℝ] A') (e₂ : B ≃ₗ[ℝ] B') : (A × B) ≃ₗ[ℝ] (A' × B') where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_smul' c p := Prod.ext (map_smul e₁ c p.1) (map_smul e₂ c p.2)

private lemma gluedL2Inner_bilin
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) :
    ∃ B : (Aux n × d.glued.W) →ₗ[ℝ] (Aux n × d.glued.W) →ₗ[ℝ] ℝ,
      ∀ u v, B u v = gluedL2Inner d hL2 I u v := by
  let toL2 : d.glued.W →ₗ[ℝ] d.L2Sub :=
    { toFun := fun w => ⟨w, hL2.symm ▸ Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨
    { toFun := fun u =>
        { toFun := fun v => I.inner u.1 v.1 + d.inner (toL2 u.2) (toL2 v.2)
          map_add' := fun v₁ v₂ => by
            show I.inner u.1 (v₁.1 + v₂.1) + d.inner (toL2 u.2) (toL2 v₁.2 + toL2 v₂.2) =
              (I.inner u.1 v₁.1 + d.inner (toL2 u.2) (toL2 v₁.2)) +
              (I.inner u.1 v₂.1 + d.inner (toL2 u.2) (toL2 v₂.2))
            rw [map_add, map_add]; ring
          map_smul' := fun c v => by
            show I.inner u.1 (c • v.1) + d.inner (toL2 u.2) (c • toL2 v.2) =
              c * (I.inner u.1 v.1 + d.inner (toL2 u.2) (toL2 v.2))
            rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        show I.inner (u₁.1 + u₂.1) v.1 + d.inner (toL2 u₁.2 + toL2 u₂.2) (toL2 v.2) =
          (I.inner u₁.1 v.1 + d.inner (toL2 u₁.2) (toL2 v.2)) +
          (I.inner u₂.1 v.1 + d.inner (toL2 u₂.2) (toL2 v.2))
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        show I.inner (c • u.1) v.1 + d.inner (c • toL2 u.2) (toL2 v.2) =
          c * (I.inner u.1 v.1 + d.inner (toL2 u.2) (toL2 v.2))
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring },
    fun _ _ => rfl⟩

private lemma continuous_quad_clm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₀ A₁ A₂ : E →L[ℝ] F) :
    Continuous (fun t : Interval => A₀ + t.val • A₁ + (t.val * t.val) • A₂) :=
  (continuous_const.add (continuous_subtype_val.smul continuous_const)).add
    ((continuous_subtype_val.mul continuous_subtype_val).smul continuous_const)

end Helpers

/-! ## 3. Main fixed-diagram homotopy comparison theorem -/

theorem proved :
    ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
      (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤)
      (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
      (S₀ S₁ : FloerStabilization d)
      (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S₀.L₃)
      (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S₁.L₃)
      (Φ₀ Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
      (L₃₀ L₃₁ : Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n)) →ₗ[ℝ] d.glued.Y)
      (e : (Aux (C₁.n + C₁'.n) × Aux (C₂.n + C₂'.n)) ≃ₗ[ℝ]
        Aux ((C₁.n + C₁'.n) + (C₂.n + C₂'.n))),
      S₀.Matches (C₁.addZero C₁'.n) (C₂.addZero C₂'.n)
        (stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)) →
      S₀.Glued κ₀ → FloerGluingFormula d S₀ κ₀ Φ₀ →
      S₁.Matches (C₁.append C₁') (C₂.append C₂')
        (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) →
      S₁.Glued κ₁ → FloerGluingFormula d S₁ κ₁ Φ₁ →
      HEq S₀.L₃ L₃₀ → HEq S₁.L₃ L₃₁ →
      (∀ (a₁ : Aux (C₁.n + C₁'.n)) (a₂ : Aux (C₂.n + C₂'.n))
        (i : Fin ((C₁.n + C₁'.n) + (C₂.n + C₂'.n))),
        e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
      (∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
        ∀ x : stabilizedKernel m₁.op
            (AffineStabData.affineMap (n := C₁.n + C₁'.n) (C₁.addZero C₁'.n).L (C₁.append C₁').L τ) ×
            stabilizedKernel m₂.op
            (AffineStabData.affineMap (n := C₂.n + C₂'.n) (C₂.addZero C₂'.n).L (C₂.append C₂').L τ),
          x ≠ 0 →
          ∃ z : stabilizedKernel d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ),
            gluedL2Inner d hL2
              (stdAuxInnerProduct ((C₁.n + C₁'.n) + (C₂.n + C₂'.n)))
              (d.preglueKernel e
                (AffineStabData.affineMap (n := C₁.n + C₁'.n) (C₁.addZero C₁'.n).L (C₁.append C₁').L τ)
                (AffineStabData.affineMap (n := C₂.n + C₂'.n) (C₂.addZero C₂'.n).L (C₂.append C₂').L τ) x)
              z.val ≠ 0) →
      Φ₀ = Φ₁ := by
  intro T p q r k δ m₁ m₂ d hL2 C₁ C₁' C₂ C₂' S₀ S₁ κ₀ κ₁ Φ₀ Φ₁ L₃₀ L₃₁ e
    hM₀ hG₀ hF₀ hM₁ hG₁ hF₁ hL₃₀ hL₃₁ he_apply hnondeg
  -- Unpack S₀ and S₁ to eliminate all HEqs cleanly
  rcases S₀ with ⟨n₁₀, n₂₀, L₁₀, L₂₀, L₃₀', surj₁₀, surj₂₀, surj₃₀, away₁₀, away₂₀, away₃₀,
    e₀, e₀_apply, Λ₀, innerF₀, innerF₀_symm, innerF₀_nonneg, innerF₀_pos,
    kernel_le₀, proj₀, proj₀_mem, proj₀_ortho⟩
  rcases S₁ with ⟨n₁₁, n₂₁, L₁₁, L₂₁, L₃₁', surj₁₁, surj₂₁, surj₃₁, away₁₁, away₂₁, away₃₁,
    e₁, e₁_apply, Λ₁, innerF₁, innerF₁_symm, innerF₁_nonneg, innerF₁_pos,
    kernel_le₁, proj₁, proj₁_mem, proj₁_ortho⟩
  rcases hM₀ with ⟨rfl, rfl, hL₁₀, hL₂₀, hI₀⟩
  rcases hM₁ with ⟨rfl, rfl, hL₁₁, hL₂₁, hI₁⟩
  cases eq_of_heq hL₁₀
  cases eq_of_heq hL₂₀
  cases eq_of_heq hI₀
  cases eq_of_heq hL₁₁
  cases eq_of_heq hL₂₁
  cases eq_of_heq hI₁
  cases eq_of_heq hL₃₀
  cases eq_of_heq hL₃₁
  dsimp only at κ₀ κ₁
  let N₁ := C₁.n + C₁'.n
  let N₂ := C₂.n + C₂'.n
  let I := stdAuxInnerProduct (N₁ + N₂)
  have he₀_eq : e₀ = e := LinearEquiv.ext fun p => by
    ext i; exact (e₀_apply p.1 p.2 i).trans (he_apply p.1 p.2 i).symm
  have he₁_eq : e₁ = e := LinearEquiv.ext fun p => by
    ext i; exact (e₁_apply p.1 p.2 i).trans (he_apply p.1 p.2 i).symm
  -- Build AffineStabData for m₁, m₂, and d.glued
  let P₁ := projFirst C₁.n C₁'.n
  let P₂ := projFirst C₂.n C₂'.n
  let P₃ : Aux (N₁ + N₂) →ₗ[ℝ] Aux (N₁ + N₂) :=
    e.toLinearMap ∘ₗ (LinearMap.prodMap P₁ P₂) ∘ₗ e.symm.toLinearMap
  have hP₁_L₀ : ∀ a, (C₁.addZero C₁'.n).L (P₁ a) = (C₁.addZero C₁'.n).L a := by
    intro a
    change C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i)) = C₁.L (fun i => a (Fin.castAdd C₁'.n i))
    congr 1; funext i; exact projFirst_castAdd C₁.n C₁'.n a i
  have hP₁_L₁ : ∀ a, (C₁.append C₁').L (P₁ a) = (C₁.addZero C₁'.n).L (P₁ a) := by
    intro a
    change C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i)) +
        C₁'.L (fun j => P₁ a (Fin.natAdd C₁.n j)) =
      C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i))
    have h0 : (fun j : Fin C₁'.n => P₁ a (Fin.natAdd C₁.n j)) = 0 := by
      funext j; exact projFirst_natAdd C₁.n C₁'.n a j
    rw [h0, map_zero, add_zero]
  have hP₂_L₀ : ∀ a, (C₂.addZero C₂'.n).L (P₂ a) = (C₂.addZero C₂'.n).L a := by
    intro a
    change C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i)) = C₂.L (fun i => a (Fin.castAdd C₂'.n i))
    congr 1; funext i; exact projFirst_castAdd C₂.n C₂'.n a i
  have hP₂_L₁ : ∀ a, (C₂.append C₂').L (P₂ a) = (C₂.addZero C₂'.n).L (P₂ a) := by
    intro a
    change C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i)) +
        C₂'.L (fun j => P₂ a (Fin.natAdd C₂.n j)) =
      C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i))
    have h0 : (fun j : Fin C₂'.n => P₂ a (Fin.natAdd C₂.n j)) = 0 := by
      funext j; exact projFirst_natAdd C₂.n C₂'.n a j
    rw [h0, map_zero, add_zero]
  have hP₃_idem : ∀ a, P₃ (P₃ a) = P₃ a := by
    intro a
    change e (P₁ (e.symm (e (P₁ (e.symm a).1, P₂ (e.symm a).2))).1,
      P₂ (e.symm (e (P₁ (e.symm a).1, P₂ (e.symm a).2))).2) =
      e (P₁ (e.symm a).1, P₂ (e.symm a).2)
    simp only [LinearEquiv.symm_apply_apply, P₁, P₂, projFirst_idem]
  let S₀_rec : FloerStabilization d :=
    ⟨N₁, N₂, (C₁.addZero C₁'.n).L, (C₂.addZero C₂'.n).L, L₃₀',
      surj₁₀, surj₂₀, surj₃₀, away₁₀, away₂₀, away₃₀,
      e₀, e₀_apply, Λ₀, I.inner, innerF₀_symm, innerF₀_nonneg, innerF₀_pos,
      kernel_le₀, proj₀, proj₀_mem, proj₀_ortho⟩
  let S₁_rec : FloerStabilization d :=
    ⟨N₁, N₂, (C₁.append C₁').L, (C₂.append C₂').L, L₃₁',
      surj₁₁, surj₂₁, surj₃₁, away₁₁, away₂₁, away₃₁,
      e₁, e₁_apply, Λ₁, I.inner, innerF₁_symm, innerF₁_nonneg, innerF₁_pos,
      kernel_le₁, proj₁, proj₁_mem, proj₁_ortho⟩
  have hP₃_L₀ : ∀ a, L₃₀' (P₃ a) = L₃₀' a := by
    intro a
    have ha := L3_eq_of_L1_L2_eq S₀_rec S₀_rec
      (P₁ (e.symm a).1) (P₂ (e.symm a).2) (e.symm a).1 (e.symm a).2
      (hP₁_L₀ _) (hP₂_L₀ _)
    change L₃₀' (e₀ (P₁ (e.symm a).1, P₂ (e.symm a).2)) =
      L₃₀' (e₀ ((e.symm a).1, (e.symm a).2)) at ha
    rw [he₀_eq, Prod.mk.eta] at ha
    exact ha.trans (congrArg L₃₀' (e.apply_symm_apply a))
  have hP₃_L₁ : ∀ a, L₃₁' (P₃ a) = L₃₀' (P₃ a) := by
    intro a
    have ha := L3_eq_of_L1_L2_eq S₁_rec S₀_rec
      (P₁ (e.symm a).1) (P₂ (e.symm a).2) (P₁ (e.symm a).1) (P₂ (e.symm a).2)
      (hP₁_L₁ _) (hP₂_L₁ _)
    change L₃₁' (e₁ (P₁ (e.symm a).1, P₂ (e.symm a).2)) =
      L₃₀' (e₀ (P₁ (e.symm a).1, P₂ (e.symm a).2)) at ha
    rw [he₁_eq, he₀_eq] at ha
    exact ha
  let dat₁ := mkAffineStabData m₁.op m₁.fredholm (C₁.addZero C₁'.n).L (C₁.append C₁').L
    surj₁₀ P₁ (projFirst_idem C₁.n C₁'.n) hP₁_L₀ hP₁_L₁
  let dat₂ := mkAffineStabData m₂.op m₂.fredholm (C₂.addZero C₂'.n).L (C₂.append C₂').L
    surj₂₀ P₂ (projFirst_idem C₂.n C₂'.n) hP₂_L₀ hP₂_L₁
  let dat₃ := mkAffineStabData d.glued.op d.glued.fredholm L₃₀' L₃₁'
    surj₃₀ P₃ hP₃_idem hP₃_L₀ hP₃_L₁
  -- Set up the finite-dimensional spaces K₀ and K₃₀
  let K₁₀ := stabilizedKernel m₁.op (C₁.addZero C₁'.n).L
  let K₂₀ := stabilizedKernel m₂.op (C₂.addZero C₂'.n).L
  let K₀ := K₁₀ × K₂₀
  let K₃₀ := stabilizedKernel d.glued.op L₃₀'
  haveI hfinK₁ : FiniteDimensional ℝ K₁₀ := stabilized_finite m₁.op _ m₁.fredholm
  haveI hfinK₂ : FiniteDimensional ℝ K₂₀ := stabilized_finite m₂.op _ m₂.fredholm
  haveI hfinK₀ : FiniteDimensional ℝ K₀ := inferInstance
  haveI hfinK₃ : FiniteDimensional ℝ K₃₀ := stabilized_finite d.glued.op _ d.glued.fredholm
  -- Polynomial bilinear pairing families G(τ) and P(τ)
  obtain ⟨B_in, hB_in⟩ := gluedL2Inner_bilin d hL2 I
  let b₃ : Frame K₃₀ := Module.finBasis ℝ K₃₀
  let rdim := Module.finrank ℝ K₃₀
  have hfin_eq : Module.finrank ℝ K₀ = rdim := κ₀.finrank_eq
  -- Affine ambient inclusions of ψ₃(τ) and preglueKernel(τ) ∘ ψ₁₂(τ)
  let amb₃₀ : K₃₀ →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W :=
    { toFun := fun u => u.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let amb₃₁ : K₃₀ →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W :=
    { toFun := fun u => (dat₃.B u.1.1, dat₃.Wlift u.1.1)
      map_add' := fun u v => Prod.ext (map_add dat₃.B _ _) (map_add dat₃.Wlift _ _)
      map_smul' := fun c u => Prod.ext (map_smul dat₃.B _ _) (map_smul dat₃.Wlift _ _) }
  have hamb₃_eq : ∀ (τ : ℝ) (u : K₃₀),
      (dat₃.ψ τ u).1 = amb₃₀ u + τ • amb₃₁ u := fun τ u => rfl
  let ambP₀ : K₀ →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W :=
    { toFun := fun x => (e (x.1.1.1, x.2.1.1), d.preglue (x.1.1.2, x.2.1.2))
      map_add' := fun x y => Prod.ext
        (by change e ((x.1.1.1, x.2.1.1) + (y.1.1.1, y.2.1.1)) = _; exact map_add e _ _)
        (by change d.preglue ((x.1.1.2, x.2.1.2) + (y.1.1.2, y.2.1.2)) = _; exact map_add d.preglue _ _)
      map_smul' := fun c x => Prod.ext
        (by change e (c • (x.1.1.1, x.2.1.1)) = c • e (x.1.1.1, x.2.1.1); exact map_smul e c _)
        (by change d.preglue (c • (x.1.1.2, x.2.1.2)) = c • d.preglue (x.1.1.2, x.2.1.2); exact map_smul d.preglue c _) }
  let ambP₁ : K₀ →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W :=
    { toFun := fun x =>
        (e (dat₁.B x.1.1.1, dat₂.B x.2.1.1),
         d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1))
      map_add' := fun x y => Prod.ext
        (by change e (dat₁.B (x.1.1.1 + y.1.1.1), dat₂.B (x.2.1.1 + y.2.1.1)) =
              e (dat₁.B x.1.1.1, dat₂.B x.2.1.1) + e (dat₁.B y.1.1.1, dat₂.B y.2.1.1)
            rw [map_add, map_add]
            exact map_add e (dat₁.B x.1.1.1, dat₂.B x.2.1.1) (dat₁.B y.1.1.1, dat₂.B y.2.1.1))
        (by change d.preglue (dat₁.Wlift (x.1.1.1 + y.1.1.1), dat₂.Wlift (x.2.1.1 + y.2.1.1)) =
              d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1) +
              d.preglue (dat₁.Wlift y.1.1.1, dat₂.Wlift y.2.1.1)
            rw [map_add, map_add]
            exact map_add d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1)
              (dat₁.Wlift y.1.1.1, dat₂.Wlift y.2.1.1))
      map_smul' := fun c x => Prod.ext
        (by change e (dat₁.B (c • x.1.1.1), dat₂.B (c • x.2.1.1)) =
              c • e (dat₁.B x.1.1.1, dat₂.B x.2.1.1)
            rw [map_smul, map_smul]
            exact map_smul e c (dat₁.B x.1.1.1, dat₂.B x.2.1.1))
        (by change d.preglue (dat₁.Wlift (c • x.1.1.1), dat₂.Wlift (c • x.2.1.1)) =
              c • d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1)
            rw [map_smul, map_smul]
            exact map_smul d.preglue c (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1)) }
  have hambP_eq : ∀ (τ : ℝ) (x : K₀),
      d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2) =
        ambP₀ x + τ • ambP₁ x := by
    intro τ x
    apply Prod.ext
    · change e (x.1.1.1 + τ • dat₁.B x.1.1.1, x.2.1.1 + τ • dat₂.B x.2.1.1) =
        e (x.1.1.1, x.2.1.1) + τ • e (dat₁.B x.1.1.1, dat₂.B x.2.1.1)
      have h : (x.1.1.1 + τ • dat₁.B x.1.1.1, x.2.1.1 + τ • dat₂.B x.2.1.1) =
          (x.1.1.1, x.2.1.1) + τ • (dat₁.B x.1.1.1, dat₂.B x.2.1.1) := rfl
      rw [h, map_add, map_smul]
    · change d.preglue (x.1.1.2 + τ • dat₁.Wlift x.1.1.1, x.2.1.2 + τ • dat₂.Wlift x.2.1.1) =
        d.preglue (x.1.1.2, x.2.1.2) + τ • d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1)
      have h : (x.1.1.2 + τ • dat₁.Wlift x.1.1.1, x.2.1.2 + τ • dat₂.Wlift x.2.1.1) =
          (x.1.1.2, x.2.1.2) + τ • (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1) := rfl
      rw [h, map_add, map_smul]
  -- Helper to turn any linear map `A →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W` and `B →ₗ[ℝ] ...` into a linear map `A →ₗ[ℝ] (Fin rdim → ℝ)`
  let mkMat {A : Type} [AddCommGroup A] [Module ℝ A]
      (f : A →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W)
      (g : K₃₀ →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W) : A →ₗ[ℝ] (Fin rdim → ℝ) :=
    { toFun := fun x i => B_in (f x) (g (b₃ i))
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun c x => by ext i; simp [map_smul] }
  let G_lin (τ : ℝ) : K₃₀ →ₗ[ℝ] (Fin rdim → ℝ) :=
    mkMat amb₃₀ amb₃₀ + τ • (mkMat amb₃₀ amb₃₁ + mkMat amb₃₁ amb₃₀) +
      (τ * τ) • mkMat amb₃₁ amb₃₁
  let P_lin (τ : ℝ) : K₀ →ₗ[ℝ] (Fin rdim → ℝ) :=
    mkMat ambP₀ amb₃₀ + τ • (mkMat ambP₀ amb₃₁ + mkMat ambP₁ amb₃₀) +
      (τ * τ) • mkMat ambP₁ amb₃₁
  have hG_apply : ∀ (τ : ℝ) (u : K₃₀) (i : Fin rdim),
      G_lin τ u i = gluedL2Inner d hL2 I (dat₃.ψ τ u).1 (dat₃.ψ τ (b₃ i)).1 := by
    intro τ u i
    rw [← hB_in, hamb₃_eq, hamb₃_eq]
    have hrhs : B_in (amb₃₀ u + τ • amb₃₁ u) (amb₃₀ (b₃ i) + τ • amb₃₁ (b₃ i)) =
        B_in (amb₃₀ u) (amb₃₀ (b₃ i)) +
        τ * (B_in (amb₃₀ u) (amb₃₁ (b₃ i)) + B_in (amb₃₁ u) (amb₃₀ (b₃ i))) +
        (τ * τ) * B_in (amb₃₁ u) (amb₃₁ (b₃ i)) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hrhs]
    rfl
  have hP_apply : ∀ (τ : ℝ) (x : K₀) (i : Fin rdim),
      P_lin τ x i =
        gluedL2Inner d hL2 I
          (d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2))
          (dat₃.ψ τ (b₃ i)).1 := by
    intro τ x i
    rw [← hB_in, hambP_eq, hamb₃_eq]
    have hrhs : B_in (ambP₀ x + τ • ambP₁ x) (amb₃₀ (b₃ i) + τ • amb₃₁ (b₃ i)) =
        B_in (ambP₀ x) (amb₃₀ (b₃ i)) +
        τ * (B_in (ambP₀ x) (amb₃₁ (b₃ i)) + B_in (ambP₁ x) (amb₃₀ (b₃ i))) +
        (τ * τ) * B_in (ambP₁ x) (amb₃₁ (b₃ i)) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hrhs]
    rfl
  -- G_lin τ is bijective for all τ : ℝ
  have hG_bij : ∀ τ : ℝ, Function.Bijective (G_lin τ) := by
    intro τ
    have hinj : Function.Injective (G_lin τ) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hzero_all : ∀ v : K₃₀, gluedL2Inner d hL2 I (dat₃.ψ τ u).1 (dat₃.ψ τ v).1 = 0 := by
        intro v
        have hv : v = ∑ i : Fin rdim, b₃.repr v i • b₃ i := (b₃.sum_repr v).symm
        rw [hv, map_sum, ← hB_in]
        have hval : (∑ i : Fin rdim, dat₃.ψ τ (b₃.repr v i • b₃ i)).1 =
            ∑ i : Fin rdim, b₃.repr v i • (dat₃.ψ τ (b₃ i)).1 := by
          simp [map_smul]
        rw [hval, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hB_in, ← hG_apply, hu]
        simp
      have hself := hzero_all u
      dsimp only [gluedL2Inner] at hself
      have hnn1 := I.nonneg (dat₃.ψ τ u).1.1
      have hnn2 := d.inner_nonneg ⟨(dat₃.ψ τ u).1.2, hL2.symm ▸ Submodule.mem_top⟩
      have h1 : (dat₃.ψ τ u).1.1 = 0 := (I.pos _).mp (by linarith)
      have h2 : (⟨(dat₃.ψ τ u).1.2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) = 0 :=
        (d.inner_pos _).mp (by linarith)
      have hψ0 : dat₃.ψ τ u = 0 := Subtype.ext (Prod.ext h1 (congrArg Subtype.val h2))
      exact (dat₃.ψ τ).injective (by rw [hψ0, map_zero])
    have hfr : Module.finrank ℝ K₃₀ = Module.finrank ℝ (Fin rdim → ℝ) := by
      simp [rdim]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
  -- P_lin τ is bijective for all τ ∈ [0, 1]
  have hP_bij : ∀ τ : Interval, Function.Bijective (P_lin τ.val) := by
    intro τ
    have hinj : Function.Injective (P_lin τ.val) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hx' : (dat₁.ψ τ.val x.1, dat₂.ψ τ.val x.2) ≠ 0 := by
        intro h0
        apply hx0
        exact Prod.ext
          ((dat₁.ψ τ.val).injective (by simpa using congrArg Prod.fst h0))
          ((dat₂.ψ τ.val).injective (by simpa using congrArg Prod.snd h0))
      obtain ⟨z, hz⟩ := hnondeg τ.val τ.property.1 τ.property.2
        (dat₁.ψ τ.val x.1, dat₂.ψ τ.val x.2) hx'
      apply hz
      let u := (dat₃.ψ τ.val).symm z
      have hz_eq : z = dat₃.ψ τ.val u := ((dat₃.ψ τ.val).apply_symm_apply z).symm
      rw [hz_eq]
      have hu : u = ∑ i : Fin rdim, b₃.repr u i • b₃ i := (b₃.sum_repr u).symm
      rw [hu, map_sum, ← hB_in]
      have hval : (∑ i : Fin rdim, dat₃.ψ τ.val (b₃.repr u i • b₃ i)).1 =
          ∑ i : Fin rdim, b₃.repr u i • (dat₃.ψ τ.val (b₃ i)).1 := by
        simp [map_smul]
      rw [hval, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, hB_in]
      change b₃.repr u i •
        gluedL2Inner d hL2 I
          (d.preglueKernel e (dat₁.L τ.val) (dat₂.L τ.val) (dat₁.ψ τ.val x.1, dat₂.ψ τ.val x.2))
          (dat₃.ψ τ.val (b₃ i)).1 = 0
      rw [← hP_apply, hx]
      simp
    have hfr : Module.finrank ℝ K₀ = Module.finrank ℝ (Fin rdim → ℝ) := by
      rw [hfin_eq]; simp [rdim]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
  -- Apply det_pos_of_path to G_lin and P_lin
  let γG : Interval → (K₃₀ →L[ℝ] (Fin rdim → ℝ)) := fun t => (G_lin t.val).toContinuousLinearMap
  let γP : Interval → (K₀ →L[ℝ] (Fin rdim → ℝ)) := fun t => (P_lin t.val).toContinuousLinearMap
  have hγG_cont : Continuous γG := by
    have h : γG = fun t =>
        (mkMat amb₃₀ amb₃₀).toContinuousLinearMap +
        t.val • ((mkMat amb₃₀ amb₃₁ + mkMat amb₃₁ amb₃₀).toContinuousLinearMap) +
        (t.val * t.val) • (mkMat amb₃₁ amb₃₁).toContinuousLinearMap := by
      funext t; apply ContinuousLinearMap.ext; intro u; ext i; rfl
    rw [h]
    exact continuous_quad_clm _ _ _
  have hγP_cont : Continuous γP := by
    have h : γP = fun t =>
        (mkMat ambP₀ amb₃₀).toContinuousLinearMap +
        t.val • ((mkMat ambP₀ amb₃₁ + mkMat ambP₁ amb₃₀).toContinuousLinearMap) +
        (t.val * t.val) • (mkMat ambP₁ amb₃₁).toContinuousLinearMap := by
      funext t; apply ContinuousLinearMap.ext; intro x; ext i; rfl
    rw [h]
    exact continuous_quad_clm _ _ _
  let G0e : K₃₀ ≃L[ℝ] (Fin rdim → ℝ) :=
    (LinearEquiv.ofBijective (G_lin 0) (hG_bij 0)).toContinuousLinearEquiv
  let G1e : K₃₀ ≃L[ℝ] (Fin rdim → ℝ) :=
    (LinearEquiv.ofBijective (G_lin 1) (hG_bij 1)).toContinuousLinearEquiv
  let P0e : K₀ ≃L[ℝ] (Fin rdim → ℝ) :=
    (LinearEquiv.ofBijective (P_lin 0) (hP_bij ⟨0, by norm_num⟩)).toContinuousLinearEquiv
  let P1e : K₀ ≃L[ℝ] (Fin rdim → ℝ) :=
    (LinearEquiv.ofBijective (P_lin 1)
      (hP_bij ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩)).toContinuousLinearEquiv
  have hdetG_pos : 0 < LinearMap.det (G0e.symm.toLinearEquiv.toLinearMap ∘ₗ G1e.toLinearEquiv.toLinearMap) :=
    det_pos_of_path G0e G1e γG hγG_cont (fun t => hG_bij t.val)
      (ContinuousLinearMap.ext fun _ => rfl) (ContinuousLinearMap.ext fun _ => rfl)
  have hdetP_pos : 0 < LinearMap.det (P0e.symm.toLinearEquiv.toLinearMap ∘ₗ P1e.toLinearEquiv.toLinearMap) :=
    det_pos_of_path P0e P1e γP hγP_cont hP_bij
      (ContinuousLinearMap.ext fun _ => rfl) (ContinuousLinearMap.ext fun _ => rfl)
  -- Identify endpoint maps: G_lin 0 ∘ κ₀ = P_lin 0 and G_lin 1 ∘ ((ψ₃ 1)⁻¹ ∘ κ₁ ∘ ψ₁₂ 1) = P_lin 1
  have hψ₁_0 : ∀ x : K₁₀, (dat₁.ψ 0 x).1 = x.1 := fun x => Prod.ext
    (by change x.1.1 + (0 : ℝ) • dat₁.B x.1.1 = x.1.1; rw [zero_smul, add_zero])
    (by change x.1.2 + (0 : ℝ) • dat₁.Wlift x.1.1 = x.1.2; rw [zero_smul, add_zero])
  have hψ₂_0 : ∀ x : K₂₀, (dat₂.ψ 0 x).1 = x.1 := fun x => Prod.ext
    (by change x.1.1 + (0 : ℝ) • dat₂.B x.1.1 = x.1.1; rw [zero_smul, add_zero])
    (by change x.1.2 + (0 : ℝ) • dat₂.Wlift x.1.1 = x.1.2; rw [zero_smul, add_zero])
  have hψ₃_0 : ∀ u : K₃₀, (dat₃.ψ 0 u).1 = u.1 := fun u => Prod.ext
    (by change u.1.1 + (0 : ℝ) • dat₃.B u.1.1 = u.1.1; rw [zero_smul, add_zero])
    (by change u.1.2 + (0 : ℝ) • dat₃.Wlift u.1.1 = u.1.2; rw [zero_smul, add_zero])
  have hL₁_1 : dat₁.L 1 = (C₁.append C₁').L := LinearMap.ext fun a => by
    change (1 - (1 : ℝ)) • (C₁.addZero C₁'.n).L a + (1 : ℝ) • (C₁.append C₁').L a = (C₁.append C₁').L a
    rw [sub_self, zero_smul, zero_add, one_smul]
  have hL₂_1 : dat₂.L 1 = (C₂.append C₂').L := LinearMap.ext fun a => by
    change (1 - (1 : ℝ)) • (C₂.addZero C₂'.n).L a + (1 : ℝ) • (C₂.append C₂').L a = (C₂.append C₂').L a
    rw [sub_self, zero_smul, zero_add, one_smul]
  have hL₃_1 : dat₃.L 1 = L₃₁' := LinearMap.ext fun a => by
    change (1 - (1 : ℝ)) • L₃₀' a + (1 : ℝ) • L₃₁' a = L₃₁' a
    rw [sub_self, zero_smul, zero_add, one_smul]
  -- Cast equivalences between dat.L 1 and endpoint stabilizations
  let c₁ : stabilizedKernel m₁.op (dat₁.L 1) ≃ₗ[ℝ] stabilizedKernel m₁.op (C₁.append C₁').L :=
    { toFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented m₁.op (dat₁.L 1)).toLinearMap := x.2
        rwa [hL₁_1] at hx⟩
      invFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented m₁.op (C₁.append C₁').L).toLinearMap := x.2
        rwa [← hL₁_1] at hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c₂ : stabilizedKernel m₂.op (dat₂.L 1) ≃ₗ[ℝ] stabilizedKernel m₂.op (C₂.append C₂').L :=
    { toFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented m₂.op (dat₂.L 1)).toLinearMap := x.2
        rwa [hL₂_1] at hx⟩
      invFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented m₂.op (C₂.append C₂').L).toLinearMap := x.2
        rwa [← hL₂_1] at hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c₃ : stabilizedKernel d.glued.op (dat₃.L 1) ≃ₗ[ℝ] stabilizedKernel d.glued.op L₃₁' :=
    { toFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented d.glued.op (dat₃.L 1)).toLinearMap := x.2
        rwa [hL₃_1] at hx⟩
      invFun := fun x => ⟨x.1, by
        let v := x.1
        have hx : v ∈ LinearMap.ker (augmented d.glued.op L₃₁').toLinearMap := x.2
        rwa [← hL₃_1] at hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ₁_1 : K₁₀ ≃ₗ[ℝ] stabilizedKernel m₁.op (C₁.append C₁').L := (dat₁.ψ 1).trans c₁
  let ψ₂_1 : K₂₀ ≃ₗ[ℝ] stabilizedKernel m₂.op (C₂.append C₂').L := (dat₂.ψ 1).trans c₂
  let ψ₃_1 : K₃₀ ≃ₗ[ℝ] stabilizedKernel d.glued.op L₃₁' := (dat₃.ψ 1).trans c₃
  let ψ₁₂_1 : K₀ ≃ₗ[ℝ]
      (stabilizedKernel m₁.op (C₁.append C₁').L × stabilizedKernel m₂.op (C₂.append C₂').L) :=
    prodEquiv ψ₁_1 ψ₂_1
  let U₁ : K₀ ≃ₗ[ℝ] K₀ := (ψ₁₂_1.trans κ₁).trans (ψ₃_1.symm.trans κ₀.symm)
  have hEP0 : ∀ x : K₀, G0e (κ₀ x) = P0e x := by
    intro x
    ext i
    change G_lin 0 (κ₀ x) i = P_lin 0 x i
    rw [hG_apply, hP_apply, hψ₃_0, hψ₃_0]
    have hpre_eq : d.preglueKernel e (dat₁.L 0) (dat₂.L 0) (dat₁.ψ 0 x.1, dat₂.ψ 0 x.2) =
        d.preglueKernel e₀ (C₁.addZero C₁'.n).L (C₂.addZero C₂'.n).L x := by
      apply Prod.ext
      · change e ((dat₁.ψ 0 x.1).1.1, (dat₂.ψ 0 x.2).1.1) = e₀ (x.1.1.1, x.2.1.1)
        rw [hψ₁_0, hψ₂_0, he₀_eq]; rfl
      · change d.preglue ((dat₁.ψ 0 x.1).1.2, (dat₂.ψ 0 x.2).1.2) = d.preglue (x.1.1.2, x.2.1.2)
        rw [hψ₁_0, hψ₂_0]
    rw [hpre_eq]
    have horth := proj₀_ortho x (b₃ i)
    have hκ : (κ₀ x).1 = proj₀ (d.preglueKernel e₀ (C₁.addZero C₁'.n).L (C₂.addZero C₂'.n).L x) :=
      hG₀ x
    have hsub : gluedL2Inner d hL2 I
        (d.preglueKernel e₀ (C₁.addZero C₁'.n).L (C₂.addZero C₂'.n).L x - (κ₀ x).1) (b₃ i).1 = 0 := by
      dsimp only [gluedL2Inner]
      rw [hκ]
      exact horth
    simp only [← hB_in] at hsub ⊢
    rw [map_sub, LinearMap.sub_apply] at hsub
    linarith
  have hEP1 : ∀ x : K₀, G1e (κ₀ (U₁ x)) = P1e x := by
    intro x
    ext i
    change G_lin 1 (κ₀ (U₁ x)) i = P_lin 1 x i
    rw [hG_apply, hP_apply]
    have hval1 : (dat₃.ψ 1 (κ₀ (U₁ x))).1 = (κ₁ (ψ₁₂_1 x)).1 := by
      have h : dat₃.ψ 1 (κ₀ (U₁ x)) = c₃.symm (κ₁ (ψ₁₂_1 x)) :=
        (congrArg (dat₃.ψ 1) (κ₀.apply_symm_apply _)).trans ((dat₃.ψ 1).apply_symm_apply _)
      rw [h]; rfl
    have hpre1 : d.preglueKernel e (dat₁.L 1) (dat₂.L 1) (dat₁.ψ 1 x.1, dat₂.ψ 1 x.2) =
        d.preglueKernel e₁ (C₁.append C₁').L (C₂.append C₂').L (ψ₁₂_1 x) := by
      apply Prod.ext
      · change e ((dat₁.ψ 1 x.1).1.1, (dat₂.ψ 1 x.2).1.1) = e₁ ((ψ₁_1 x.1).1.1, (ψ₂_1 x.2).1.1)
        rw [he₁_eq]; rfl
      · rfl
    rw [hval1, hpre1]
    have horth := proj₁_ortho (ψ₁₂_1 x) (ψ₃_1 (b₃ i))
    have hκ : (κ₁ (ψ₁₂_1 x)).1 =
        proj₁ (d.preglueKernel e₁ (C₁.append C₁').L (C₂.append C₂').L (ψ₁₂_1 x)) := hG₁ (ψ₁₂_1 x)
    have hsub : gluedL2Inner d hL2 I
        (d.preglueKernel e₁ (C₁.append C₁').L (C₂.append C₂').L (ψ₁₂_1 x) - (κ₁ (ψ₁₂_1 x)).1)
        (dat₃.ψ 1 (b₃ i)).1 = 0 := by
      dsimp only [gluedL2Inner]
      rw [hκ]
      exact horth
    simp only [← hB_in] at hsub ⊢
    rw [map_sub, LinearMap.sub_apply] at hsub
    linarith
  -- Deduce 0 < det U₁ from hdetG_pos and hdetP_pos
  have hcomp_eq :
      (κ₀.symm.toLinearMap ∘ₗ (G0e.symm.toLinearEquiv.toLinearMap ∘ₗ G1e.toLinearEquiv.toLinearMap) ∘ₗ
        κ₀.toLinearMap) ∘ₗ U₁.toLinearMap =
      P0e.symm.toLinearEquiv.toLinearMap ∘ₗ P1e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change κ₀.symm (G0e.symm (G1e (κ₀ (U₁ x)))) = P0e.symm (P1e x)
    rw [hEP1 x]
    apply P0e.injective
    rw [P0e.apply_symm_apply, ← hEP0]
    rw [κ₀.apply_symm_apply, G0e.apply_symm_apply]
  have hdet_mul := congrArg LinearMap.det hcomp_eq
  rw [LinearMap.det_comp] at hdet_mul
  have hdet_conj : LinearMap.det
      (κ₀.symm.toLinearMap ∘ₗ (G0e.symm.toLinearEquiv.toLinearMap ∘ₗ G1e.toLinearEquiv.toLinearMap) ∘ₗ
        κ₀.toLinearMap) =
      LinearMap.det (G0e.symm.toLinearEquiv.toLinearMap ∘ₗ G1e.toLinearEquiv.toLinearMap) := by
    exact LinearMap.det_conj _ κ₀.symm
  have hdet_mul' :
      LinearMap.det (G0e.symm.toLinearEquiv.toLinearMap ∘ₗ G1e.toLinearEquiv.toLinearMap) *
        LinearMap.det U₁.toLinearMap =
      LinearMap.det (P0e.symm.toLinearEquiv.toLinearMap ∘ₗ P1e.toLinearEquiv.toLinearMap) := by
    convert hdet_mul using 2
    exact hdet_conj.symm
  have hdetU₁_pos : 0 < LinearMap.det U₁.toLinearMap :=
    pos_of_mul_pos_right (hdet_mul' ▸ hdetP_pos) hdetG_pos.le
  -- Now compare Φ₀ and Φ₁ using FloerGluingFormula
  let k₁ : Frame K₁₀ := Module.finBasis ℝ K₁₀
  let f₁ : Frame (Aux N₁) := Module.finBasis ℝ (Aux N₁)
  let k₂ : Frame K₂₀ := Module.finBasis ℝ K₂₀
  let f₂ : Frame (Aux N₂) := Module.finBasis ℝ (Aux N₂)
  let v₁₀ := (stabilizationScalar m₁.op m₁.fredholm (C₁.addZero C₁'.n).L surj₁₀ k₁ f₁).symm 1
  let v₂₀ := (stabilizationScalar m₂.op m₂.fredholm (C₂.addZero C₂'.n).L surj₂₀ k₂ f₂).symm 1
  let v₃₀ := (stabilizationScalar d.glued.op d.glued.fredholm L₃₀' surj₃₀
    (joinedFrame κ₀ k₁ k₂) (joinedFrame e₀ f₁ f₂)).symm 1
  let s₁ := LinearMap.det (dat₁.T 1).toLinearMap
  let s₂ := LinearMap.det (dat₂.T 1).toLinearMap
  let s₃ := LinearMap.det (dat₃.T 1).toLinearMap
  have hs₁_pos : 0 < s₁ := dat₁.T_det_pos 1
  have hs₂_pos : 0 < s₂ := dat₂.T_det_pos 1
  have hs₃_pos : 0 < s₃ := dat₃.T_det_pos 1
  have hv₁_1 : (stabilizationScalar m₁.op m₁.fredholm (C₁.append C₁').L surj₁₁
      (push k₁ ψ₁_1) f₁).symm 1 = s₁ • v₁₀ := by
    have h := dat₁.stabilizationScalar_push_symm_one 1 k₁ f₁
    have heq : ∀ {L L' : Aux N₁ →ₗ[ℝ] m₁.Y} (hL : L = L')
        (hS : Function.Surjective (stabilizedValue m₁.op L))
        (hS' : Function.Surjective (stabilizedValue m₁.op L'))
        (ψ : K₁₀ ≃ₗ[ℝ] stabilizedKernel m₁.op L)
        (ψ' : K₁₀ ≃ₗ[ℝ] stabilizedKernel m₁.op L'),
        (∀ x, (ψ x).1 = (ψ' x).1) →
        (stabilizationScalar m₁.op m₁.fredholm L hS (push k₁ ψ) f₁).symm 1 =
          (stabilizationScalar m₁.op m₁.fredholm L' hS' (push k₁ ψ') f₁).symm 1 := by
      rintro L L' rfl hS hS' ψ ψ' hψ
      have hψ_eq : ψ = ψ' := LinearEquiv.ext fun x => Subtype.ext (hψ x)
      subst hψ_eq; rfl
    rw [heq hL₁_1.symm surj₁₁ (dat₁.surj 1) ψ₁_1 (dat₁.ψ 1) (fun _ => rfl), h]
  have hv₂_1 : (stabilizationScalar m₂.op m₂.fredholm (C₂.append C₂').L surj₂₁
      (push k₂ ψ₂_1) f₂).symm 1 = s₂ • v₂₀ := by
    have h := dat₂.stabilizationScalar_push_symm_one 1 k₂ f₂
    have heq : ∀ {L L' : Aux N₂ →ₗ[ℝ] m₂.Y} (hL : L = L')
        (hS : Function.Surjective (stabilizedValue m₂.op L))
        (hS' : Function.Surjective (stabilizedValue m₂.op L'))
        (ψ : K₂₀ ≃ₗ[ℝ] stabilizedKernel m₂.op L)
        (ψ' : K₂₀ ≃ₗ[ℝ] stabilizedKernel m₂.op L'),
        (∀ x, (ψ x).1 = (ψ' x).1) →
        (stabilizationScalar m₂.op m₂.fredholm L hS (push k₂ ψ) f₂).symm 1 =
          (stabilizationScalar m₂.op m₂.fredholm L' hS' (push k₂ ψ') f₂).symm 1 := by
      rintro L L' rfl hS hS' ψ ψ' hψ
      have hψ_eq : ψ = ψ' := LinearEquiv.ext fun x => Subtype.ext (hψ x)
      subst hψ_eq; rfl
    rw [heq hL₂_1.symm surj₂₁ (dat₂.surj 1) ψ₂_1 (dat₂.ψ 1) (fun _ => rfl), h]
  have hpush_f : joinedFrame e₁ f₁ f₂ = joinedFrame e₀ f₁ f₂ := by
    rw [he₁_eq, he₀_eq]
  have hv₃_base : (stabilizationScalar d.glued.op d.glued.fredholm L₃₁' surj₃₁
      (push (joinedFrame κ₀ k₁ k₂) ψ₃_1) (joinedFrame e₀ f₁ f₂)).symm 1 = s₃ • v₃₀ := by
    have h := dat₃.stabilizationScalar_push_symm_one 1 (joinedFrame κ₀ k₁ k₂) (joinedFrame e₀ f₁ f₂)
    have heq : ∀ {L L' : Aux (N₁ + N₂) →ₗ[ℝ] d.glued.Y} (hL : L = L')
        (hS : Function.Surjective (stabilizedValue d.glued.op L))
        (hS' : Function.Surjective (stabilizedValue d.glued.op L'))
        (ψ : K₃₀ ≃ₗ[ℝ] stabilizedKernel d.glued.op L)
        (ψ' : K₃₀ ≃ₗ[ℝ] stabilizedKernel d.glued.op L'),
        (∀ x, (ψ x).1 = (ψ' x).1) →
        (stabilizationScalar d.glued.op d.glued.fredholm L hS (push (joinedFrame κ₀ k₁ k₂) ψ)
          (joinedFrame e₀ f₁ f₂)).symm 1 =
          (stabilizationScalar d.glued.op d.glued.fredholm L' hS' (push (joinedFrame κ₀ k₁ k₂) ψ')
            (joinedFrame e₀ f₁ f₂)).symm 1 := by
      rintro L L' rfl hS hS' ψ ψ' hψ
      have hψ_eq : ψ = ψ' := LinearEquiv.ext fun x => Subtype.ext (hψ x)
      subst hψ_eq; rfl
    rw [heq hL₃_1.symm surj₃₁ (dat₃.surj 1) ψ₃_1 (dat₃.ψ 1) (fun _ => rfl), h]
  -- Compare joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1) with push (joinedFrame κ₀ k₁ k₂) ψ₃_1
  have hdet_κ : (joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1)).det
      (push (joinedFrame κ₀ k₁ k₂) ψ₃_1) = LinearMap.det U₁.symm.toLinearMap := by
    haveI : FiniteDimensional ℝ K₁₀ := hfinK₁
    haveI : FiniteDimensional ℝ K₂₀ := hfinK₂
    haveI : FiniteDimensional ℝ K₃₀ := hfinK₃
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (C₁.append C₁').L) :=
      ψ₁_1.finiteDimensional
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (C₂.append C₂').L) :=
      ψ₂_1.finiteDimensional
    haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op L₃₁') :=
      ψ₃_1.finiteDimensional
    have h1 : joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1) =
        push (joinedFrame κ₀ k₁ k₂) ((κ₀.symm.trans (U₁.trans κ₀)).trans ψ₃_1) := by
      have hcompat : ∀ p : K₁₀ × K₂₀,
          ((κ₀.symm.trans (U₁.trans κ₀)).trans ψ₃_1) (κ₀ p) = κ₁ (ψ₁_1 p.1, ψ₂_1 p.2) := by
        intro p
        change ψ₃_1 (κ₀ (U₁ (κ₀.symm (κ₀ p)))) = κ₁ (ψ₁_1 p.1, ψ₂_1 p.2)
        rw [κ₀.symm_apply_apply]
        change ψ₃_1 (κ₀ (κ₀.symm (ψ₃_1.symm (κ₁ (ψ₁_1 p.1, ψ₂_1 p.2))))) = κ₁ (ψ₁_1 p.1, ψ₂_1 p.2)
        rw [κ₀.apply_symm_apply, ψ₃_1.apply_symm_apply]
      have hpa := @push_append_compat K₁₀ K₂₀
        (stabilizedKernel m₁.op (C₁.append C₁').L)
        (stabilizedKernel m₂.op (C₂.append C₂').L)
        K₃₀ (stabilizedKernel d.glued.op L₃₁')
        _ _ _ _ _ _ _ _ _ _ _ _
        hfinK₁ hfinK₂ ψ₁_1.finiteDimensional ψ₂_1.finiteDimensional hfinK₃ ψ₃_1.finiteDimensional
        κ₀ κ₁ ψ₁_1 ψ₂_1 ((κ₀.symm.trans (U₁.trans κ₀)).trans ψ₃_1) k₁ k₂ hcompat
      exact hpa.symm
    rw [h1, det_push_push]
    have hmap : (((κ₀.symm.trans (U₁.trans κ₀)).trans ψ₃_1).symm.toLinearMap ∘ₗ
        ψ₃_1.toLinearMap) = κ₀.toLinearMap ∘ₗ U₁.symm.toLinearMap ∘ₗ κ₀.symm.toLinearMap := by
      apply LinearMap.ext; intro u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm]
      rw [ψ₃_1.symm_apply_apply]
      rfl
    rw [hmap]
    exact LinearMap.det_conj U₁.symm.toLinearMap κ₀
  have hdetU₁_symm_pos : 0 < LinearMap.det U₁.symm.toLinearMap := by
    have hmul : LinearMap.det U₁.symm.toLinearMap * LinearMap.det U₁.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : U₁.symm.toLinearMap ∘ₗ U₁.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => U₁.symm_apply_apply x
      rw [hid, LinearMap.det_id]
    exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hdetU₁_pos.le
  have hv₃_1 : (stabilizationScalar d.glued.op d.glued.fredholm L₃₁' surj₃₁
      (joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1)) (joinedFrame e₁ f₁ f₂)).symm 1 =
      ((LinearMap.det U₁.symm.toLinearMap)⁻¹ * s₃) • v₃₀ := by
    rw [hpush_f,
      stabilizationScalar_symm_one_frameChange d.glued.op d.glued.fredholm L₃₁' surj₃₁
        (push (joinedFrame κ₀ k₁ k₂) ψ₃_1)
        (joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1))
        (joinedFrame e₀ f₁ f₂) (joinedFrame e₀ f₁ f₂),
      hdet_κ, Basis.det_self, mul_one, hv₃_base, smul_smul]
  have hdim_eq :
      (Module.finrank ℝ (stabilizedKernel m₁.op (C₁.append C₁').L) + N₁) * N₂ =
      (Module.finrank ℝ K₁₀ + N₁) * N₂ := by
    rw [← ψ₁_1.finrank_eq]
  apply orientation_equiv_eq_of_eval_eq v₃₀ (symm_one_ne_zero _)
  intro x₁ x₂
  have h0 : ((Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val v₃₀ : ℝ) =
      (-1 : ℝ) ^ ((Module.finrank ℝ K₁₀ + N₁) * N₂) * ((x₁.val v₁₀ : ℝ) * (x₂.val v₂₀ : ℝ)) :=
    hF₀ k₁ f₁ k₂ f₂ x₁ x₂
  have h1 : ((Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val
      ((stabilizationScalar d.glued.op d.glued.fredholm L₃₁' surj₃₁
        (joinedFrame κ₁ (push k₁ ψ₁_1) (push k₂ ψ₂_1)) (joinedFrame e₁ f₁ f₂)).symm 1) : ℝ) =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op (C₁.append C₁').L) + N₁) * N₂) *
      ((x₁.val ((stabilizationScalar m₁.op m₁.fredholm (C₁.append C₁').L surj₁₁ (push k₁ ψ₁_1) f₁).symm 1) : ℝ) *
       (x₂.val ((stabilizationScalar m₂.op m₂.fredholm (C₂.append C₂').L surj₂₁ (push k₂ ψ₂_1) f₂).symm 1) : ℝ)) :=
    hF₁ (push k₁ ψ₁_1) f₁ (push k₂ ψ₂_1) f₂ x₁ x₂
  rw [hv₁_1, hv₂_1, hv₃_1, hdim_eq] at h1
  have hx₁ : x₁.val (s₁ • v₁₀) = x₁.val v₁₀ := x₁.property.1 v₁₀ s₁ hs₁_pos
  have hx₂ : x₂.val (s₂ • v₂₀) = x₂.val v₂₀ := x₂.property.1 v₂₀ s₂ hs₂_pos
  have hΦ₁ : (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val (((LinearMap.det U₁.symm.toLinearMap)⁻¹ * s₃) • v₃₀) =
      (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val v₃₀ :=
    (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).property.1 v₃₀ _ (mul_pos (inv_pos.mpr hdetU₁_symm_pos) hs₃_pos)
  rw [hx₁, hx₂, hΦ₁] at h1
  exact h0.trans h1.symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path

end
