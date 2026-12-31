import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.ImplicitHelpers

/-!
# Quantitative C² Implicit Function Theorem on Banach Spaces

Constructs a `C²` implicit solution `ζ : X → Y` on `ball 0 (2 * R)` for `Φ(ξ, ζ ξ) = 0`
with explicit uniform bounds on `‖fderiv ℝ ζ ξ‖` and `‖iteratedFDeriv ℝ 2 ζ ξ‖`.
-/

noncomputable section
set_option maxHeartbeats 2000000

open Set Metric Topology Filter ContinuousLinearMap
open scoped NNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

section ImplicitC2

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def partialX (Φ : X × Y → Z) (p : X × Y) : X →L[ℝ] Z :=
  (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ X Y)

def partialY (Φ : X × Y → Z) (p : X × Y) : Y →L[ℝ] Z :=
  (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ X Y)

lemma implicit_exists_lipschitz
    {Φ : X × Y → Z} {z₀ : Y} {A : Y ≃L[ℝ] Z} {R₀ R₁ ρ K M₁ : ℝ}
    (hR₁ : 0 < R₁) (hR₁R₀ : R₁ ≤ R₀) (hρ : 0 < ρ) (hK : 0 < K) (hM₁ : 0 ≤ M₁)
    (hA : ‖(A.symm : Z →L[ℝ] Y)‖ ≤ K) (hR₁_small : 4 * K * M₁ * R₁ ≤ ρ)
    (hΦ₀ : Φ (0, z₀) = 0)
    (hdiff : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, DifferentiableAt ℝ Φ p)
    (hDy : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ,
      ‖partialY Φ p - A.toContinuousLinearMap‖ ≤ 1 / (2 * K))
    (hDx : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, ‖partialX Φ p‖ ≤ M₁) :
    ∃ ζ : X → Y,
      (∀ ξ ∈ ball (0 : X) R₁, ζ ξ ∈ closedBall z₀ (ρ / 2) ∧ Φ (ξ, ζ ξ) = 0) ∧
      (∀ ξ ∈ ball (0 : X) R₁, ∀ y ∈ closedBall z₀ (ρ / 2), Φ (ξ, y) = 0 → y = ζ ξ) ∧
      (∀ ξ₁ ∈ ball (0 : X) R₁, ∀ ξ₂ ∈ ball (0 : X) R₁,
        ‖ζ ξ₂ - ζ ξ₁‖ ≤ 2 * K * M₁ * ‖ξ₂ - ξ₁‖) := by
  have hcb_sub : closedBall z₀ (ρ / 2) ⊆ ball z₀ ρ := closedBall_subset_ball (by linarith)
  let T : X → Y → Y := fun ξ y => y - A.symm (Φ (ξ, y))
  have hT_lip : ∀ ξ ∈ ball (0 : X) R₁,
      LipschitzOnWith (1 / 2 : ℝ≥0) (T ξ) (closedBall z₀ (ρ / 2)) := by
    intro ξ hξ
    have hξ0 : ξ ∈ ball (0 : X) R₀ := ball_subset_ball hR₁R₀ hξ
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simpa using (convex_closedBall z₀ (ρ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := T ξ)
      (f' := fun y => ContinuousLinearMap.id ℝ Y - (A.symm : Z →L[ℝ] Y).comp (partialY Φ (ξ, y)))
      (fun y hy => by
        have h1 := (hdiff (ξ, y) ⟨hξ0, hcb_sub hy⟩).hasFDerivAt
        have h2 : HasFDerivAt (fun y' : Y => (ξ, y')) (ContinuousLinearMap.inr ℝ X Y) y :=
          (hasFDerivAt_const ξ y).prod (hasFDerivAt_id y)
        exact ((hasFDerivAt_id y).sub ((A.symm : Z →L[ℝ] Y).hasFDerivAt.comp y (h1.comp y h2))).hasFDerivWithinAt)
      (fun y hy => by
        dsimp only
        have heq : ContinuousLinearMap.id ℝ Y - (A.symm : Z →L[ℝ] Y).comp (partialY Φ (ξ, y)) =
            (A.symm : Z →L[ℝ] Y).comp (A.toContinuousLinearMap - partialY Φ (ξ, y)) := by
          ext v; simp [ContinuousLinearEquiv.coe_coe]
        rw [heq]
        calc ‖(A.symm : Z →L[ℝ] Y).comp (A.toContinuousLinearMap - partialY Φ (ξ, y))‖
            ≤ ‖(A.symm : Z →L[ℝ] Y)‖ * ‖partialY Φ (ξ, y) - A.toContinuousLinearMap‖ := by
              rw [← norm_sub_rev]; exact opNorm_comp_le _ _
          _ ≤ K * (1 / (2 * K)) := by gcongr; exact hDy (ξ, y) ⟨hξ0, hcb_sub hy⟩
          _ = (2 : ℝ)⁻¹ := by field_simp; ring)
      hy₂ hy₁
  have hΦ_lipX : ∀ y ∈ closedBall z₀ (ρ / 2), ∀ ξ₁ ∈ ball (0 : X) R₁, ∀ ξ₂ ∈ ball (0 : X) R₁,
      ‖Φ (ξ₂, y) - Φ (ξ₁, y)‖ ≤ M₁ * ‖ξ₂ - ξ₁‖ := fun y hy ξ₁ hξ₁ ξ₂ hξ₂ =>
    (convex_ball (0 : X) R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun ξ => Φ (ξ, y)) (f' := fun ξ => partialX Φ (ξ, y))
      (fun ξ hξ => ((hdiff (ξ, y) ⟨ball_subset_ball hR₁R₀ hξ, hcb_sub hy⟩).hasFDerivAt.comp ξ
        ((hasFDerivAt_id ξ).prod (hasFDerivAt_const y ξ))).hasFDerivWithinAt)
      (fun ξ hξ => hDx (ξ, y) ⟨ball_subset_ball hR₁R₀ hξ, hcb_sub hy⟩) hξ₁ hξ₂
  have hex : ∀ ξ ∈ ball (0 : X) R₁,
      ∃ y ∈ closedBall z₀ (ρ / 2), T ξ y = y ∧
        ∀ y' ∈ closedBall z₀ (ρ / 2), T ξ y' = y' → y' = y := by
    intro ξ hξ
    have hξ_norm : ‖ξ‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hξ
    have hz₀_mem : z₀ ∈ closedBall z₀ (ρ / 2) := mem_closedBall_self (by positivity)
    have hT0 : ‖T ξ z₀ - z₀‖ ≤ ρ / 4 := by
      have hsub : T ξ z₀ - z₀ = -(A.symm : Z →L[ℝ] Y) (Φ (ξ, z₀)) := by simp [T]
      rw [hsub, norm_neg]
      calc ‖(A.symm : Z →L[ℝ] Y) (Φ (ξ, z₀))‖
          ≤ ‖(A.symm : Z →L[ℝ] Y)‖ * ‖Φ (ξ, z₀) - Φ (0, z₀)‖ := by
            rw [hΦ₀, sub_zero]; exact le_opNorm (A.symm : Z →L[ℝ] Y) _
        _ ≤ K * (M₁ * ‖ξ - 0‖) := by gcongr; exact hΦ_lipX z₀ hz₀_mem 0 (mem_ball_self hR₁) ξ hξ
        _ = K * M₁ * ‖ξ‖ := by rw [sub_zero]; ring
        _ ≤ K * M₁ * R₁ := by gcongr
        _ ≤ ρ / 4 := by linarith
    have hmaps : MapsTo (T ξ) (closedBall z₀ (ρ / 2)) (closedBall z₀ (ρ / 2)) := by
      intro y hy
      have hy_norm : ‖y - z₀‖ ≤ ρ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
      have h1 : ‖T ξ y - T ξ z₀‖ ≤ (1 / 2 : ℝ) * ‖y - z₀‖ := by
        simpa [dist_eq_norm] using (hT_lip ξ hξ).dist_le_mul y hy z₀ hz₀_mem
      rw [mem_closedBall, dist_eq_norm]
      calc ‖T ξ y - z₀‖ = ‖(T ξ y - T ξ z₀) + (T ξ z₀ - z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖T ξ y - T ξ z₀‖ + ‖T ξ z₀ - z₀‖ := norm_add_le _ _
        _ ≤ (1 / 2) * (ρ / 2) + ρ / 4 := by linarith
        _ = ρ / 2 := by ring
    let S_sub : Set Y := closedBall z₀ (ρ / 2)
    haveI : CompleteSpace S_sub := IsClosed.completeSpace_coe Metric.isClosed_ball
    haveI : Nonempty S_sub := ⟨⟨z₀, hz₀_mem⟩⟩
    let f_sub : S_sub → S_sub := fun y => ⟨T ξ y.1, hmaps y.2⟩
    have hf_contr : ContractingWith (1 / 2 : ℝ≥0) f_sub :=
      ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
        fun x y => by simpa [f_sub, Subtype.edist_eq] using (hT_lip ξ hξ) x.2 y.2⟩
    obtain ⟨y, hy_fix, _⟩ := hf_contr.exists_fixedPoint ⟨z₀, hz₀_mem⟩ (edist_ne_top _ _)
    refine ⟨y.1, y.2, congrArg Subtype.val hy_fix, fun y' hy' hfix' => ?_⟩
    exact congrArg Subtype.val ((hf_contr.fixedPoint_unique (x := ⟨y', hy'⟩) (Subtype.ext hfix')).trans
      (hf_contr.fixedPoint_unique (x := y) hy_fix).symm)
  classical
  let ζ : X → Y := fun ξ => if h : ξ ∈ ball (0 : X) R₁ then (hex ξ h).choose else z₀
  have hζ_spec : ∀ ξ (h : ξ ∈ ball (0 : X) R₁),
      ζ ξ ∈ closedBall z₀ (ρ / 2) ∧ T ξ (ζ ξ) = ζ ξ ∧
        ∀ y' ∈ closedBall z₀ (ρ / 2), T ξ y' = y' → y' = ζ ξ := fun ξ h => by
    have hval : ζ ξ = (hex ξ h).choose := dif_pos h
    rw [hval]; exact (hex ξ h).choose_spec
  have hfix_iff : ∀ ξ y, T ξ y = y ↔ Φ (ξ, y) = 0 := fun ξ y => by
    simp only [T, sub_eq_self]
    exact ⟨fun h => A.symm.injective (by simpa using h), fun h => by simp [h]⟩
  refine ⟨ζ, fun ξ hξ => ⟨(hζ_spec ξ hξ).1, (hfix_iff ξ (ζ ξ)).mp (hζ_spec ξ hξ).2.1⟩,
    fun ξ hξ y hy hΦy => (hζ_spec ξ hξ).2.2 y hy ((hfix_iff ξ y).mpr hΦy), ?_⟩
  intro ξ₁ hξ₁ ξ₂ hξ₂
  obtain ⟨hm1, hfix1, _⟩ := hζ_spec ξ₁ hξ₁
  obtain ⟨hm2, hfix2, _⟩ := hζ_spec ξ₂ hξ₂
  have hstep1 : ‖T ξ₂ (ζ ξ₂) - T ξ₂ (ζ ξ₁)‖ ≤ (1 / 2 : ℝ) * ‖ζ ξ₂ - ζ ξ₁‖ := by
    simpa [dist_eq_norm] using (hT_lip ξ₂ hξ₂).dist_le_mul (ζ ξ₂) hm2 (ζ ξ₁) hm1
  have hstep2 : ‖T ξ₂ (ζ ξ₁) - T ξ₁ (ζ ξ₁)‖ ≤ K * M₁ * ‖ξ₂ - ξ₁‖ := by
    have hsub : T ξ₂ (ζ ξ₁) - T ξ₁ (ζ ξ₁) =
        -(A.symm : Z →L[ℝ] Y) (Φ (ξ₂, ζ ξ₁) - Φ (ξ₁, ζ ξ₁)) := by simp [T, map_sub]
    rw [hsub, norm_neg]
    calc ‖(A.symm : Z →L[ℝ] Y) (Φ (ξ₂, ζ ξ₁) - Φ (ξ₁, ζ ξ₁))‖
        ≤ ‖(A.symm : Z →L[ℝ] Y)‖ * ‖Φ (ξ₂, ζ ξ₁) - Φ (ξ₁, ζ ξ₁)‖ :=
          le_opNorm (A.symm : Z →L[ℝ] Y) _
      _ ≤ K * (M₁ * ‖ξ₂ - ξ₁‖) := by gcongr; exact hΦ_lipX (ζ ξ₁) hm1 ξ₁ hξ₁ ξ₂ hξ₂
      _ = K * M₁ * ‖ξ₂ - ξ₁‖ := by ring
  have htri : ‖ζ ξ₂ - ζ ξ₁‖ ≤ (1 / 2) * ‖ζ ξ₂ - ζ ξ₁‖ + K * M₁ * ‖ξ₂ - ξ₁‖ := by
    calc ‖ζ ξ₂ - ζ ξ₁‖ = ‖T ξ₂ (ζ ξ₂) - T ξ₁ (ζ ξ₁)‖ := by rw [hfix2, hfix1]
      _ = ‖(T ξ₂ (ζ ξ₂) - T ξ₂ (ζ ξ₁)) + (T ξ₂ (ζ ξ₁) - T ξ₁ (ζ ξ₁))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖T ξ₂ (ζ ξ₂) - T ξ₂ (ζ ξ₁)‖ + ‖T ξ₂ (ζ ξ₁) - T ξ₁ (ζ ξ₁)‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖ζ ξ₂ - ζ ξ₁‖ + K * M₁ * ‖ξ₂ - ξ₁‖ := add_le_add hstep1 hstep2
  linarith

lemma implicit_hasFDerivAt
    {Φ : X × Y → Z} {ζ : X → Y} {z₀ : Y} {A : Y ≃L[ℝ] Z} {R₀ R₁ ρ K M₁ : ℝ}
    (hR₁R₀ : R₁ ≤ R₀) (hρ : 0 < ρ) (hK : 0 < K)
    (hA : ‖(A.symm : Z →L[ℝ] Y)‖ ≤ K)
    (hdiff : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, DifferentiableAt ℝ Φ p)
    (hDy : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ,
      ‖partialY Φ p - A.toContinuousLinearMap‖ ≤ 1 / (2 * K))
    (hζ_mem : ∀ ξ ∈ ball (0 : X) R₁, ζ ξ ∈ closedBall z₀ (ρ / 2) ∧ Φ (ξ, ζ ξ) = 0)
    (hζ_lip : ∀ ξ₁ ∈ ball (0 : X) R₁, ∀ ξ₂ ∈ ball (0 : X) R₁,
      ‖ζ ξ₂ - ζ ξ₁‖ ≤ 2 * K * M₁ * ‖ξ₂ - ξ₁‖)
    {ξ : X} (hξ : ξ ∈ ball (0 : X) R₁) :
    HasFDerivAt ζ
      (-(Ring.inverse ((A.symm : Z →L[ℝ] Y).comp (partialY Φ (ξ, ζ ξ)))).comp
        ((A.symm : Z →L[ℝ] Y).comp (partialX Φ (ξ, ζ ξ)))) ξ := by
  have hcb_sub : closedBall z₀ (ρ / 2) ⊆ ball z₀ ρ := closedBall_subset_ball (by linarith)
  have hp_mem : (ξ, ζ ξ) ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ :=
    ⟨ball_subset_ball hR₁R₀ hξ, hcb_sub (hζ_mem ξ hξ).1⟩
  let G := (A.symm : Z →L[ℝ] Y).comp (partialY Φ (ξ, ζ ξ))
  obtain ⟨hu, _⟩ := isUnit_symm_comp_and_norm_inv_le hK hA (hDy _ hp_mem)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hΦ_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hdiff _ hp_mem).hasFDerivAt
  let g : X → X × Y := fun h => (h, ζ (ξ + h) - ζ ξ)
  have hnhds : ∀ᶠ h in 𝓝 (0 : X), ξ + h ∈ ball (0 : X) R₁ :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_ball.mem_nhds hξ)
  have hg_bound : ∀ᶠ h in 𝓝 (0 : X), ‖g h‖ ≤ max 1 (2 * K * M₁) * ‖h‖ := by
    filter_upwards [hnhds] with h hh
    have hlip := hζ_lip ξ hξ (ξ + h) hh
    rw [add_sub_cancel_left] at hlip
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg h) (le_max_left _ _))
      (hlip.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)))
  have hg_O : g =O[𝓝 (0 : X)] id := Asymptotics.IsBigO.of_bound (max 1 (2 * K * M₁)) hg_bound
  have hg_tend : Tendsto g (𝓝 (0 : X)) (𝓝 (0 : X × Y)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hg_bound
      (by simpa using tendsto_norm_zero.const_mul (max 1 (2 * K * M₁)))
  have hcomp_o : (fun h => Φ ((ξ, ζ ξ) + g h) - Φ (ξ, ζ ξ) - fderiv ℝ Φ (ξ, ζ ξ) (g h)) =o[𝓝 0]
      (fun h => h) := (hΦ_o.comp_tendsto hg_tend).trans_isBigO hg_O
  let P : Z →L[ℝ] Y := -(Ring.inverse G).comp (A.symm : Z →L[ℝ] Y)
  have hP_o : (fun h => P (Φ ((ξ, ζ ξ) + g h) - Φ (ξ, ζ ξ) - fderiv ℝ Φ (ξ, ζ ξ) (g h))) =o[𝓝 0]
      (fun h => h) := (P.isBigO_comp _ _).trans_isLittleO hcomp_o
  refine hP_o.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hnhds] with h hh
  have hΦ1 : Φ ((ξ, ζ ξ) + g h) = 0 := by
    have : (ξ, ζ ξ) + g h = (ξ + h, ζ (ξ + h)) := by ext <;> simp [g]
    rw [this]; exact (hζ_mem (ξ + h) hh).2
  have hsplit : fderiv ℝ Φ (ξ, ζ ξ) (g h) =
      partialX Φ (ξ, ζ ξ) h + partialY Φ (ξ, ζ ξ) (ζ (ξ + h) - ζ ξ) := by
    have : g h = ContinuousLinearMap.inl ℝ X Y h +
        ContinuousLinearMap.inr ℝ X Y (ζ (ξ + h) - ζ ξ) := by ext <;> simp [g]
    rw [this, map_add]; rfl
  have hinv_apply : ∀ y : Y, Ring.inverse G (G y) = y := fun y => by
    simpa [ContinuousLinearMap.mul_apply] using
      congrArg (fun f : Y →L[ℝ] Y => f y) (Ring.inverse_mul_cancel G hu)
  rw [hΦ1, (hζ_mem ξ hξ).2, sub_zero, zero_sub, map_neg, hsplit]
  simp only [P, neg_apply, comp_apply, map_add, neg_add, neg_neg]
  have h1 : Ring.inverse G ((A.symm : Z →L[ℝ] Y) (partialY Φ (ξ, ζ ξ) (ζ (ξ + h) - ζ ξ))) =
      ζ (ξ + h) - ζ ξ := hinv_apply _
  rw [h1]; abel

/-- Main quantitative `C²` Banach-space implicit function theorem. -/
theorem implicit_c2_uniform
    {Φ : X × Y → Z} {z₀ : Y} {A : Y ≃L[ℝ] Z} {R₀ R ρ K M₁ M₂ : ℝ}
    (hR : 0 < R) (hRR₀ : 2 * R ≤ R₀) (hρ : 0 < ρ) (hK : 0 < K)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hA : ‖(A.symm : Z →L[ℝ] Y)‖ ≤ K) (hR_small : 8 * K * M₁ * R ≤ ρ)
    (hΦ₀ : Φ (0, z₀) = 0)
    (hΦ_c2 : ContDiffOn ℝ 2 Φ (ball (0 : X) R₀ ×ˢ ball z₀ ρ))
    (hDy : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ,
      ‖partialY Φ p - A.toContinuousLinearMap‖ ≤ 1 / (2 * K))
    (hDx : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, ‖partialX Φ p‖ ≤ M₁)
    (hD2 : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, ‖iteratedFDeriv ℝ 2 Φ p‖ ≤ M₂) :
    ∃ ζ : X → Y,
      ContDiffOn ℝ 2 ζ (ball (0 : X) (2 * R)) ∧
      ∀ ξ ∈ ball (0 : X) (2 * R),
        ζ ξ ∈ ball z₀ ρ ∧
        Φ (ξ, ζ ξ) = 0 ∧
        (∀ y ∈ closedBall z₀ (ρ / 2), Φ (ξ, y) = 0 → y = ζ ξ) ∧
        ‖fderiv ℝ ζ ξ‖ ≤ 2 * K * M₁ ∧
        ‖iteratedFDeriv ℝ 2 ζ ξ‖ ≤ (4 * K * M₁ + 2) * K * M₂ * (1 + 2 * K * M₁) := by
  have hU_open : IsOpen (ball (0 : X) R₀ ×ˢ ball z₀ ρ) := isOpen_ball.prod isOpen_ball
  have hdiff : ∀ p ∈ ball (0 : X) R₀ ×ˢ ball z₀ ρ, DifferentiableAt ℝ Φ p := fun p hp =>
    (hΦ_c2.differentiableOn (by norm_num) p hp).differentiableAt (hU_open.mem_nhds hp)
  obtain ⟨ζ, hζ_mem, hζ_uniq, hζ_lip⟩ :=
    implicit_exists_lipschitz (by linarith) hRR₀ hρ hK hM₁ hA (by linarith) hΦ₀ hdiff hDy hDx
  have hcb_sub : closedBall z₀ (ρ / 2) ⊆ ball z₀ ρ := closedBall_subset_ball (by linarith)
  let G : X → (Y →L[ℝ] Y) := fun ξ => (A.symm : Z →L[ℝ] Y).comp (partialY Φ (ξ, ζ ξ))
  let H : X → (X →L[ℝ] Y) := fun ξ => (A.symm : Z →L[ℝ] Y).comp (partialX Φ (ξ, ζ ξ))
  let L : X → (X →L[ℝ] Y) := fun ξ => -(Ring.inverse (G ξ)).comp (H ξ)
  have hζ_fderiv : ∀ ξ ∈ ball (0 : X) (2 * R), HasFDerivAt ζ (L ξ) ξ := fun ξ hξ =>
    implicit_hasFDerivAt hRR₀ hρ hK hA hdiff hDy hζ_mem hζ_lip hξ
  have hpair_maps : MapsTo (fun ξ => (ξ, ζ ξ)) (ball (0 : X) (2 * R))
      (ball (0 : X) R₀ ×ˢ ball z₀ ρ) := fun ξ hξ =>
    ⟨ball_subset_ball hRR₀ hξ, hcb_sub (hζ_mem ξ hξ).1⟩
  have hL_norm : ∀ ξ ∈ ball (0 : X) (2 * R), ‖L ξ‖ ≤ 2 * K * M₁ := by
    intro ξ hξ
    obtain ⟨_, hGinv⟩ := isUnit_symm_comp_and_norm_inv_le hK hA (hDy _ (hpair_maps hξ))
    have hH_norm : ‖H ξ‖ ≤ K * M₁ :=
      (opNorm_comp_le _ _).trans (by gcongr; exact hDx _ (hpair_maps hξ))
    calc ‖L ξ‖ = ‖(Ring.inverse (G ξ)).comp (H ξ)‖ := norm_neg _
      _ ≤ ‖Ring.inverse (G ξ)‖ * ‖H ξ‖ := opNorm_comp_le _ _
      _ ≤ 2 * (K * M₁) := by gcongr
      _ = 2 * K * M₁ := by ring
  have hDf_c1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) (ball (0 : X) R₀ ×ˢ ball z₀ ρ) := by
    have h1 := (contDiffOn_succ_iff_fderivWithin (n := (1 : ℕ∞)) hU_open.uniqueDiffOn).mp
      (by simpa using hΦ_c2)
    exact h1.2.2.congr fun p hp => (fderivWithin_of_isOpen hU_open hp).symm
  let mapG : (X × Y →L[ℝ] Z) →L[ℝ] (Y →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ Y Z Y (A.symm : Z →L[ℝ] Y)).comp
      ((ContinuousLinearMap.compL ℝ Y (X × Y) Z).flip (ContinuousLinearMap.inr ℝ X Y))
  let mapH : (X × Y →L[ℝ] Z) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X Z Y (A.symm : Z →L[ℝ] Y)).comp
      ((ContinuousLinearMap.compL ℝ X (X × Y) Z).flip (ContinuousLinearMap.inl ℝ X Y))
  have hζ_cont : ContinuousOn ζ (ball (0 : X) (2 * R)) := fun ξ hξ =>
    (hζ_fderiv ξ hξ).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (ball (0 : X) (2 * R)) :=
    mapG.continuous.comp_continuousOn (hDf_c1.continuousOn.comp (continuousOn_id.prod hζ_cont) hpair_maps)
  have hH_cont : ContinuousOn H (ball (0 : X) (2 * R)) :=
    mapH.continuous.comp_continuousOn (hDf_c1.continuousOn.comp (continuousOn_id.prod hζ_cont) hpair_maps)
  have hGinv_cont : ContinuousOn (fun ξ => Ring.inverse (G ξ)) (ball (0 : X) (2 * R)) := by
    intro ξ hξ
    obtain ⟨⟨u, hu⟩, _⟩ := isUnit_symm_comp_and_norm_inv_le hK hA (hDy _ (hpair_maps hξ))
    have hu' : (↑u : Y →L[ℝ] Y) = G ξ := hu
    have hc := (ringInverse_hasFDerivAt_and_contDiffAt u).2
    rw [hu'] at hc
    exact hc.comp_continuousWithinAt (hG_cont ξ hξ)
  have hL_cont : ContinuousOn L (ball (0 : X) (2 * R)) :=
    ((ContinuousLinearMap.compL ℝ X Y Y).continuous₂.comp_continuousOn (hGinv_cont.prod hH_cont)).neg
  have hG_has : ∀ ξ ∈ ball (0 : X) (2 * R), HasFDerivAt G
      (mapG.comp ((fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)).comp ((ContinuousLinearMap.id ℝ X).prod (L ξ))))
      ξ := fun ξ hξ => by
    have hDf_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (ξ, ζ ξ) :=
      (hDf_c1.differentiableOn (by norm_num) _ (hpair_maps hξ)).differentiableAt
        (hU_open.mem_nhds (hpair_maps hξ))
    exact mapG.hasFDerivAt.comp ξ (hDf_diff.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).prod (hζ_fderiv ξ hξ)))
  have hH_has : ∀ ξ ∈ ball (0 : X) (2 * R), HasFDerivAt H
      (mapH.comp ((fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)).comp ((ContinuousLinearMap.id ℝ X).prod (L ξ))))
      ξ := fun ξ hξ => by
    have hDf_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (ξ, ζ ξ) :=
      (hDf_c1.differentiableOn (by norm_num) _ (hpair_maps hξ)).differentiableAt
        (hU_open.mem_nhds (hpair_maps hξ))
    exact mapH.hasFDerivAt.comp ξ (hDf_diff.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).prod (hζ_fderiv ξ hξ)))
  have hGinv_has : ∀ ξ ∈ ball (0 : X) (2 * R), HasFDerivAt (fun ξ' => Ring.inverse (G ξ'))
      ((-(((ContinuousLinearMap.compL ℝ Y Y Y).flip (Ring.inverse (G ξ))).comp
        (ContinuousLinearMap.compL ℝ Y Y Y (Ring.inverse (G ξ))))).comp (fderiv ℝ G ξ)) ξ := by
    intro ξ hξ
    obtain ⟨⟨u, hu⟩, _⟩ := isUnit_symm_comp_and_norm_inv_le hK hA (hDy _ (hpair_maps hξ))
    have hu' : (↑u : Y →L[ℝ] Y) = G ξ := hu
    have h1 := (ringInverse_hasFDerivAt_and_contDiffAt u).1
    have hinv_u : (↑u⁻¹ : Y →L[ℝ] Y) = Ring.inverse (G ξ) := by rw [← hu', Ring.inverse_unit]
    rw [hu', hinv_u] at h1
    exact h1.comp ξ (hG_has ξ hξ).differentiableAt.hasFDerivAt
  let dL : X → (X →L[ℝ] (X →L[ℝ] Y)) := fun ξ =>
    -((ContinuousLinearMap.compL ℝ X Y Y (Ring.inverse (G ξ))).comp (fderiv ℝ H ξ) +
      ((ContinuousLinearMap.compL ℝ X Y Y).flip (H ξ)).comp
        (fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ))
  have hL_has : ∀ ξ ∈ ball (0 : X) (2 * R), HasFDerivAt L (dL ξ) ξ := fun ξ hξ => by
    have hbil := (ContinuousLinearMap.compL ℝ X Y Y).isBoundedBilinearMap.hasFDerivAt
      (Ring.inverse (G ξ), H ξ)
    have hcomp := (hbil.comp ξ ((hGinv_has ξ hξ).differentiableAt.hasFDerivAt.prod
      (hH_has ξ hξ).differentiableAt.hasFDerivAt)).neg
    have hdeq : -((ContinuousLinearMap.compL ℝ X Y Y).isBoundedBilinearMap.deriv
        (Ring.inverse (G ξ), H ξ)).comp
        ((fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ).prod (fderiv ℝ H ξ)) = dL ξ := by
      ext v x
      simp [dL, IsBoundedBilinearMap.deriv_apply, add_comm]
    rwa [hdeq] at hcomp
  have hDf_c1_cont : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) (ball (0 : X) R₀ ×ˢ ball z₀ ρ) := by
    have h1 := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞)) hU_open.uniqueDiffOn).mp
      (by simpa using hDf_c1)
    exact h1.2.2.continuousOn.congr fun p hp => (fderivWithin_of_isOpen hU_open hp).symm
  have hp_c : ContinuousOn (fun ξ => (ContinuousLinearMap.id ℝ X).prod (L ξ)) (ball (0 : X) (2 * R)) := by
    let prodR : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X × Y) :=
      ContinuousLinearMap.compL ℝ X Y (X × Y) (ContinuousLinearMap.inr ℝ X Y)
    have heq : (fun ξ => (ContinuousLinearMap.id ℝ X).prod (L ξ)) =
        (fun ξ => ContinuousLinearMap.inl ℝ X Y + prodR (L ξ)) := by
      ext ξ v <;> simp [prodR]
    rw [heq]; exact continuousOn_const.add (prodR.continuous.comp_continuousOn hL_cont)
  have hcomp_c : ContinuousOn (fun ξ =>
      (fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)).comp ((ContinuousLinearMap.id ℝ X).prod (L ξ)))
      (ball (0 : X) (2 * R)) :=
    (ContinuousLinearMap.compL ℝ X (X × Y) (X × Y →L[ℝ] Z)).continuous₂.comp_continuousOn
      ((hDf_c1_cont.comp (continuousOn_id.prod hζ_cont) hpair_maps).prod hp_c)
  have hfderivG_cont : ContinuousOn (fderiv ℝ G) (ball (0 : X) (2 * R)) :=
    ((ContinuousLinearMap.compL ℝ X (X × Y →L[ℝ] Z) (Y →L[ℝ] Y) mapG).continuous.comp_continuousOn
      hcomp_c).congr fun ξ hξ => (hG_has ξ hξ).fderiv
  have hfderivH_cont : ContinuousOn (fderiv ℝ H) (ball (0 : X) (2 * R)) :=
    ((ContinuousLinearMap.compL ℝ X (X × Y →L[ℝ] Z) (X →L[ℝ] Y) mapH).continuous.comp_continuousOn
      hcomp_c).congr fun ξ hξ => (hH_has ξ hξ).fderiv
  have hfderivGinv_cont : ContinuousOn (fderiv ℝ (fun ξ' => Ring.inverse (G ξ'))) (ball (0 : X) (2 * R)) := by
    have hcA := (ContinuousLinearMap.compL ℝ Y Y Y).flip.continuous.comp_continuousOn hGinv_cont
    have hcB := (ContinuousLinearMap.compL ℝ Y Y Y).continuous.comp_continuousOn hGinv_cont
    have hcAB := ((ContinuousLinearMap.compL ℝ (Y →L[ℝ] Y) (Y →L[ℝ] Y) (Y →L[ℝ] Y)).continuous₂.comp_continuousOn
      (hcA.prod hcB)).neg
    exact ((ContinuousLinearMap.compL ℝ X (Y →L[ℝ] Y) (Y →L[ℝ] Y)).continuous₂.comp_continuousOn
      (hcAB.prod hfderivG_cont)).congr fun ξ hξ => (hGinv_has ξ hξ).fderiv
  have hfderivL_cont : ContinuousOn (fderiv ℝ L) (ball (0 : X) (2 * R)) := by
    have hc1 : ContinuousOn (fun ξ =>
        (ContinuousLinearMap.compL ℝ X Y Y (Ring.inverse (G ξ))).comp (fderiv ℝ H ξ))
        (ball (0 : X) (2 * R)) :=
      (ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (X →L[ℝ] Y)).continuous₂.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ X Y Y).continuous.comp_continuousOn hGinv_cont).prod
          hfderivH_cont)
    have hc2 : ContinuousOn (fun ξ =>
        ((ContinuousLinearMap.compL ℝ X Y Y).flip (H ξ)).comp
          (fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ))
        (ball (0 : X) (2 * R)) :=
      (ContinuousLinearMap.compL ℝ X (Y →L[ℝ] Y) (X →L[ℝ] Y)).continuous₂.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ X Y Y).flip.continuous.comp_continuousOn hH_cont).prod
          hfderivGinv_cont)
    exact (hc1.add hc2).neg.congr fun ξ hξ => (hL_has ξ hξ).fderiv
  have hL_c1 : ContDiffOn ℝ 1 L (ball (0 : X) (2 * R)) := by
    have h : ContDiffOn ℝ ((0 : ℕ∞) + 1) L (ball (0 : X) (2 * R)) := by
      rw [contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun ξ hξ => (hL_has ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr (hfderivL_cont.congr fun ξ hξ => fderivWithin_of_isOpen isOpen_ball hξ)
    simpa using h
  have hζ_c2 : ContDiffOn ℝ 2 ζ (ball (0 : X) (2 * R)) := by
    have h : ContDiffOn ℝ ((1 : ℕ∞) + 1) ζ (ball (0 : X) (2 * R)) := by
      rw [contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun ξ hξ => (hζ_fderiv ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hL_c1.congr fun ξ hξ => by
        rw [fderivWithin_of_isOpen isOpen_ball hξ, (hζ_fderiv ξ hξ).fderiv]
    simpa using h
  refine ⟨ζ, hζ_c2, fun ξ hξ => ?_⟩
  have hp := hpair_maps hξ
  obtain ⟨_, hGinv_norm⟩ := isUnit_symm_comp_and_norm_inv_le hK hA (hDy _ hp)
  refine ⟨hcb_sub (hζ_mem ξ hξ).1, (hζ_mem ξ hξ).2, hζ_uniq ξ hξ,
    (hζ_fderiv ξ hξ).fderiv ▸ hL_norm ξ hξ, ?_⟩
  have h2_eq : ‖iteratedFDeriv ℝ 2 ζ ξ‖ = ‖fderiv ℝ L ξ‖ := by
    rw [norm_iteratedFDeriv_two_eq]
    have hfeq : fderiv ℝ ζ =ᶠ[𝓝 ξ] L := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with ξ' hξ'
      exact (hζ_fderiv ξ' hξ').fderiv
    rw [hfeq.fderiv_eq]
  rw [h2_eq]
  have hpair_norm : ‖(ContinuousLinearMap.id ℝ X).prod (L ξ)‖ ≤ 1 + 2 * K * M₁ := by
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, ContinuousLinearMap.id_apply]
    refine max_le ?_ ((le_opNorm (L ξ) v).trans (by have := hL_norm ξ hξ; nlinarith [norm_nonneg v]))
    have hnn : 0 ≤ 2 * K * M₁ * ‖v‖ := by positivity
    nlinarith
  have hDf_norm : ‖fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)‖ ≤ M₂ := by
    rw [← norm_iteratedFDeriv_two_eq]; exact hD2 _ hp
  have hinr_le : ‖ContinuousLinearMap.inr ℝ X Y‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hinl_le : ‖ContinuousLinearMap.inl ℝ X Y‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hmapG_norm : ‖mapG‖ ≤ K := opNorm_le_bound _ hK.le fun T =>
    (opNorm_comp_le _ _).trans (by
      calc ‖(A.symm : Z →L[ℝ] Y)‖ * ‖T.comp (ContinuousLinearMap.inr ℝ X Y)‖
          ≤ K * (‖T‖ * ‖ContinuousLinearMap.inr ℝ X Y‖) := by gcongr; exact opNorm_comp_le _ _
        _ ≤ K * (‖T‖ * 1) := by gcongr
        _ = K * ‖T‖ := by ring)
  have hmapH_norm : ‖mapH‖ ≤ K := opNorm_le_bound _ hK.le fun T =>
    (opNorm_comp_le _ _).trans (by
      calc ‖(A.symm : Z →L[ℝ] Y)‖ * ‖T.comp (ContinuousLinearMap.inl ℝ X Y)‖
          ≤ K * (‖T‖ * ‖ContinuousLinearMap.inl ℝ X Y‖) := by gcongr; exact opNorm_comp_le _ _
        _ ≤ K * (‖T‖ * 1) := by gcongr
        _ = K * ‖T‖ := by ring)
  have hG_dnorm : ‖fderiv ℝ G ξ‖ ≤ K * M₂ * (1 + 2 * K * M₁) := by
    rw [(hG_has ξ hξ).fderiv]
    calc _ ≤ ‖mapG‖ * (‖fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)‖ * ‖(ContinuousLinearMap.id ℝ X).prod (L ξ)‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ K * (M₂ * (1 + 2 * K * M₁)) := by gcongr
      _ = K * M₂ * (1 + 2 * K * M₁) := by ring
  have hH_dnorm : ‖fderiv ℝ H ξ‖ ≤ K * M₂ * (1 + 2 * K * M₁) := by
    rw [(hH_has ξ hξ).fderiv]
    calc _ ≤ ‖mapH‖ * (‖fderiv ℝ (fderiv ℝ Φ) (ξ, ζ ξ)‖ * ‖(ContinuousLinearMap.id ℝ X).prod (L ξ)‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ K * (M₂ * (1 + 2 * K * M₁)) := by gcongr
      _ = K * M₂ * (1 + 2 * K * M₁) := by ring
  have hGinv_dnorm : ‖fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ‖ ≤
      4 * K * M₂ * (1 + 2 * K * M₁) := by
    rw [(hGinv_has ξ hξ).fderiv]
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [comp_apply, neg_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, norm_neg]
    calc ‖((Ring.inverse (G ξ)).comp (fderiv ℝ G ξ v)).comp (Ring.inverse (G ξ))‖
        ≤ (‖Ring.inverse (G ξ)‖ * ‖fderiv ℝ G ξ v‖) * ‖Ring.inverse (G ξ)‖ :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ (2 * (‖fderiv ℝ G ξ‖ * ‖v‖)) * 2 := by gcongr; exact le_opNorm _ _
      _ = 4 * ‖fderiv ℝ G ξ‖ * ‖v‖ := by ring
      _ ≤ 4 * (K * M₂ * (1 + 2 * K * M₁)) * ‖v‖ := by gcongr
      _ = (4 * K * M₂ * (1 + 2 * K * M₁)) * ‖v‖ := by ring
  rw [(hL_has ξ hξ).fderiv]
  have hH_norm : ‖H ξ‖ ≤ K * M₁ := (opNorm_comp_le _ _).trans (by gcongr; exact hDx _ hp)
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [dL, neg_apply, add_apply, comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, norm_neg]
  calc ‖(Ring.inverse (G ξ)).comp (fderiv ℝ H ξ v) +
          (fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ v).comp (H ξ)‖
      ≤ ‖Ring.inverse (G ξ)‖ * ‖fderiv ℝ H ξ v‖ +
          ‖fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ v‖ * ‖H ξ‖ :=
        (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
    _ ≤ 2 * (‖fderiv ℝ H ξ‖ * ‖v‖) +
          (‖fderiv ℝ (fun ξ' => Ring.inverse (G ξ')) ξ‖ * ‖v‖) * (K * M₁) := by
        gcongr; exacts [le_opNorm _ _, le_opNorm _ _]
    _ ≤ 2 * ((K * M₂ * (1 + 2 * K * M₁)) * ‖v‖) +
          ((4 * K * M₂ * (1 + 2 * K * M₁)) * ‖v‖) * (K * M₁) := by gcongr
    _ = ((4 * K * M₁ + 2) * K * M₂ * (1 + 2 * K * M₁)) * ‖v‖ := by ring

end ImplicitC2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
