import Mathlib
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-!
# Quantitative Transverse Intersection via Banach Fixed Point

Given a `C¹` map `v₀ : ℂ → E` and a surjective `p : E →L[ℝ] ℝ × ℝ` with `p (v₀ 0) = 0` and
`p ∘ Dv₀(0)` surjective, any `v : ℂ → E` sufficiently `C¹`-close to `v₀` on `ball 0 R` has a
unique zero of `p ∘ v` in `closedBall 0 r₀`, with quantitative distance bound `‖z‖ ≤ C * ‖p (v 0)‖`
and preserved surjectivity of `p ∘ Dv(z)`.
-/

noncomputable section
open scoped Topology
open Set Metric Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse

/-- A surjective continuous `ℝ`-linear map `ℂ →L[ℝ] ℝ × ℝ` is a continuous linear equivalence
because both sides have real dimension `2`. -/
def surjToEquiv (L : ℂ →L[ℝ] ℝ × ℝ) (hL : Function.Surjective L) : ℂ ≃L[ℝ] ℝ × ℝ := by
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Complex.finrank_real_complex]
  have hbij : Function.Bijective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hL |> fun hinj =>
      ⟨hinj, hL⟩
  exact (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv

lemma surjToEquiv_apply (L : ℂ →L[ℝ] ℝ × ℝ) (hL : Function.Surjective L) (z : ℂ) :
    surjToEquiv L hL z = L z := rfl

/-- If `‖id - A‖ ≤ 1/2` for `A : ℂ →L[ℝ] ℂ`, then `A` is surjective. -/
lemma surjective_of_norm_id_sub_le_half (A : ℂ →L[ℝ] ℂ)
    (hA : ‖ContinuousLinearMap.id ℝ ℂ - A‖ ≤ (1 / 2 : ℝ)) : Function.Surjective A := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : ‖z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      have heq : z = (ContinuousLinearMap.id ℝ ℂ - A) z := by
        change z = z - A z
        have hz' : A z = 0 := hz
        rw [hz', sub_zero]
      calc ‖z‖ = ‖(ContinuousLinearMap.id ℝ ℂ - A) z‖ := congrArg norm heq
        _ ≤ ‖ContinuousLinearMap.id ℝ ℂ - A‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
        _ ≤ (1 / 2 : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg z)
    have h0 : ‖z‖ ≤ 0 := by linarith
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg z))
  exact (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj

/-- Quantitative stability and uniqueness of a transverse zero in `ℂ` via Banach Fixed Point. -/
theorem exists_unique_transverse_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E →L[ℝ] ℝ × ℝ) (v₀ : ℂ → E) {R : ℝ} (hR : 0 < R)
    (hv₀ : ContDiffOn ℝ 1 v₀ (ball 0 R))
    (h0 : p (v₀ 0) = 0)
    (hsurj : Function.Surjective (p.comp (fderiv ℝ v₀ 0))) :
    ∃ r₀ η C : ℝ, 0 < r₀ ∧ r₀ < R ∧ 0 < η ∧ 0 < C ∧
      ∀ v : ℂ → E, ContDiffOn ℝ 1 v (ball 0 R) →
        (∀ z ∈ ball (0 : ℂ) R, ‖v z - v₀ z‖ < η) →
        (∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ v z - fderiv ℝ v₀ z‖ < η) →
        ∃ z : ℂ, z ∈ closedBall (0 : ℂ) r₀ ∧ p (v z) = 0 ∧
          ‖z‖ ≤ C * ‖p (v 0)‖ ∧ Function.Surjective (p.comp (fderiv ℝ v z)) ∧
          ∀ w ∈ closedBall (0 : ℂ) r₀, p (v w) = 0 → w = z := by
  let L : ℂ →L[ℝ] ℝ × ℝ := p.comp (fderiv ℝ v₀ 0)
  let e : ℂ ≃L[ℝ] ℝ × ℝ := surjToEquiv L hsurj
  let eInv : (ℝ × ℝ) →L[ℝ] ℂ := e.symm.toContinuousLinearMap
  have heInv_pos : 0 < ‖eInv‖ := by
    by_contra h
    push_neg at h
    have hz : eInv = 0 := norm_le_zero_iff.mp h
    have h1 : (1 : ℂ) = 0 := by
      have := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℂ => f (e 1)) hz
      simp [eInv] at this
    exact one_ne_zero h1
  let M : ℝ := ‖eInv‖
  have hM : 0 < M := heInv_pos
  have hcont_fderiv₀ : ContinuousOn (fderiv ℝ v₀) (ball 0 R) :=
    hv₀.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hcont_g₀ : ContinuousAt (fun z => p.comp (fderiv ℝ v₀ z)) 0 := by
    have h1 : ContinuousAt (fderiv ℝ v₀) 0 :=
      hcont_fderiv₀.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    exact ((ContinuousLinearMap.compL ℝ ℂ E (ℝ × ℝ) p).continuous.continuousAt).comp h1
  have hε₁ : 0 < 1 / (4 * M) := by positivity
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_g₀ (1 / (4 * M)) hε₁
  let r₀ : ℝ := min (R / 2) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hR) (half_pos hr₁)
  have hr₀_lt_R : r₀ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁)
  let Pnorm : ℝ := ‖p‖ + 1
  have hPnorm : 0 < Pnorm := by positivity
  have hp_le_Pnorm : ‖p‖ ≤ Pnorm := le_add_of_nonneg_right zero_le_one
  let η : ℝ := min (1 / (4 * M * Pnorm)) (r₀ / (2 * M * Pnorm))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨r₀, η, 2 * M, hr₀_pos, hr₀_lt_R, hη_pos, by positivity, ?_⟩
  intro v hv hC0 hC1
  let g : ℂ → ℝ × ℝ := p ∘ v
  let T : ℂ → ℂ := fun z => z - eInv (g z)
  have hsub : closedBall (0 : ℂ) r₀ ⊆ ball (0 : ℂ) R := closedBall_subset_ball hr₀_lt_R
  have hdiff_v : ∀ z ∈ closedBall (0 : ℂ) r₀, DifferentiableAt ℝ v z := fun z hz =>
    (hv.differentiableOn le_rfl z (hsub hz)).differentiableAt
      (isOpen_ball.mem_nhds (hsub hz))
  have hderiv_T : ∀ z ∈ closedBall (0 : ℂ) r₀,
      HasFDerivAt T (ContinuousLinearMap.id ℝ ℂ - eInv.comp (p.comp (fderiv ℝ v z))) z := by
    intro z hz
    have hdv : HasFDerivAt v (fderiv ℝ v z) z := (hdiff_v z hz).hasFDerivAt
    have hdg : HasFDerivAt g (p.comp (fderiv ℝ v z)) z := p.hasFDerivAt.comp z hdv
    exact (hasFDerivAt_id z).sub (eInv.hasFDerivAt.comp z hdg)
  have hnorm_deriv_T : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ‖ContinuousLinearMap.id ℝ ℂ - eInv.comp (p.comp (fderiv ℝ v z))‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hid : ContinuousLinearMap.id ℝ ℂ = eInv.comp L := by
      ext w
      change w = e.symm (e w)
      exact (e.symm_apply_apply w).symm
    have hfac : ContinuousLinearMap.id ℝ ℂ - eInv.comp (p.comp (fderiv ℝ v z)) =
        eInv.comp (L - p.comp (fderiv ℝ v z)) := by
      rw [hid, ContinuousLinearMap.comp_sub]
    rw [hfac]
    have h1 : ‖p.comp (fderiv ℝ v₀ z) - L‖ < 1 / (4 * M) := by
      have hz₁ : dist z 0 < r₁ := by
        rw [dist_zero_right]
        exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hr₀_lt_r₁
      simpa [L, dist_eq_norm] using hball₁ hz₁
    have h2 : ‖p.comp (fderiv ℝ v z) - p.comp (fderiv ℝ v₀ z)‖ ≤ 1 / (4 * M) := by
      rw [← ContinuousLinearMap.comp_sub]
      calc ‖p.comp (fderiv ℝ v z - fderiv ℝ v₀ z)‖
          ≤ ‖p‖ * ‖fderiv ℝ v z - fderiv ℝ v₀ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Pnorm * η :=
            mul_le_mul hp_le_Pnorm (le_of_lt (hC1 z (hsub hz))) (norm_nonneg _)
              (le_of_lt hPnorm)
        _ ≤ Pnorm * (1 / (4 * M * Pnorm)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hPnorm)
        _ = 1 / (4 * M) := by field_simp; ring
    have h3 : ‖L - p.comp (fderiv ℝ v z)‖ ≤ 1 / (2 * M) := by
      calc ‖L - p.comp (fderiv ℝ v z)‖
          = ‖(L - p.comp (fderiv ℝ v₀ z)) + (p.comp (fderiv ℝ v₀ z) - p.comp (fderiv ℝ v z))‖ := by
              congr 1; abel
        _ ≤ ‖L - p.comp (fderiv ℝ v₀ z)‖ + ‖p.comp (fderiv ℝ v₀ z) - p.comp (fderiv ℝ v z)‖ :=
              norm_add_le _ _
        _ = ‖p.comp (fderiv ℝ v₀ z) - L‖ + ‖p.comp (fderiv ℝ v z) - p.comp (fderiv ℝ v₀ z)‖ := by
              rw [norm_sub_rev L (p.comp (fderiv ℝ v₀ z)),
                norm_sub_rev (p.comp (fderiv ℝ v₀ z)) (p.comp (fderiv ℝ v z))]
        _ ≤ 1 / (4 * M) + 1 / (4 * M) := add_le_add (le_of_lt h1) h2
        _ = 1 / (2 * M) := by ring
    calc ‖eInv.comp (L - p.comp (fderiv ℝ v z))‖
        ≤ M * ‖L - p.comp (fderiv ℝ v z)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left h3 (le_of_lt hM)
      _ = 1 / 2 := by field_simp; ring
  have hLip : ∀ x ∈ closedBall (0 : ℂ) r₀, ∀ y ∈ closedBall (0 : ℂ) r₀,
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hseg : ∀ z ∈ closedBall (0 : ℂ) r₀, ‖fderiv ℝ T z‖ ≤ (1 / 2 : ℝ) := fun z hz => by
      rw [(hderiv_T z hz).fderiv]
      exact hnorm_deriv_T z hz
    exact (convex_closedBall (0 : ℂ) r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hderiv_T z hz).differentiableAt) hseg hy hx
  have hT0 : ‖T 0‖ ≤ r₀ / 2 := by
    have hgv0 : p (v 0) = p (v 0 - v₀ 0) := by rw [map_sub, h0, sub_zero]
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    calc ‖T 0‖ = ‖eInv (p (v 0))‖ := by simp [T, g]
      _ ≤ M * ‖p (v 0)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = M * ‖p (v 0 - v₀ 0)‖ := by rw [hgv0]
      _ ≤ M * (‖p‖ * ‖v 0 - v₀ 0‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hM)
      _ ≤ M * (Pnorm * η) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM)
          exact mul_le_mul hp_le_Pnorm (le_of_lt (hC0 0 h0mem)) (norm_nonneg _) (le_of_lt hPnorm)
      _ ≤ M * (Pnorm * (r₀ / (2 * M * Pnorm))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hM)
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hPnorm)
      _ = r₀ / 2 := by field_simp; ring
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) r₀, T z ∈ closedBall (0 : ℂ) r₀ := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    calc ‖T z‖ = ‖(T z - T 0) + T 0‖ := by ring_nf
      _ ≤ ‖T z - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - 0‖ + r₀ / 2 :=
          add_le_add (hLip z (mem_closedBall_zero_iff.mpr hz) 0 (mem_closedBall_self (le_of_lt hr₀_pos))) hT0
      _ ≤ (1 / 2 : ℝ) * r₀ + r₀ / 2 := by
          rw [sub_zero]; linarith
      _ = r₀ := by ring
  let S_ball := closedBall (0 : ℂ) r₀
  haveI : CompleteSpace S_ball := IsClosed.completeSpace_coe Metric.isClosed_ball
  let Tsub : S_ball → S_ball := fun z => ⟨T z.1, hmaps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Tsub := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Subtype.dist_eq, dist_eq_norm, Tsub] using hLip x.1 x.2 y.1 y.2
  have hne : Nonempty S_ball := ⟨⟨0, mem_closedBall_self (le_of_lt hr₀_pos)⟩⟩
  let z_fix : S_ball := hcontr.fixedPoint Tsub
  have hfix : T z_fix.1 = z_fix.1 := congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
  have hp_zero : p (v z_fix.1) = 0 := by
    have h1 : eInv (g z_fix.1) = 0 := sub_eq_self.mp hfix
    exact e.symm.injective (by simpa [eInv, g] using h1)
  have hnorm_z : ‖z_fix.1‖ ≤ 2 * M * ‖p (v 0)‖ := by
    have h1 : ‖z_fix.1‖ ≤ (1 / 2 : ℝ) * ‖z_fix.1‖ + ‖T 0‖ := by
      calc ‖z_fix.1‖ = ‖T z_fix.1‖ := by rw [hfix]
        _ = ‖(T z_fix.1 - T 0) + T 0‖ := by ring_nf
        _ ≤ ‖T z_fix.1 - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖z_fix.1 - 0‖ + ‖T 0‖ :=
            add_le_add (hLip z_fix.1 z_fix.2 0 (mem_closedBall_self (le_of_lt hr₀_pos))) le_rfl
        _ = (1 / 2 : ℝ) * ‖z_fix.1‖ + ‖T 0‖ := by rw [sub_zero]
    have h2 : ‖T 0‖ ≤ M * ‖p (v 0)‖ := by
      simpa [T, g] using ContinuousLinearMap.le_opNorm eInv (p (v 0))
    linarith
  have hsurj_z : Function.Surjective (p.comp (fderiv ℝ v z_fix.1)) := by
    have hA : Function.Surjective (eInv.comp (p.comp (fderiv ℝ v z_fix.1))) :=
      surjective_of_norm_id_sub_le_half _ (hnorm_deriv_T z_fix.1 z_fix.2)
    intro w
    obtain ⟨u, hu⟩ := hA (e.symm w)
    exact ⟨u, e.symm.injective (by simpa [eInv] using hu)⟩
  refine ⟨z_fix.1, z_fix.2, hp_zero, hnorm_z, hsurj_z, ?_⟩
  intro w hw_ball hw_zero
  have hw_fix : Tsub ⟨w, hw_ball⟩ = ⟨w, hw_ball⟩ := by
    apply Subtype.ext
    change w - eInv (p (v w)) = w
    rw [hw_zero, map_zero, sub_zero]
  exact congrArg Subtype.val (hcontr.fixedPoint_unique hw_fix)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse
end
