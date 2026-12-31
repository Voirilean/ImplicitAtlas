import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic

/-!
# Euclidean puncture regularity bootstrap

Rescales a continuous map `u : ℂ → V` on `ball 0 ρ'` that is smooth and solves the local
`A`-holomorphic equation on `ball 0 ρ' \ {0}` with derivative bound `‖Du(w)‖ ≤ K ‖w‖^(δ-1)`
(`δ > 0`), applying `PunctureRegularityC1` and `C1SolutionSmooth` to obtain `ContDiffAt ℝ ∞ u 0`
and the equation at `0`.
-/
noncomputable section
open scoped ContDiff Topology
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

private lemma fderiv_comp_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ → E} {c : ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u (c • z)) :
    fderiv ℝ (fun w : ℂ => u (c • w)) z = c • fderiv ℝ u (c • z) := by
  have h := (hu.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c)).fderiv
  simpa [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using h

set_option maxHeartbeats 800000

theorem node_puncture_bootstrap (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V → V →L[ℝ] V) (U : Set V)
    (hU_open : IsOpen U) (hA_sm : ContDiffOn ℝ ∞ A U)
    (hA_sq : ∀ y ∈ U, ∀ v : V, A y (A y v) = -v)
    {ρ' K δ : ℝ} (hρ'_pos : 0 < ρ') (hδ_pos : 0 < δ) {u : ℂ → V}
    (hu_cont : ContinuousOn u (ball 0 ρ')) (hu_maps : MapsTo u (ball 0 ρ') U)
    (hu_sm_punct : ContDiffOn ℝ ∞ u (ball 0 ρ' \ {0}))
    (hu_eq_punct : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0},
      fderiv ℝ u w' Complex.I = A (u w') (fderiv ℝ u w' 1))
    (hu_deriv : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0}, ‖fderiv ℝ u w'‖ ≤ K * ‖w'‖ ^ (δ - 1)) :
    ContDiffAt ℝ ∞ u 0 ∧ fderiv ℝ u 0 Complex.I = A (u 0) (fderiv ℝ u 0 1) := by
  let v₁ : ℂ → V := fun z => u (ρ' • z)
  have hsmul_ball : ∀ z ∈ ball (0 : ℂ) 1, ρ' • z ∈ ball (0 : ℂ) ρ' := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hρ'_pos.le]; nlinarith
  have hsmul_punct : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ρ' • z ∈ ball (0 : ℂ) ρ' \ {0} := fun z hz =>
    ⟨hsmul_ball z hz.1, smul_ne_zero hρ'_pos.ne' hz.2⟩
  have hv₁_cont : ContinuousOn v₁ (ball 0 1) :=
    hu_cont.comp (continuous_const.smul continuous_id).continuousOn hsmul_ball
  have hv₁_maps : MapsTo v₁ (ball 0 1) U := fun z hz => hu_maps (hsmul_ball z hz)
  have hv₁_sm : ContDiffOn ℝ ∞ v₁ (ball 0 1 \ {0}) :=
    hu_sm_punct.comp (contDiffOn_const.smul contDiffOn_id) hsmul_punct
  have hv₁_fd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ v₁ z = ρ' • fderiv ℝ u (ρ' • z) := fun z hz =>
    fderiv_comp_const_smul ((hu_sm_punct.contDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsmul_punct z hz))).differentiableAt (by simp))
  have hv₁_eq : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      fderiv ℝ v₁ z Complex.I = A (v₁ z) (fderiv ℝ v₁ z 1) := fun z hz => by
    rw [hv₁_fd z hz, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      map_smul, hu_eq_punct _ (hsmul_punct z hz)]
  have hv₁_bd : ∃ C₁ β : ℝ, 0 < β ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ v₁ z‖ ≤ C₁ * ‖z‖ ^ (β - 1) := by
    refine ⟨K * ρ' ^ δ, δ, hδ_pos, fun z hz => ?_⟩
    have hsm : ‖fderiv ℝ v₁ z‖ = ρ' * ‖fderiv ℝ u (ρ' • z)‖ := by
      rw [hv₁_fd z hz]
      simpa [Real.norm_of_nonneg hρ'_pos.le] using norm_smul ρ' (fderiv ℝ u (ρ' • z))
    rw [hsm]
    have h := hu_deriv _ (hsmul_punct z hz)
    rw [norm_smul, Real.norm_of_nonneg hρ'_pos.le, Real.mul_rpow hρ'_pos.le (norm_nonneg z)] at h
    calc ρ' * ‖fderiv ℝ u (ρ' • z)‖
        ≤ ρ' * (K * (ρ' ^ (δ - 1) * ‖z‖ ^ (δ - 1))) := mul_le_mul_of_nonneg_left h hρ'_pos.le
      _ = K * (ρ' * ρ' ^ (δ - 1)) * ‖z‖ ^ (δ - 1) := by ring
      _ = K * ρ' ^ δ * ‖z‖ ^ (δ - 1) := by
          rw [← Real.rpow_one_add' hρ'_pos.le (by linarith : (1 : ℝ) + (δ - 1) ≠ 0)]; ring_nf
  obtain ⟨r₁, hr₁_pos, hv₁_c1⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Basic.proved
      V A U hU_open hA_sm hA_sq v₁ hv₁_cont hv₁_maps hv₁_sm hv₁_eq hv₁_bd
  let r₁' : ℝ := min r₁ 1
  have hr₁'_pos : 0 < r₁' := lt_min hr₁_pos zero_lt_one
  have hv₁_c1' : ContDiffOn ℝ 1 v₁ (ball 0 r₁') := hv₁_c1.mono (ball_subset_ball (min_le_left _ _))
  have hv₁_eq_all : ∀ z ∈ ball (0 : ℂ) r₁',
      fderiv ℝ v₁ z Complex.I = A (v₁ z) (fderiv ℝ v₁ z 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hfd_c : ContinuousAt (fderiv ℝ v₁) 0 :=
        (hv₁_c1'.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self hr₁'_pos))
      have hL : ContinuousAt (fun z => fderiv ℝ v₁ z Complex.I) 0 :=
        (ContinuousLinearMap.apply ℝ V Complex.I).continuous.continuousAt.comp hfd_c
      have hR : ContinuousAt (fun z => A (v₁ z) (fderiv ℝ v₁ z 1)) 0 := by
        have hA_c : ContinuousAt (fun z => A (v₁ z)) 0 :=
          (hA_sm.continuousOn.continuousAt (hU_open.mem_nhds (hv₁_maps (mem_ball_self zero_lt_one)))).comp
            (hv₁_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
        exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.continuousAt.comp
          (hA_c.prod ((ContinuousLinearMap.apply ℝ V (1 : ℂ)).continuous.continuousAt.comp hfd_c))
      have hev : (fun z => fderiv ℝ v₁ z Complex.I) =ᶠ[𝓝[≠] (0 : ℂ)]
          (fun z => A (v₁ z) (fderiv ℝ v₁ z 1)) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₁'_pos)),
          self_mem_nhdsWithin] with z hz hz0
        exact hv₁_eq z ⟨ball_subset_ball (min_le_right _ _) hz, hz0⟩
      exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
        ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hv₁_eq z ⟨ball_subset_ball (min_le_right _ _) hz, hz0⟩
  let v₂ : ℂ → V := fun z => v₁ (r₁' • z)
  have hr₁'_ball : ∀ z ∈ ball (0 : ℂ) 1, r₁' • z ∈ ball (0 : ℂ) r₁' := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hr₁'_pos.le]; nlinarith
  have hv₂_maps : MapsTo v₂ (ball 0 1) U := fun z hz =>
    hv₁_maps (ball_subset_ball (min_le_right _ _) (hr₁'_ball z hz))
  have hv₂_c1 : ContDiffOn ℝ 1 v₂ (ball 0 1) :=
    hv₁_c1'.comp (contDiffOn_const.smul contDiffOn_id) hr₁'_ball
  have hv₂_eq : ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ v₂ z Complex.I = A (v₂ z) (fderiv ℝ v₂ z 1) := fun z hz => by
    have hd : DifferentiableAt ℝ v₁ (r₁' • z) :=
      (hv₁_c1'.contDiffAt (isOpen_ball.mem_nhds (hr₁'_ball z hz))).differentiableAt (by simp)
    rw [fderiv_comp_const_smul hd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      map_smul, hv₁_eq_all _ (hr₁'_ball z hz)]
  obtain ⟨r₂, hr₂_pos, hv₂_sm⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic.proved
      V A U hU_open hA_sm hA_sq v₂ hv₂_maps hv₂_c1 hv₂_eq
  have hu_cd0 : ContDiffAt ℝ ∞ u 0 := by
    have hEq : u = fun w' => v₂ ((ρ' * r₁')⁻¹ • w') := by
      funext w'; dsimp only [v₂, v₁]
      rw [smul_smul, smul_smul, mul_inv_cancel₀ (mul_pos hρ'_pos hr₁'_pos).ne', one_smul]
    rw [hEq]
    exact (hv₂_sm.contDiffAt (isOpen_ball.mem_nhds (by simpa using hr₂_pos))).comp 0
      (contDiffAt_const.smul contDiffAt_id)
  refine ⟨hu_cd0, ?_⟩
  have h := hv₁_eq_all 0 (mem_ball_self hr₁'_pos)
  have hfd0 : fderiv ℝ v₁ 0 = ρ' • fderiv ℝ u 0 := by
    simpa using fderiv_comp_const_smul (c := ρ') (z := (0 : ℂ))
      (by simpa using hu_cd0.differentiableAt (by simp))
  rw [hfd0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul] at h
  exact smul_right_injective V hρ'_pos.ne' (by simpa [v₁] using h)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
