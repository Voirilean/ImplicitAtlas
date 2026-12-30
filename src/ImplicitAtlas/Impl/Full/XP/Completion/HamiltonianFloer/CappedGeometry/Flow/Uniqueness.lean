import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.HamiltonianChart

/-!
# Interval uniqueness of time-dependent Hamiltonian ODE solutions

Pardon Def. 10.1.2 (arXiv:1309.2370v6, p. 101): any two solutions `u, v : ℝ → X` of
`IsFloerSolutionAt M.symp H.value` on a closed interval `[a, b]` with `u a = v a` coincide on
`[a, b]`. In particular, any two `F, G : Flow H` agree on `[0, 1]`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Local spatial Lipschitz bound for `chartHamField M H p0` on `[t0, t0 + 1] × closedBall (c p0) r`. -/
theorem chartHamField_lipschitz (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (p0 : X) (t0 : ℝ) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      Metric.closedBall (extChartAt 𝓘(ℝ, E) p0 p0) r ⊆ (extChartAt 𝓘(ℝ, E) p0).target ∧
      ∀ t ∈ Icc t0 (t0 + 1),
        ∀ y₁ ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) p0 p0) r,
        ∀ y₂ ∈ Metric.closedBall (extChartAt 𝓘(ℝ, E) p0 p0) r,
          ‖chartHamField M H p0 (t, y₁) - chartHamField M H p0 (t, y₂)‖ ≤ L * ‖y₁ - y₂‖ := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  set y0 := c p0
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hopenP : IsOpen (univ ×ˢ c.target : Set (ℝ × E)) := isOpen_univ.prod hopen
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hopen y0 (mem_extChartAt_target p0)
  let r := ρ / 2
  have hr0 : 0 < r := by positivity
  have hsub : Metric.closedBall y0 r ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρsub
  have hW : ContDiffOn ℝ ∞ (chartHamField M H p0) (univ ×ˢ c.target) :=
    contDiffOn_chartHamField M H p0
  have hfd : ContinuousOn (fderiv ℝ (chartHamField M H p0)) (univ ×ˢ c.target) :=
    hW.continuousOn_fderiv_of_isOpen hopenP (by exact_mod_cast le_top)
  have hK : IsCompact (Icc t0 (t0 + 1) ×ˢ Metric.closedBall y0 r) :=
    isCompact_Icc.prod (isCompact_closedBall y0 r)
  have hKsub : Icc t0 (t0 + 1) ×ˢ Metric.closedBall y0 r ⊆ univ ×ˢ c.target :=
    prod_mono (subset_univ _) hsub
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hfd.mono hKsub)
  set L := max C 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hinr_norm : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖((0 : ℝ), v)‖ ≤ ‖v‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
  refine ⟨r, L, hr0, hL0, hsub, ?_⟩
  intro t ht y₁ hy₁ y₂ hy₂
  have hdiff : ∀ y ∈ Metric.closedBall y0 r,
      DifferentiableAt ℝ (fun z : E => chartHamField M H p0 (t, z)) y := by
    intro y hy
    have hWd : DifferentiableAt ℝ (chartHamField M H p0) (t, y) :=
      (hW.contDiffAt (hopenP.mem_nhds ⟨mem_univ t, hsub hy⟩)).differentiableAt
        (by exact_mod_cast le_top)
    exact hWd.comp y ((differentiableAt_const t).prod differentiableAt_id)
  have hbound : ∀ y ∈ Metric.closedBall y0 r,
      ‖fderiv ℝ (fun z : E => chartHamField M H p0 (t, z)) y‖ ≤ L := by
    intro y hy
    have hWd : DifferentiableAt ℝ (chartHamField M H p0) (t, y) :=
      (hW.contDiffAt (hopenP.mem_nhds ⟨mem_univ t, hsub hy⟩)).differentiableAt
        (by exact_mod_cast le_top)
    have hinr : HasFDerivAt (fun z : E => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) y := by
      simpa using (hasFDerivAt_const t y).prod (hasFDerivAt_id y)
    have hcomp : fderiv ℝ (fun z : E => chartHamField M H p0 (t, z)) y =
        (fderiv ℝ (chartHamField M H p0) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hWd.hasFDerivAt.comp y hinr).fderiv
    rw [hcomp]
    calc
      ‖(fderiv ℝ (chartHamField M H p0) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
          ≤ ‖fderiv ℝ (chartHamField M H p0) (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (chartHamField M H p0) (t, y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr_norm (norm_nonneg _)
      _ = ‖fderiv ℝ (chartHamField M H p0) (t, y)‖ := mul_one _
      _ ≤ C := hC (t, y) ⟨ht, hy⟩
      _ ≤ L := le_max_left _ _
  exact (convex_closedBall y0 r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy₂ hy₁

/-- Local right-hand uniqueness for two Floer ODE solutions agreeing at `t0 ∈ [a, b)`. -/
theorem floerSolution_eq_local (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    {a b t0 : ℝ} {u v : ℝ → X}
    (hu : ∀ t ∈ Icc a b, AN.IsFloerSolutionAt M.symp H.value u t)
    (hv : ∀ t ∈ Icc a b, AN.IsFloerSolutionAt M.symp H.value v t)
    (ht0 : t0 ∈ Ico a b) (heq : u t0 = v t0) :
    ∃ t1 ∈ Ioc t0 b, ∀ s ∈ Icc t0 t1, u s = v s := by
  letI := M.symp.manifold
  let p0 := u t0
  let c := extChartAt 𝓘(ℝ, E) p0
  let y0 := c p0
  obtain ⟨r, L, hr0, _, _, hlip⟩ := chartHamField_lipschitz M H p0 t0
  let O : Set X := c.source ∩ c ⁻¹' Metric.ball y0 r
  have hO : O ∈ 𝓝 p0 := Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p0)
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) p0).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
  have huc : ContinuousAt u t0 := (hu t0 (Ico_subset_Icc_self ht0)).1.continuousAt
  have hvc : ContinuousAt v t0 := (hv t0 (Ico_subset_Icc_self ht0)).1.continuousAt
  have hmem : ∀ᶠ s in 𝓝 t0, u s ∈ O ∧ v s ∈ O := by
    have h1 : ∀ᶠ s in 𝓝 t0, u s ∈ O := huc.preimage_mem_nhds hO
    have h2 : ∀ᶠ s in 𝓝 t0, v s ∈ O := hvc.preimage_mem_nhds (by rwa [← heq])
    exact h1.and h2
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.mp hmem
  let δ := min (η / 2) (min 1 (b - t0))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min one_pos (sub_pos.mpr ht0.2))
  set t1 := t0 + δ with ht1_def
  have ht1_mem : t1 ∈ Ioc t0 b := by
    refine ⟨by linarith [ht1_def], ?_⟩
    have : δ ≤ b - t0 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [ht1_def]
  have hsub_ab : Icc t0 t1 ⊆ Icc a b := fun s hs =>
    ⟨ht0.1.trans hs.1, hs.2.trans ht1_mem.2⟩
  have hsub_t01 : Icc t0 t1 ⊆ Icc t0 (t0 + 1) := fun s hs => by
    have : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨hs.1, by linarith [hs.2, ht1_def]⟩
  have hO_on : ∀ s ∈ Icc t0 t1, u s ∈ O ∧ v s ∈ O := by
    intro s hs
    refine hηsub ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have h1 : δ ≤ η / 2 := min_le_left _ _
    linarith [hs.2, ht1_def]
  let y : ℝ → E := fun s => c (u s) - c (v s)
  let y' : ℝ → E := fun s =>
    chartHamField M H p0 (s, c (u s)) - chartHamField M H p0 (s, c (v s))
  have hderiv_at : ∀ s ∈ Icc t0 t1, HasDerivAt y (y' s) s := by
    intro s hs
    have hu_src : u s ∈ (chartAt E p0).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact (hO_on s hs).1.1
    have hv_src : v s ∈ (chartAt E p0).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact (hO_on s hs).2.1
    exact (hasDerivAt_chart_floerSolution M H p0 u s (hu s (hsub_ab hs)) hu_src).sub
      (hasDerivAt_chart_floerSolution M H p0 v s (hv s (hsub_ab hs)) hv_src)
  have hcont : ContinuousOn y (Icc t0 t1) :=
    fun s hs => (hderiv_at s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico t0 t1, HasDerivWithinAt y (y' s) (Ici s) s :=
    fun s hs => (hderiv_at s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have h0 : ‖y t0‖ ≤ 0 := by
    simp only [y, heq, sub_self, norm_zero, le_rfl]
  have hbound : ∀ s ∈ Ico t0 t1, ‖y' s‖ ≤ L * ‖y s‖ + 0 := by
    intro s hs
    rw [add_zero]
    have hs' := Ico_subset_Icc_self hs
    exact hlip s (hsub_t01 hs') (c (u s)) (Metric.ball_subset_closedBall (hO_on s hs').1.2)
      (c (v s)) (Metric.ball_subset_closedBall (hO_on s hs').2.2)
  refine ⟨t1, ht1_mem, fun s hs => ?_⟩
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbound s hs
  rw [gronwallBound_ε0_δ0] at hgron
  have hceq : c (u s) = c (v s) := sub_eq_zero.mp (norm_le_zero_iff.mp hgron)
  exact c.injOn (hO_on s hs).1.1 (hO_on s hs).2.1 hceq

/-- Global interval uniqueness for time-dependent Hamiltonian ODE solutions on `[a, b]`. -/
theorem floerSolution_eq_on_Icc (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → X}
    (hu : ∀ t ∈ Icc a b, AN.IsFloerSolutionAt M.symp H.value u t)
    (hv : ∀ t ∈ Icc a b, AN.IsFloerSolutionAt M.symp H.value v t)
    (h0 : u a = v a) :
    ∀ t ∈ Icc a b, u t = v t := by
  letI := M.hausdorff
  set A : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, u s = v s}
  have haA : a ∈ A := ⟨left_mem_Icc.mpr hab, fun s hs => by
    rw [le_antisymm hs.2 hs.1]; exact h0⟩
  have hAne : A.Nonempty := ⟨a, haA⟩
  have hAbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set t0 := sSup A
  have ht0_ge : a ≤ t0 := le_csSup hAbdd haA
  have ht0_le : t0 ≤ b := csSup_le hAne fun t ht => ht.1.2
  have ht0_lt_eq : ∀ s ∈ Ico a t0, u s = v s := by
    intro s hs
    obtain ⟨t', ht'A, hst'⟩ := exists_lt_of_lt_csSup hAne hs.2
    exact ht'A.2 s ⟨hs.1, hst'.le⟩
  have ht0_eq : u t0 = v t0 := by
    rcases eq_or_lt_of_le ht0_ge with heqa | hlt
    · rw [← heqa]; exact h0
    · have huc : Tendsto u (𝓝[<] t0) (𝓝 (u t0)) :=
        (hu t0 ⟨ht0_ge, ht0_le⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hvc : Tendsto v (𝓝[<] t0) (𝓝 (v t0)) :=
        (hv t0 ⟨ht0_ge, ht0_le⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : u =ᶠ[𝓝[<] t0] v :=
        Filter.eventuallyEq_of_mem (Ico_mem_nhdsLT hlt) ht0_lt_eq
      exact tendsto_nhds_unique huc (hvc.congr' hev.symm)
  have ht0_all : ∀ s ∈ Icc a t0, u s = v s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact ht0_eq
    · exact ht0_lt_eq s ⟨hs.1, hlt⟩
  have ht0_eq_b : t0 = b := by
    by_contra hne
    have hlt : t0 < b := lt_of_le_of_ne ht0_le hne
    obtain ⟨t1, ht1, hloc⟩ := floerSolution_eq_local M H hu hv ⟨ht0_ge, hlt⟩ ht0_eq
    have ht1A : t1 ∈ A := by
      refine ⟨⟨ht0_ge.trans ht1.1.le, ht1.2⟩, fun s hs => ?_⟩
      rcases le_total s t0 with hle | hge
      · exact ht0_all s ⟨hs.1, hle⟩
      · exact hloc s ⟨hge, hs.2⟩
    have hle : t1 ≤ t0 := le_csSup hAbdd ht1A
    linarith [ht1.1]
  intro t ht
  rw [← ht0_eq_b] at ht
  exact ht0_all t ht

/-- Any two flows `F, G : Flow H` coincide at every time `t ∈ [0, 1]`. -/
theorem flow_unique (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (F G : Flow H) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    F.evolution t = G.evolution t := by
  funext x
  exact floerSolution_eq_on_Icc M H zero_le_one
    (F.solves x) (G.solves x) ((F.initial x).trans (G.initial x).symm) t ht

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
end
