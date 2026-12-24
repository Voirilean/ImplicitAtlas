import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence

/-!
# Holomorphic disc atlases

The coordinate disc atlas of the rigidification argument, together with the
holomorphy of its parametrisations and coordinates.
-/

noncomputable section
open Set Metric Complex ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A disc atlas whose parametrisations and coordinates are holomorphic. -/
structure HoloAtlas extends DiscAtlas N where
  ψ_smooth : ∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (ψ j) (ball 0 4)
  κ_smooth : ∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (κ j) (ψ j '' ball 0 4)

theorem exists_holoAtlas : Nonempty (HoloAtlas N) := by
  have h : ∀ x : N, ∃ ρ : ℝ, 0 < ρ ∧
      closedBall (chartAt ℂ x x) (4 * ρ) ⊆ (chartAt ℂ x).target := by
    intro x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt ℂ x).open_target _ (mem_chart_target ℂ x)
    exact ⟨r / 5, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose ρ hρ hsub using h
  have hρ0 : ∀ x, (ρ x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hρ x).ne'
  let P : N → ℂ → N := fun x w => (chartAt ℂ x).symm (chartAt ℂ x x + ρ x * w)
  have hmem : ∀ x, ∀ w ∈ ball (0:ℂ) 4, chartAt ℂ x x + ρ x * w ∈ (chartAt ℂ x).target := by
    intro x w hw
    apply hsub x
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ x).le, mul_comm]
    rw [mem_ball_zero_iff] at hw
    exact mul_le_mul_of_nonneg_right hw.le (hρ x).le
  have himg : ∀ x (U : Set ℂ), IsOpen U → U ⊆ ball 0 4 → IsOpen (P x '' U) := by
    intro x U hU hUs
    have e : P x '' U =
        (chartAt ℂ x).symm '' ((fun w => chartAt ℂ x x + ρ x * w) '' U) := by
      rw [image_image]
    rw [e]
    refine (chartAt ℂ x).symm.isOpen_image_of_subset_source ?_ ?_
    · have ho : IsOpenMap (fun w : ℂ => chartAt ℂ x x + ρ x * w) :=
        (isOpenMap_add_left _).comp (Homeomorph.mulLeft₀ _ (hρ0 x)).isOpenMap
      exact ho U hU
    · rintro z ⟨w, hw, rfl⟩
      exact hmem x w (hUs hw)
  have hx : ∀ x, x ∈ P x '' ball 0 1 := fun x =>
    ⟨0, mem_ball_self one_pos, by simp [P, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => P x '' ball 0 1)
    (fun x => himg x _ isOpen_ball (ball_subset_ball (by norm_num)))
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨{
    J := t
    ψ := fun j => P j.1
    κ := fun j y => (chartAt ℂ j.1 y - chartAt ℂ j.1 j.1) / ρ j.1
    κψ := fun j w hw => ?_
    cont := fun j => ?_
    openImage := fun j => himg j.1
    holo := fun f hf i j w hw hfw => ?_
    cover := fun x => ?_
    ψ_smooth := fun j => ?_
    κ_smooth := fun j => ?_ }⟩
  · simp only [P]
    rw [(chartAt ℂ j.1).right_inv (hmem _ w hw), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (hρ0 _)]
  · exact (chartAt ℂ j.1).continuousOn_symm.comp (Continuous.continuousOn (by fun_prop))
      (fun w hw => hmem _ w hw)
  · have hsrc : P i.1 w ∈ (chartAt ℂ i.1).source := (chartAt ℂ i.1).map_target (hmem _ w hw)
    have htgt : f (P i.1 w) ∈ (chartAt ℂ j.1).source := by
      obtain ⟨z, hz, e⟩ := hfw
      rw [← e]
      exact (chartAt ℂ j.1).map_target (hmem _ z hz)
    have h2 := ((contMDiffAt_iff_of_mem_source (x := i.1) (y := j.1) hsrc htgt).mp
      (hf (P i.1 w))).2
    simp only [mfld_simps] at h2
    rw [contDiffWithinAt_univ, (chartAt ℂ i.1).right_inv (hmem _ w hw)] at h2
    have h3 : DifferentiableAt ℂ (chartAt ℂ j.1 ∘ f ∘ (chartAt ℂ i.1).symm)
        (chartAt ℂ i.1 i.1 + ρ i.1 * w) := h2.differentiableAt le_top
    exact ((h3.comp w ((differentiableAt_const _).add
      (differentiableAt_id.const_mul _))).sub_const _).div_const _
  · obtain ⟨y, hy, w, hw, e⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨y, hy⟩, w, hw, e⟩
  · have ha : ContDiff ℂ ω (fun w : ℂ => chartAt ℂ j.1 j.1 + (ρ j.1 : ℂ) * w) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := j.1)).comp
      ha.contMDiff.contMDiffOn (fun w hw => hmem _ w hw)
  · have ha : ContDiff ℂ ω (fun z : ℂ => (z - chartAt ℂ j.1 j.1) / (ρ j.1 : ℂ)) :=
      (contDiff_id.sub contDiff_const).div_const _
    refine ha.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := j.1)).mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (chartAt ℂ j.1).map_target (hmem _ w hw)

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
