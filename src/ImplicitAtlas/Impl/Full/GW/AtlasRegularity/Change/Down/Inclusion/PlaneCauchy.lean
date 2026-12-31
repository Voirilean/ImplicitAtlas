import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
Uniform Cauchy convergence of iterated derivatives implies `ContDiffOn` on open plane sets.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Filter Metric Set
open scoped Topology
open ImplicitAtlas.Full.EL

private theorem exists_tendstoUniformlyOn_of_cauchy {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {V : Set PlaneCoord} {g : ℕ → PlaneCoord → E}
    (hC : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ V, ‖g m x - g n x‖ < ε) :
    ∃ g₀ : PlaneCoord → E, TendstoUniformlyOn g g₀ atTop V := by
  have hpt : ∀ x : PlaneCoord, ∃ y : E, x ∈ V → Tendsto (fun n => g n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ V
    · have hc : CauchySeq (fun n => g n x) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hC ε hε
        exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn x hx⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose g₀ hg₀ using hpt
  refine ⟨g₀, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hC (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn x hx => ?_⟩
  have hle : ‖g₀ x - g n x‖ ≤ ε / 2 := by
    have ht : Tendsto (fun m => ‖g m x - g n x‖) atTop (𝓝 ‖g₀ x - g n x‖) :=
      ((hg₀ x hx).sub tendsto_const_nhds).norm
    refine le_of_tendsto ht (Filter.eventually_atTop.2 ⟨N, fun m hm => (hN m hm n hn x hx).le⟩)
  rw [dist_eq_norm]
  linarith

private theorem hasFDerivAt_of_tendstoUniformlyOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : Set PlaneCoord} (hV : IsOpen V)
    {u : ℕ → PlaneCoord → F} {u' : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] F)}
    {f : PlaneCoord → F} {f' : PlaneCoord → (PlaneCoord →L[ℝ] F)}
    (hderiv : ∀ n, ∀ y ∈ V, HasFDerivAt (u n) (u' n y) y)
    (hu : ∀ y ∈ V, Tendsto (fun n => u n y) atTop (𝓝 (f y)))
    (hu' : TendstoUniformlyOn u' f' atTop V)
    (hf' : ContinuousOn f' V) :
    ∀ x ∈ V, HasFDerivAt f (f' x) x := by
  intro x hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 hu' (c / 2) (half_pos hc))
  have hcont : ContinuousAt f' x := hf'.continuousAt (hV.mem_nhds hx)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont (c / 2) (half_pos hc)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) hδ] with h hh
  have hxh : x + h ∈ ball x δ := by simpa [mem_ball, dist_eq_norm] using hh
  have hxhV : x + h ∈ V := hball₁ (ball_subset_ball (min_le_left _ _) hxh)
  have hle : ∀ n ≥ N, ‖u n (x + h) - u n x - f' x h‖ ≤ c * ‖h‖ := by
    intro n hn
    let g : PlaneCoord → F := fun z => u n z - f' x (z - x)
    have hgderiv : ∀ z ∈ ball x δ, HasFDerivWithinAt g (u' n z - f' x) (ball x δ) z := by
      intro z hz
      have hzV : z ∈ V := hball₁ (ball_subset_ball (min_le_left _ _) hz)
      have h1 : HasFDerivAt (fun z => f' x (z - x)) (f' x) z := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          (f' x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
      exact ((hderiv n z hzV).sub h1).hasFDerivWithinAt
    have hgnorm : ∀ z ∈ ball x δ, ‖u' n z - f' x‖ ≤ c := by
      intro z hz
      have hzV : z ∈ V := hball₁ (ball_subset_ball (min_le_left _ _) hz)
      have h1 : ‖u' n z - f' z‖ < c / 2 := by
        rw [← dist_eq_norm, dist_comm]; exact hN n hn z hzV
      have h2 : ‖f' z - f' x‖ < c / 2 := by
        rw [← dist_eq_norm]
        exact hball₂ (ball_subset_ball (min_le_right _ _) hz)
      calc ‖u' n z - f' x‖ = ‖(u' n z - f' z) + (f' z - f' x)‖ := by abel_nf
        _ ≤ ‖u' n z - f' z‖ + ‖f' z - f' x‖ := norm_add_le _ _
        _ ≤ c := by linarith
    have hmvi := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hgderiv hgnorm
      (convex_ball x δ) (mem_ball_self hδ) hxh
    have heq : g (x + h) - g x = u n (x + h) - u n x - f' x h := by
      simp only [g, add_sub_cancel_left, sub_self, map_zero, sub_zero]
      abel
    rw [heq, add_sub_cancel_left] at hmvi
    exact hmvi
  have ht : Tendsto (fun n => ‖u n (x + h) - u n x - f' x h‖) atTop
      (𝓝 ‖f (x + h) - f x - f' x h‖) :=
    (((hu (x + h) hxhV).sub (hu x hx)).sub tendsto_const_nhds).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨N, hle⟩)

theorem contDiffOn_of_uniform_cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {V : Set PlaneCoord} (hV : IsOpen V) :
    ∀ (k : ℕ) (u : ℕ → PlaneCoord → F) (f : PlaneCoord → F),
      (∀ n, ContDiffOn ℝ k (u n) V) →
      (∀ y ∈ V, Tendsto (fun n => u n y) atTop (𝓝 (f y))) →
      (∀ j ≤ k, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ V,
        ‖iteratedFDeriv ℝ j (u m) x - iteratedFDeriv ℝ j (u n) x‖ < ε) →
      ContDiffOn ℝ k f V
  | 0, u, f, hu_cd, hu_pt, hC => by
      have hC0 : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ V, ‖u m x - u n x‖ < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hC 0 le_rfl ε hε
        refine ⟨N, fun m hm n hn x hx => ?_⟩
        have h1 := hN m hm n hn x hx
        have heq : ‖iteratedFDeriv ℝ 0 (u m) x - iteratedFDeriv ℝ 0 (u n) x‖ = ‖u m x - u n x‖ := by
          let e := continuousMultilinearCurryFin0 ℝ PlaneCoord F
          have hsub : e (iteratedFDeriv ℝ 0 (u m) x - iteratedFDeriv ℝ 0 (u n) x) =
              u m x - u n x := by
            simp [e, map_sub]
          rw [← hsub, e.norm_map]
        rwa [heq] at h1
      obtain ⟨f₀, hf₀⟩ := exists_tendstoUniformlyOn_of_cauchy hC0
      have hfeq : EqOn f f₀ V := fun y hy =>
        tendsto_nhds_unique (hu_pt y hy) (hf₀.tendsto_at hy)
      have hfc : ContinuousOn f V :=
        (hf₀.continuousOn (Filter.Eventually.of_forall fun n => (hu_cd n).continuousOn)).congr hfeq
      exact contDiffOn_zero.2 hfc
  | k + 1, u, f, hu_cd, hu_pt, hC => by
      let u' : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] F) := fun n => fderiv ℝ (u n)
      have hC' : ∀ j ≤ k, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ V,
          ‖iteratedFDeriv ℝ j (u' m) x - iteratedFDeriv ℝ j (u' n) x‖ < ε := by
        intro j hj ε hε
        obtain ⟨N, hN⟩ := hC (j + 1) (Nat.succ_le_succ hj) ε hε
        refine ⟨N, fun m hm n hn x hx => ?_⟩
        have h1 := hN m hm n hn x hx
        have heq : ‖iteratedFDeriv ℝ (j + 1) (u m) x - iteratedFDeriv ℝ (j + 1) (u n) x‖ =
            ‖iteratedFDeriv ℝ j (u' m) x - iteratedFDeriv ℝ j (u' n) x‖ := by
          let e := (continuousMultilinearCurryRightEquiv' ℝ j PlaneCoord F).symm
          rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
          change ‖e (iteratedFDeriv ℝ j (u' m) x) - e (iteratedFDeriv ℝ j (u' n) x)‖ = _
          rw [← e.map_sub, e.norm_map]
        rwa [heq] at h1
      have hC'0 : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ V, ‖u' m x - u' n x‖ < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hC' 0 (Nat.zero_le k) ε hε
        refine ⟨N, fun m hm n hn x hx => ?_⟩
        have h1 := hN m hm n hn x hx
        have heq : ‖iteratedFDeriv ℝ 0 (u' m) x - iteratedFDeriv ℝ 0 (u' n) x‖ =
            ‖u' m x - u' n x‖ := by
          let e := continuousMultilinearCurryFin0 ℝ PlaneCoord (PlaneCoord →L[ℝ] F)
          have hsub : e (iteratedFDeriv ℝ 0 (u' m) x - iteratedFDeriv ℝ 0 (u' n) x) =
              u' m x - u' n x := by
            simp [e, map_sub]
          rw [← hsub, e.norm_map]
        rwa [heq] at h1
      obtain ⟨f', hf'unif⟩ := exists_tendstoUniformlyOn_of_cauchy hC'0
      have hu'_cd : ∀ n, ContDiffOn ℝ k (u' n) V := fun n =>
        (hu_cd n).fderiv_of_isOpen hV le_rfl
      have hf'_cont : ContinuousOn f' V :=
        hf'unif.continuousOn (Filter.Eventually.of_forall fun n => (hu'_cd n).continuousOn)
      have hu_deriv : ∀ n, ∀ y ∈ V, HasFDerivAt (u n) (u' n y) y := by
        intro n y hy
        have hd : DifferentiableAt ℝ (u n) y :=
          ((hu_cd n).differentiableOn (by exact_mod_cast Nat.succ_pos k) y hy).differentiableAt
            (hV.mem_nhds hy)
        exact hd.hasFDerivAt
      have hf_deriv : ∀ x ∈ V, HasFDerivAt f (f' x) x :=
        hasFDerivAt_of_tendstoUniformlyOn hV hu_deriv hu_pt hf'unif hf'_cont
      have hf'_cd : ContDiffOn ℝ k f' V :=
        contDiffOn_of_uniform_cauchy hV k u' f' hu'_cd (fun y hy => hf'unif.tendsto_at hy) hC'
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hV.uniqueDiffOn]
      refine ⟨fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      exact hf'_cd.congr fun x hx =>
        (hf_deriv x hx).hasFDerivWithinAt.fderivWithin (hV.uniqueDiffWithinAt hx)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
