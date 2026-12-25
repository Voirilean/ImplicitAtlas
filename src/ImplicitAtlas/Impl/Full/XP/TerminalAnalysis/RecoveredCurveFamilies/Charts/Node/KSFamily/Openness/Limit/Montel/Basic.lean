import Mathlib

/-!
# Subsequence extraction for the Montel limit

Arzelà–Ascoli / Montel for finitely many uniformly bounded sequences of holomorphic functions on
discs, and finitely many successive extractions of subsequences.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

/-- Finitely many successive extractions of subsequences. -/
theorem gl_common {ι : Type*} [Finite ι] (P : ι → (ℕ → ℕ) → Prop)
    (hex : ∀ i φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ))
    (hst : ∀ i φ ψ, StrictMono ψ → P i φ → P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, P i φ := by
  classical
  have key : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, P i φ := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi IH =>
      obtain ⟨φ, hφ, h⟩ := IH
      obtain ⟨ψ, hψ, h'⟩ := hex i φ hφ
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h'
      · exact hst j φ ψ hψ (h j hj)
  have := Fintype.ofFinite ι
  obtain ⟨φ, hφ, h⟩ := key Finset.univ
  exact ⟨φ, hφ, fun i => h i (Finset.mem_univ i)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- Montel's theorem for finitely many uniformly bounded sequences on discs. -/
theorem gl_montel {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (G : ℕ → ι → ℂ → E)
    (hdiff : ∀ k i, DifferentiableOn ℂ (G k i) (ball (0 : ℂ) 3)) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ k i (w : ℂ), ‖w‖ ≤ 2 → ‖G k i w‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (Gt : ι → ℂ → E), StrictMono φ ∧
      (∀ i, DifferentiableOn ℂ (Gt i) (ball (0 : ℂ) (3 / 2))) ∧
      (∀ i, ContinuousOn (Gt i) (closedBall (0 : ℂ) (3 / 2))) ∧
      ∀ i, TendstoUniformlyOn (fun k w => G (φ k) i w) (Gt i) atTop (closedBall 0 (3 / 2)) := by
  classical
  letI : Fintype ι := Fintype.ofFinite _
  set K : Set ℂ := closedBall 0 (3/2) with hK
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hKball : K ⊆ ball (0 : ℂ) 3 := closedBall_subset_ball (by norm_num)
  have hlip : ∀ k i, ∀ x ∈ K, ∀ y ∈ K, ‖G k i y - G k i x‖ ≤ 2 * M * ‖y - x‖ := by
    intro k i x hx y hy
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := K) (C := 2 * M)
      (fun w hw => ?_) (fun w hw => ?_) (convex_closedBall (0 : ℂ) (3/2)) hx hy
    · exact (hdiff k i).differentiableAt (isOpen_ball.mem_nhds (hKball hw))
    · have hw' : ‖w‖ ≤ 3/2 := mem_closedBall_zero_iff.1 hw
      have hnear : ∀ z : ℂ, dist z w ≤ 1/2 → ‖z‖ ≤ 2 := by
        intro z hz
        have h1 := norm_le_insert' z w
        rw [← dist_eq_norm] at h1
        linarith
      have hsub : closedBall w (1/2) ⊆ ball (0 : ℂ) 3 := fun z hz => by
        rw [mem_ball_zero_iff]
        have := hnear z hz
        linarith
      have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1/2) (C := M)
        (f := G k i) (by norm_num) ((hdiff k i).diffContOnCl_ball hsub)
        (fun z hz => hbd k i z (hnear z (le_of_eq (mem_sphere.1 hz))))
      exact h2.trans (le_of_eq (by ring))
  have hcont : ∀ k, Continuous (fun w : K => fun i => G k i w.1) := fun k =>
    continuous_pi fun i => ((hdiff k i).continuousOn.mono hKball).restrict
  let Gk : ℕ → BoundedContinuousFunction K (ι → E) := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont k⟩
  have hGlip : ∀ k, LipschitzWith (Real.toNNReal (2 * M)) (Gk k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact hlip k i y.1 y.2 x.1 x.2
  have heq : Equicontinuous ((↑) : range Gk → K → (ι → E)) := by
    refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun t => 2 * M * t) ?_ _
      ?_).equicontinuous
    · have := (continuous_const.mul continuous_id : Continuous fun t : ℝ => 2 * M * t).tendsto 0
      simpa using this
    · rintro x y ⟨G', k, rfl⟩
      have := (hGlip k).dist_le_mul x y
      rwa [Real.coe_toNNReal _ (by positivity)] at this
  have hcomp : IsCompact (closure (range Gk)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (closedBall (0 : ι → E) M) (isCompact_closedBall _ _) (range Gk) ?_ heq
    rintro G' x ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
    intro i
    have hx : ‖(x : ℂ)‖ ≤ 3/2 := mem_closedBall_zero_iff.1 x.2
    exact hbd k i x.1 (by linarith)
  obtain ⟨G0, _, φ, hφ, htend⟩ := hcomp.tendsto_subseq
    (fun k => subset_closure (mem_range_self (f := Gk) k))
  set Gt : ι → ℂ → E := fun i w => if hw : w ∈ K then G0 ⟨w, hw⟩ i else 0 with hGt
  have hu : ∀ i, TendstoUniformlyOn (fun k w => G (φ k) i w) (Gt i) atTop K := by
    intro i
    have h0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 htend
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 h0 ε hε] with k hk w hw
    have := hk ⟨w, hw⟩
    simp only [hGt, dif_pos hw]
    exact lt_of_le_of_lt (dist_le_pi_dist (G0 ⟨w, hw⟩) (Gk (φ k) ⟨w, hw⟩) i) this
  have hGc : ∀ i, ContinuousOn (Gt i) K := by
    intro i
    rw [continuousOn_iff_continuous_restrict]
    have : K.restrict (Gt i) = fun w => G0 w i := by
      funext w
      simp only [restrict_apply, hGt, dif_pos w.2]
    rw [this]
    exact (continuous_apply i).comp G0.continuous
  have hGd : ∀ i, DifferentiableOn ℂ (Gt i) (ball (0 : ℂ) (3/2)) := fun i =>
    ((hu i).mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun k => (hdiff (φ k) i).mono (ball_subset_ball (by norm_num)))
      isOpen_ball
  exact ⟨φ, Gt, hφ, hGd, hGc, hu⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
