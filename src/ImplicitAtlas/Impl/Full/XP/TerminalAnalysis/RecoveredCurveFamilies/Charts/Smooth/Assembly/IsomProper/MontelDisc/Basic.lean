import Mathlib

/-!
# Montel's theorem on a disc

A uniformly bounded sequence of holomorphic functions on a disc has a subsequence converging
locally uniformly to a holomorphic limit (Montel 1912; used for Deligne–Mumford 1969, §1,
Theorem (1.11)).  The proof combines compactness of a countable product (pointwise limits on a
dense sequence) with the equi-Lipschitz bound given by the Cauchy estimate.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc

open scoped Topology
open Filter Metric Set

/-- Montel's theorem for a uniformly bounded sequence of holomorphic functions on a disc. -/
theorem montel_ball :
    ∀ (x₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M → ∀ f : ℕ → ℂ → ℂ,
      (∀ k, DifferentiableOn ℂ (f k) (ball x₀ R)) →
      (∀ k, ∀ z ∈ ball x₀ R, ‖f k z‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (A : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ A (ball x₀ R) ∧
        TendstoLocallyUniformlyOn (fun k => f (φ k)) A atTop (ball x₀ R) := by
  intro x₀ R M hR hM f hf hfM
  classical
  have : Nonempty (ball x₀ R) := ⟨⟨x₀, mem_ball_self hR⟩⟩
  let u : ℕ → ball x₀ R := TopologicalSpace.denseSeq (ball x₀ R)
  let v : ℕ → ℕ → ℂ := fun k n => f k (u n)
  have hv : ∀ k, v k ∈ Set.pi univ (fun _ : ℕ => closedBall (0 : ℂ) M) := by
    intro k n _
    rw [mem_closedBall_zero_iff]
    exact hfM k _ (u n).2
  obtain ⟨w, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) M).tendsto_subseq hv
  have hloc : ∀ x ∈ ball x₀ R, ∃ δ > 0, ball x δ ⊆ ball x₀ R ∧
      UniformCauchySeqOn (fun k => f (φ k)) atTop (ball x δ) := by
    intro x hx
    have hxR : dist x x₀ < R := hx
    set δ := (R - dist x x₀) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hsub : closedBall x (3 * δ) ⊆ ball x₀ R := by
      refine closedBall_subset_ball' ?_
      rw [hδ]; linarith
    have h23 : ball x (2 * δ) ⊆ closedBall x (3 * δ) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hlip : ∀ k, ∀ y ∈ ball x (2 * δ), ∀ z ∈ ball x (2 * δ),
        ‖f k z - f k y‖ ≤ M / δ * ‖z - y‖ := by
      intro k y hy z hz
      have hin : ∀ q ∈ ball x (2 * δ), closedBall q δ ⊆ closedBall x (3 * δ) := by
        intro q hq
        refine closedBall_subset_closedBall' ?_
        rw [mem_ball] at hq
        linarith
      have hd : ∀ q ∈ ball x (2 * δ), DifferentiableAt ℂ (f k) q := fun q hq =>
        (hf k).differentiableAt (isOpen_ball.mem_nhds (hsub (h23 hq)))
      refine (convex_ball x (2 * δ)).norm_image_sub_le_of_norm_deriv_le hd (fun q hq => ?_) hy hz
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0
        ((hf k).diffContOnCl_ball ((hin q hq).trans hsub))
        fun z' hz' => hfM k z' (hsub (hin q hq (sphere_subset_closedBall hz')))
    have hballU : ball x δ ⊆ ball x₀ R :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
    refine ⟨δ, hδ0, hballU, ?_⟩
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set L := M / δ + 1 with hL
    have hLpos : 0 < L := by positivity
    set η := min δ (ε / (4 * L)) with hη
    have hη0 : 0 < η := lt_min hδ0 (by positivity)
    have hcover : closedBall x δ ⊆
        ⋃ n : {n : ℕ // (u n : ℂ) ∈ ball x (2 * δ)}, ball (u n.1 : ℂ) η := by
      intro z hz
      rw [mem_closedBall] at hz
      have hzU : z ∈ ball x₀ R :=
        hsub (mem_closedBall.2 (hz.trans (by linarith)))
      obtain ⟨n, hn⟩ :=
        (TopologicalSpace.denseRange_denseSeq (ball x₀ R)).exists_dist_lt ⟨z, hzU⟩ hη0
      have hn' : dist z (u n : ℂ) < η := hn
      have hmem : (u n : ℂ) ∈ ball x (2 * δ) := by
        rw [mem_ball]
        have h1 := dist_triangle (u n : ℂ) z x
        rw [dist_comm (u n : ℂ) z] at h1
        have h2 : η ≤ δ := min_le_left _ _
        linarith
      exact mem_iUnion.2 ⟨⟨n, hmem⟩, hn'⟩
    obtain ⟨F, hF⟩ := (isCompact_closedBall x δ).elim_finite_subcover
      (fun n : {n : ℕ // (u n : ℂ) ∈ ball x (2 * δ)} => ball (u n.1 : ℂ) η)
      (fun _ => isOpen_ball) hcover
    have hpt : ∀ᶠ k in atTop, ∀ n ∈ F, dist (f (φ k) (u n.1)) (w n.1) < ε / 4 := by
      rw [Finset.eventually_all]
      intro n _
      have h1 : Tendsto (fun k => f (φ k) (u n.1)) atTop (𝓝 (w n.1)) :=
        (tendsto_pi_nhds.1 hlim) n.1
      exact Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hpt
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    obtain ⟨i, hiF, hi⟩ := mem_iUnion₂.1 (hF (ball_subset_closedBall hz))
    have hzball : z ∈ ball x (2 * δ) := ball_subset_ball (by linarith) hz
    have key : ∀ q, N ≤ q → dist (f (φ q) z) (w i.1) < ε / 2 := by
      intro q hq
      have h1 := hlip (φ q) (u i.1) i.2 z hzball
      have h2 := hN q hq i hiF
      have h3 : M / δ * ‖z - (u i.1 : ℂ)‖ ≤ ε / 4 := by
        have h4 : ‖z - (u i.1 : ℂ)‖ ≤ ε / (4 * L) := by
          rw [← dist_eq_norm]
          exact (le_of_lt hi).trans (min_le_right _ _)
        calc M / δ * ‖z - (u i.1 : ℂ)‖ ≤ L * (ε / (4 * L)) :=
              mul_le_mul (by linarith) h4 (norm_nonneg _) hLpos.le
          _ = ε / 4 := by rw [← div_div, mul_div_cancel₀ _ hLpos.ne']
      have h5 : dist (f (φ q) z) (f (φ q) (u i.1)) ≤ ε / 4 := by
        rw [dist_eq_norm]; exact h1.trans h3
      have h6 := dist_triangle (f (φ q) z) (f (φ q) (u i.1)) (w i.1)
      linarith
    have h7 := dist_triangle_right (f (φ m) z) (f (φ n) z) (w i.1)
    have h8 := key m hm
    have h9 := key n hn
    linarith
  have hcauchy : ∀ x ∈ ball x₀ R, ∃ y, Tendsto (fun k => f (φ k) x) atTop (𝓝 y) := by
    intro x hx
    obtain ⟨δ, hδ, -, hu⟩ := hloc x hx
    exact cauchySeq_tendsto_of_complete (hu.cauchy_map (mem_ball_self hδ))
  choose! A hA using hcauchy
  have hLU : TendstoLocallyUniformlyOn (fun k => f (φ k)) A atTop (ball x₀ R) := by
    intro V hV x hx
    obtain ⟨δ, hδ, hsubU, hu⟩ := hloc x hx
    have hu' := hu.tendstoUniformlyOn_of_tendsto fun y hy => hA y (hsubU hy)
    exact ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), hu' V hV⟩
  exact ⟨φ, A, hφ, hLU.differentiableOn (Eventually.of_forall fun k => hf (φ k)) isOpen_ball, hLU⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc

end
