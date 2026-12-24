import Mathlib

/-!
Montel's theorem for bounded holomorphic functions on the annuli of the neck `x y = t`.

It is obtained from compactness of a countable product (pointwise limits on a dense sequence) and
the equi-Lipschitz bound given by the Cauchy estimate.
-/

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.Deformation.SchifferNeck

open scoped Topology Real
open Filter Metric Set

/-- The annulus of the neck with parameter `t`. -/
def neckAnnulus (r : ℝ) (t : ℂ) : Set ℂ := {x | ‖t‖ / r < ‖x‖ ∧ ‖x‖ < r}

theorem isOpen_neckAnnulus (r : ℝ) (t : ℂ) : IsOpen (neckAnnulus r t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Montel's theorem for bounded holomorphic functions on annuli exhausting the punctured disc,
followed by removal of the singularity at the centre. -/
theorem montel_annuli (r M : ℝ) (hr : 0 < r) (t : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0))
    (a : ℕ → ℂ → ℂ) (ha : ∀ k, DifferentiableOn ℂ (a k) (neckAnnulus r (t k)))
    (haM : ∀ k, ∀ x ∈ neckAnnulus r (t k), ‖a k x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun k => a (φ k)) A atTop (ball 0 r \ {0}) := by
  classical
  set U : Set ℂ := ball 0 r \ {0} with hU
  have hne : Nonempty U := by
    refine ⟨⟨((r / 2 : ℝ) : ℂ), ?_, ?_⟩⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  let u : ℕ → U := TopologicalSpace.denseSeq U
  set M' := max M 0 with hMdef
  have hM' : 0 ≤ M' := le_max_right _ _
  let v : ℕ → ℕ → ℂ := fun k n =>
    if (u n : ℂ) ∈ neckAnnulus r (t k) then a k (u n) else 0
  have hv : ∀ k, v k ∈ Set.pi univ (fun _ : ℕ => closedBall (0 : ℂ) M') := by
    intro k n _
    rw [mem_closedBall_zero_iff]
    dsimp only [v]
    split_ifs with h
    · exact (haM k _ h).trans (le_max_left _ _)
    · simpa using hM'
  obtain ⟨w, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) M').tendsto_subseq hv
  have hloc : ∀ x₀ ∈ U, ∃ δ > 0, ball x₀ δ ⊆ U ∧
      (∀ᶠ k in atTop, DifferentiableOn ℂ (a (φ k)) (ball x₀ δ) ∧
        ∀ x ∈ ball x₀ δ, ‖a (φ k) x‖ ≤ M') ∧
      UniformCauchySeqOn (fun k => a (φ k)) atTop (ball x₀ δ) := by
    intro x₀ hx₀
    have hx0r : ‖x₀‖ < r := mem_ball_zero_iff.1 hx₀.1
    have hx0pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀.2
    set δ := min ‖x₀‖ (r - ‖x₀‖) / 4 with hδ
    have hδ0 : 0 < δ := by
      have : 0 < min ‖x₀‖ (r - ‖x₀‖) := lt_min hx0pos (by linarith)
      positivity
    have h4a : 4 * δ ≤ ‖x₀‖ := by
      have := min_le_left ‖x₀‖ (r - ‖x₀‖)
      rw [hδ]; linarith
    have h4b : 4 * δ ≤ r - ‖x₀‖ := by
      have := min_le_right ‖x₀‖ (r - ‖x₀‖)
      rw [hδ]; linarith
    have hsmallk : ∀ᶠ k in atTop, ‖t (φ k)‖ / r < δ := by
      have h1 := ((ht.comp hφ.tendsto_atTop).norm).div_const r
      rw [norm_zero, zero_div] at h1
      exact h1.eventually_lt_const hδ0
    have hsub : ∀ k, ‖t (φ k)‖ / r < δ → closedBall x₀ (3 * δ) ⊆ neckAnnulus r (t (φ k)) := by
      intro k hk z hz
      rw [mem_closedBall_iff_norm] at hz
      have h1 : ‖x₀‖ - ‖z‖ ≤ ‖z - x₀‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2 : ‖z‖ - ‖x₀‖ ≤ ‖z - x₀‖ := norm_sub_norm_le _ _
      exact ⟨by linarith, by linarith⟩
    have h23 : ball x₀ (2 * δ) ⊆ closedBall x₀ (3 * δ) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have h13 : ball x₀ δ ⊆ closedBall x₀ (3 * δ) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hbd : ∀ k, ‖t (φ k)‖ / r < δ → ∀ x ∈ closedBall x₀ (3 * δ), ‖a (φ k) x‖ ≤ M' :=
      fun k hk x hx => (haM _ x (hsub k hk hx)).trans (le_max_left _ _)
    have hlip : ∀ k, ‖t (φ k)‖ / r < δ → ∀ y ∈ ball x₀ (2 * δ), ∀ z ∈ ball x₀ (2 * δ),
        ‖a (φ k) z - a (φ k) y‖ ≤ M' / δ * ‖z - y‖ := by
      intro k hk y hy z hz
      have hin : ∀ q ∈ ball x₀ (2 * δ), closedBall q δ ⊆ closedBall x₀ (3 * δ) := by
        intro q hq
        refine closedBall_subset_closedBall' ?_
        rw [mem_ball] at hq
        linarith
      have hd : ∀ q ∈ ball x₀ (2 * δ), DifferentiableAt ℂ (a (φ k)) q := fun q hq =>
        (ha (φ k)).differentiableAt ((isOpen_neckAnnulus _ _).mem_nhds (hsub k hk (h23 hq)))
      refine (convex_ball x₀ (2 * δ)).norm_image_sub_le_of_norm_deriv_le hd (fun q hq => ?_) hy hz
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0
        ((ha (φ k)).diffContOnCl_ball ((hin q hq).trans (hsub k hk)))
        fun z' hz' => hbd k hk z' (hin q hq (sphere_subset_closedBall hz'))
    have hballU : ball x₀ δ ⊆ U := by
      intro z hz
      rw [mem_ball_iff_norm] at hz
      have h1 : ‖x₀‖ - ‖z‖ ≤ ‖z - x₀‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2 : ‖z‖ - ‖x₀‖ ≤ ‖z - x₀‖ := norm_sub_norm_le _ _
      refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
      exact norm_pos_iff.1 (by linarith : 0 < ‖z‖)
    refine ⟨δ, hδ0, hballU, ?_, ?_⟩
    · exact hsmallk.mono fun k hk =>
        ⟨(ha (φ k)).mono (h13.trans (hsub k hk)), fun x hx => hbd k hk x (h13 hx)⟩
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set L := M' / δ + 1 with hL
    have hLpos : 0 < L := by positivity
    set η := min δ (ε / (4 * L)) with hη
    have hη0 : 0 < η := lt_min hδ0 (by positivity)
    have hcover : closedBall x₀ δ ⊆
        ⋃ n : {n : ℕ // (u n : ℂ) ∈ ball x₀ (2 * δ)}, ball (u n.1 : ℂ) η := by
      intro z hz
      rw [mem_closedBall] at hz
      have hzU : z ∈ U := by
        have hz' : ‖z - x₀‖ ≤ δ := by rwa [← dist_eq_norm]
        have h1 : ‖x₀‖ - ‖z‖ ≤ ‖z - x₀‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        have h2 : ‖z‖ - ‖x₀‖ ≤ ‖z - x₀‖ := norm_sub_norm_le _ _
        refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
        exact norm_pos_iff.1 (by linarith : 0 < ‖z‖)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq U).exists_dist_lt ⟨z, hzU⟩ hη0
      have hn' : dist z (u n : ℂ) < η := hn
      have hmem : (u n : ℂ) ∈ ball x₀ (2 * δ) := by
        rw [mem_ball]
        have h1 := dist_triangle (u n : ℂ) z x₀
        rw [dist_comm (u n : ℂ) z] at h1
        have h2 : η ≤ δ := min_le_left _ _
        linarith
      exact mem_iUnion.2 ⟨⟨n, hmem⟩, hn'⟩
    obtain ⟨F, hF⟩ := (isCompact_closedBall x₀ δ).elim_finite_subcover
      (fun n : {n : ℕ // (u n : ℂ) ∈ ball x₀ (2 * δ)} => ball (u n.1 : ℂ) η)
      (fun _ => isOpen_ball) hcover
    have hpt : ∀ᶠ k in atTop, ∀ n ∈ F, dist (a (φ k) (u n.1)) (w n.1) < ε / 4 := by
      rw [Finset.eventually_all]
      intro n _
      have h1 : Tendsto (fun k => v (φ k) n.1) atTop (𝓝 (w n.1)) := (tendsto_pi_nhds.1 hlim) n.1
      have h2 : Tendsto (fun k => a (φ k) (u n.1)) atTop (𝓝 (w n.1)) := by
        refine h1.congr' (hsmallk.mono fun k hk => ?_)
        have : (u n.1 : ℂ) ∈ neckAnnulus r (t (φ k)) := hsub k hk (h23 n.2)
        simp only [v, if_pos this]
      exact Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmallk.and hpt)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    obtain ⟨i, hiF, hi⟩ := mem_iUnion₂.1 (hF (ball_subset_closedBall hz))
    have hzball : z ∈ ball x₀ (2 * δ) := ball_subset_ball (by linarith) hz
    have key : ∀ q, N ≤ q → dist (a (φ q) z) (w i.1) < ε / 2 := by
      intro q hq
      have h1 := hlip q (hN q hq).1 (u i.1) i.2 z hzball
      have h2 := (hN q hq).2 i hiF
      have h3 : M' / δ * ‖z - (u i.1 : ℂ)‖ ≤ ε / 4 := by
        have h4 : ‖z - (u i.1 : ℂ)‖ ≤ ε / (4 * L) := by
          rw [← dist_eq_norm]
          exact (le_of_lt hi).trans (min_le_right _ _)
        calc M' / δ * ‖z - (u i.1 : ℂ)‖ ≤ L * (ε / (4 * L)) :=
              mul_le_mul (by linarith) h4 (norm_nonneg _) hLpos.le
          _ = ε / 4 := by rw [← div_div, mul_div_cancel₀ _ hLpos.ne']
      have h5 : dist (a (φ q) z) (a (φ q) (u i.1)) ≤ ε / 4 := by
        rw [dist_eq_norm]; exact h1.trans h3
      have h6 := dist_triangle (a (φ q) z) (a (φ q) (u i.1)) (w i.1)
      linarith
    have h7 := dist_triangle_right (a (φ m) z) (a (φ n) z) (w i.1)
    have h8 := key m hm
    have h9 := key n hn
    linarith
  have hcauchy : ∀ x ∈ U, ∃ y, Tendsto (fun k => a (φ k) x) atTop (𝓝 y) := by
    intro x hx
    obtain ⟨δ, hδ, -, -, hu⟩ := hloc x hx
    exact cauchySeq_tendsto_of_complete (hu.cauchy_map (mem_ball_self hδ))
  choose! A₀ hA₀ using hcauchy
  have hunif : ∀ x₀ ∈ U, ∃ δ > 0,
      TendstoUniformlyOn (fun k => a (φ k)) A₀ atTop (ball x₀ δ) ∧
      ∀ᶠ k in atTop, DifferentiableOn ℂ (a (φ k)) (ball x₀ δ) ∧
        ∀ x ∈ ball x₀ δ, ‖a (φ k) x‖ ≤ M' := by
    intro x₀ hx₀
    obtain ⟨δ, hδ, hsubU, hev, hu⟩ := hloc x₀ hx₀
    exact ⟨δ, hδ, hu.tendstoUniformlyOn_of_tendsto fun x hx => hA₀ x (hsubU hx), hev⟩
  have hLU : TendstoLocallyUniformlyOn (fun k => a (φ k)) A₀ atTop U := by
    intro V hV x hx
    obtain ⟨δ, hδ, hu, -⟩ := hunif x hx
    exact ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), hu V hV⟩
  have hAd : DifferentiableOn ℂ A₀ U := by
    intro x hx
    obtain ⟨δ, hδ, hu, hev⟩ := hunif x hx
    have hd : DifferentiableOn ℂ A₀ (ball x δ) :=
      hu.tendstoLocallyUniformlyOn.differentiableOn (hev.mono fun k hk => hk.1) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds x hδ)).differentiableWithinAt
  have hAM : ∀ x ∈ U, ‖A₀ x‖ ≤ M' := by
    intro x hx
    obtain ⟨δ, hδ, -, hev⟩ := hunif x hx
    exact le_of_tendsto (hA₀ x hx).norm (hev.mono fun k hk => hk.2 x (mem_ball_self hδ))
  refine ⟨φ, hφ, Function.update A₀ 0 (limUnder (𝓝[≠] 0) A₀), ?_, ?_⟩
  · exact Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hr) hAd
      ⟨M', by rintro _ ⟨x, hx, rfl⟩; exact hAM x hx⟩
  · exact hLU.congr_right fun x hx => (Function.update_of_ne hx.2 _ _).symm

end ImplicitAtlas.Full.DM.Impl.Deformation.SchifferNeck
