import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.ComplexFrame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.LocalVanishing

/-!
# Unique Continuation for First-Order `C¹` Almost Complex Elliptic Systems

Proves `ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.UniqueContinuation`
(Pardon arXiv:1309.2370v6, B.5.3 and B.7.3) by combining:
1. `ComplexFrame.local_complex_frame_reduction`: local `C¹` complex frame `Φ(z)` reducing
   `‖∂_s v + J ∂_t v‖ ≤ C ‖v‖` to the standard Euclidean `∂̄` inequality;
2. `LocalVanishing.local_vanishing_ball`: `C¹` Carleman estimate (via Friedrichs mollification
   and the globally smooth Gaussian weight `τ exp(-λ |z|²)`);
3. Clopen connectedness propagation on `U := {z ∈ Ω | ∀ᶠ w in 𝓝 z, v w = 0}`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.Basic

open Set Metric Filter Topology
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.UniqueContinuation := by
  intro E _ _ _ Ω J v C hΩ hconn hJ hJ2 hv hcr z₀ hz₀ hz₀_zero
  -- Define the open set `U` of points in `Ω` near which `v` vanishes identically
  let U : Set ℂ := {z ∈ Ω | ∀ᶠ ζ in 𝓝 z, v ζ = 0}
  have hz₀_U : z₀ ∈ U := ⟨hz₀, hz₀_zero⟩
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hmem : ∀ᶠ ζ in 𝓝 z, ζ ∈ Ω ∧ v ζ = 0 := Filter.Eventually.and (hΩ.mem_nhds hz.1) hz.2
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.1 hmem
    refine Filter.mem_of_superset (hW_open.mem_nhds hzW) fun ζ hζ => ?_
    exact ⟨(hW_sub hζ).1, Filter.eventually_of_mem (hW_open.mem_nhds hζ) fun ξ hξ => (hW_sub hξ).2⟩
  -- `U` is relatively closed in `Ω`: any `z₁ ∈ Ω ∩ closure U` lies in `U`
  have hU_rel_closed : ∀ z₁ ∈ Ω, z₁ ∈ closure U → z₁ ∈ U := by
    intro z₁ hz₁ hz₁_cl
    obtain ⟨m, R₀, C', w, hR₀_pos, hC'_nn, _, hw_cd, hw_zero_iff, hw_cr⟩ :=
      local_complex_frame_reduction hΩ hJ hJ2 hv hcr hz₁
    let R : ℝ := R₀ / 2
    have hR_pos : 0 < R := half_pos hR₀_pos
    -- Pick `z₂ ∈ U ∩ ball z₁ (R / 4)` using `z₁ ∈ closure U`
    have hmeet : (U ∩ ball z₁ (R / 4)).Nonempty :=
      Metric.mem_closure_iff.1 hz₁_cl (R / 4) (by positivity) |>.imp fun z₂ ⟨hz₂U, hdist⟩ =>
        ⟨hz₂U, by rwa [Metric.mem_ball, dist_comm]⟩
    obtain ⟨z₂, hz₂U, hz₂_ball⟩ := hmeet
    have hdist_12 : dist z₁ z₂ < R / 4 := by
      rwa [Metric.mem_ball, dist_comm] at hz₂_ball
    -- Geometric inclusions: `closedBall z₂ (R / 2) ⊆ closedBall z₁ R ⊆ ball z₁ R₀`
    -- and `ball z₂ (3 * R / 4) ⊆ ball z₁ R₀`, with `z₁ ∈ ball z₂ (R / 2)`
    have hsub_open : ball z₂ (3 * R / 4) ⊆ ball z₁ R₀ := fun ζ hζ => by
      rw [Metric.mem_ball] at hζ ⊢
      have := dist_triangle ζ z₂ z₁
      rw [dist_comm z₂ z₁] at this
      dsimp only [R] at this hdist_12 hζ ⊢
      linarith
    have hsub_closed : closedBall z₂ (R / 2) ⊆ closedBall z₁ R := fun ζ hζ => by
      rw [Metric.mem_closedBall] at hζ ⊢
      have := dist_triangle ζ z₂ z₁
      rw [dist_comm z₂ z₁] at this
      linarith
    have hw_zero_z₂ : ∀ᶠ ζ in 𝓝 z₂, w ζ = 0 := by
      have hz₂_in_B : z₂ ∈ ball z₁ R₀ := by
        rw [Metric.mem_ball, dist_comm]; dsimp only [R] at hdist_12 ⊢; linarith
      filter_upwards [isOpen_ball.mem_nhds hz₂_in_B, hz₂U.2] with ζ hζB hζv
      exact (hw_zero_iff ζ hζB).2 hζv
    have hw_vanish : ∀ ζ ∈ ball z₂ (R / 2), w ζ = 0 :=
      local_vanishing_ball (R₀ := 3 * R / 4) (R := R / 2) (by linarith) hC'_nn
        (hw_cd.mono hsub_open)
        (fun ζ hζ => hw_cr ζ (hsub_closed hζ))
        hw_zero_z₂
    refine ⟨hz₁, ?_⟩
    have hz₁_in_B₂ : z₁ ∈ ball z₂ (R / 2) := by
      rw [Metric.mem_ball]; linarith
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁_in_B₂) fun ζ hζ => ?_
    have hζB : ζ ∈ ball z₁ R₀ := hsub_open (Metric.ball_subset_ball (by linarith) hζ)
    exact (hw_zero_iff ζ hζB).1 (hw_vanish ζ hζ)
  -- `V := Ω \ U` is open
  have hV_open : IsOpen (Ω \ U) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzΩ, hznotU⟩
    have hznotcl : z ∉ closure U := fun hcl => hznotU (hU_rel_closed z hzΩ hcl)
    have hopen : IsOpen (Ω ∩ (closure U)ᶜ) := hΩ.inter isClosed_closure.isOpen_compl
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hzΩ, hznotcl⟩) fun ζ ⟨hζΩ, hζnotcl⟩ => ?_
    exact ⟨hζΩ, fun hζU => hζnotcl (subset_closure hζU)⟩
  -- Connectedness forces `Ω ⊆ U`
  have hΩ_sub_U : Ω ⊆ U := by
    have hdisj : Ω ∩ (U ∩ (Ω \ U)) = ∅ := by ext z; simp
    have hcov : Ω ⊆ U ∪ (Ω \ U) := fun z hz => by
      by_cases h : z ∈ U
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hconn U (Ω \ U) hU_open hV_open hcov hdisj with
      hsub | hsub
    · exact hsub
    · exfalso
      exact (hsub hz₀).2 hz₀_U
  intro z hz
  exact (hΩ_sub_U hz).2.self_of_nhds

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.Basic
