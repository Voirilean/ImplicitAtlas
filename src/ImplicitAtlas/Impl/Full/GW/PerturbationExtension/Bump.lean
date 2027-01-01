import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Smooth bump functions on finite-dimensional Hausdorff manifolds (Pardon Lemma 9.2.9)

Constructs:
1. Smooth compactly supported bump functions on any finite-dimensional Hausdorff smooth manifold.
2. A 1D smooth cutoff `realCutoff : ℝ → ℝ` vanishing on `[0, 1/4]` and equal to `1` on `[3/4, ∞)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

/-- Any finite-dimensional real normed space has a smooth bump function via `EuclideanSpace`. -/
theorem exists_normed_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {U : Set E} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∃ B : Set E, IsOpen B ∧ x₀ ∈ B ∧ ∀ x ∈ B, χ x = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hx' : e x₀ ∈ e.symm ⁻¹' U := by simpa using hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU' (e x₀) hx'
  let b : ContDiffBump (e x₀) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => b (e x), b.contDiff.comp e.contDiff, fun x => b.nonneg, ?_, ?_, ?_⟩
  · refine ⟨e ⁻¹' Metric.ball (e x₀) (r / 4), Metric.isOpen_ball.preimage e.continuous,
      by simp [hr], fun x hx => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)⟩
  · have hsub : Function.support (fun x => b (e x)) ⊆ e.symm '' Metric.closedBall (e x₀) (r / 2) := by
      intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      exact Metric.ball_subset_closedBall (b.support_eq ▸ hx)
    have hcomp : IsCompact (e.symm '' Metric.closedBall (e x₀) (r / 2)) :=
      (isCompact_closedBall (e x₀) (r / 2)).image e.symm.continuous
    exact HasCompactSupport.of_support_subset_isCompact hcomp hsub
  · have hsub : Function.support (fun x => b (e x)) ⊆ e.symm '' Metric.closedBall (e x₀) (r / 2) := by
      intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      exact Metric.ball_subset_closedBall (b.support_eq ▸ hx)
    have hcl : IsClosed (e.symm '' Metric.closedBall (e x₀) (r / 2)) :=
      ((isCompact_closedBall (e x₀) (r / 2)).image e.symm.continuous).isClosed
    refine (closure_minimal hsub hcl).trans ?_
    rintro x ⟨y, hy, rfl⟩
    exact hball (Metric.closedBall_subset_ball (by linarith) hy)

/-- Smooth compactly supported bump function on a finite-dimensional Hausdorff smooth manifold. -/
theorem exists_manifold_bump {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∃ B : Set M, IsOpen B ∧ x₀ ∈ B ∧ ∀ x ∈ B, χ x = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U := by
  classical
  let c := chartAt E x₀
  have hx₀_src : x₀ ∈ c.source := mem_chart_source E x₀
  let V : Set E := c.target ∩ c.symm ⁻¹' U
  have hV_open : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hx₀_V : c x₀ ∈ V := ⟨c.map_source hx₀_src, by simpa [c.left_inv hx₀_src] using hx₀⟩
  obtain ⟨ψ, hψ_sm, hψ_nn, ⟨B₀, hB₀_open, hx₀_B₀, hB₀_one⟩, hψ_comp, hψ_supp⟩ :=
    exists_normed_bump (c x₀) hV_open hx₀_V
  let K : Set M := c.symm '' tsupport ψ
  have hK_comp : IsCompact K := hψ_comp.image_of_continuousOn
    (c.continuousOn_symm.mono (hψ_supp.trans inter_subset_left))
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_sub_src : K ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hψ_supp hy).1
  have hK_sub_U : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hψ_supp hy).2
  let χ : M → ℝ := fun x => if x ∈ c.source then ψ (c x) else 0
  have hsupp : Function.support χ ⊆ K := by
    intro x hx
    by_cases hxs : x ∈ c.source
    · have hne : ψ (c x) ≠ 0 := by simpa [χ, hxs] using hx
      exact ⟨c x, subset_closure hne, c.left_inv hxs⟩
    · simp [χ, hxs] at hx
  have htsupp : tsupport χ ⊆ K := closure_minimal hsupp hK_closed
  refine ⟨χ, ?_, ?_, ?_, ?_, htsupp.trans hK_sub_U⟩
  · intro x
    by_cases hxs : x ∈ c.source
    · have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ψ (c y)) x :=
        (hψ_sm.contMDiff.contMDiffAt).comp x
          (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hxs))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hxs] with y hy
      simp [χ, hy]
    · have hxK : x ∈ Kᶜ := fun h => hxs (hK_sub_src h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy
      by_contra hne
      exact hy (hsupp hne)
  · intro x
    dsimp only [χ]
    split_ifs
    · exact hψ_nn _
    · exact le_rfl
  · refine ⟨c.source ∩ c ⁻¹' B₀, c.continuousOn.isOpen_inter_preimage c.open_source hB₀_open,
      ⟨hx₀_src, hx₀_B₀⟩, fun x hx => ?_⟩
    simp only [χ, if_pos hx.1]
    exact hB₀_one (c x) hx.2
  · exact HasCompactSupport.of_support_subset_isCompact hK_comp hsupp

/-- Smooth 1D cutoff vanishing on `[0, 1/4]` and equal to `1` on `[3/4, ∞)`. -/
def realCutoff (t : ℝ) : ℝ :=
  1 - (⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t

theorem contDiff_realCutoff : ContDiff ℝ ∞ realCutoff :=
  contDiff_const.sub (ContDiffBump.contDiff _)

theorem realCutoff_eq_zero {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) : realCutoff t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  have hb : b t = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht)
  change 1 - b t = 0
  rw [hb, sub_self]

theorem realCutoff_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : realCutoff t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  have hb : b t = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact ht)
  change 1 - b t = 1
  rw [hb, sub_zero]

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
