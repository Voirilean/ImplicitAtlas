import Mathlib

/-! A half-line chart from a continuous injective curve covering a neighbourhood. -/

open Set Function
open scoped NNReal Topology

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior

theorem exists_chart {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (Ψ : (Fin 1 → ℝ) → Y) (t0 : Fin 1 → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hc : ContinuousOn Ψ (Metric.closedBall t0 ε))
    (hi : InjOn Ψ (Metric.closedBall t0 ε))
    (x : Y) (V : Set Y) (hV : IsOpen V) (hx : x ∈ V) (hsub : V ⊆ Ψ '' Metric.ball t0 ε) :
    ∃ e : PartialHomeomorph Y (Fin 1 → ℝ≥0), x ∈ e.source ∧ e.source = V ∧
      ∀ y ∈ V, e y 0 ≠ 0 := by
  have : Nonempty (Fin 1 → ℝ) := ⟨t0⟩
  have hbK : Metric.ball t0 ε ⊆ Metric.closedBall t0 ε := Metric.ball_subset_closedBall
  have hKc : IsCompact (Metric.closedBall t0 ε) := isCompact_closedBall t0 ε
  set g : Y → (Fin 1 → ℝ) := invFunOn Ψ (Metric.closedBall t0 ε) with hg
  have hgl : ∀ t ∈ Metric.closedBall t0 ε, g (Ψ t) = t := fun t ht => hi.leftInvOn_invFunOn ht
  have hV' : ∀ y ∈ V, g y ∈ Metric.ball t0 ε ∧ Ψ (g y) = y := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hsub hy
    rw [hgl t (hbK ht)]
    exact ⟨ht, rfl⟩
  have hgc : ContinuousOn g V := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨Ψ '' (Metric.closedBall t0 ε ∩ C),
      ((hKc.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g y, ⟨hbK (hV' y h2).1, h1⟩, (hV' y h2).2⟩, h2⟩
    · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show g (Ψ t) ∈ C
      rw [hgl t ht]
      exact htC
  have hTo : IsOpen (Metric.ball t0 ε ∩ Ψ ⁻¹' V) :=
    (hc.mono hbK).isOpen_inter_preimage Metric.isOpen_ball hV
  set c : ℝ := 2 * ε - t0 0 with hcdef
  have hpos : ∀ t ∈ Metric.ball t0 ε, 0 < t 0 + c := by
    intro t ht
    have h1 : dist (t 0) (t0 0) < ε :=
      lt_of_le_of_lt (dist_le_pi_dist t t0 0) (Metric.mem_ball.1 ht)
    rw [Real.dist_eq, abs_lt] at h1
    rw [hcdef]
    linarith [h1.1]
  have hco : ∀ y ∈ V, (fun i => (((g y i + c).toNNReal : ℝ≥0) : ℝ) - c) = g y := by
    intro y hy
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Real.coe_toNNReal _ (hpos _ (hV' y hy).1).le]
    ring
  have hsh : Continuous fun r : Fin 1 → ℝ≥0 => fun i => (r i : ℝ) - c :=
    continuous_pi fun i => (NNReal.continuous_coe.comp (continuous_apply i)).sub continuous_const
  refine ⟨{ toFun := fun y i => (g y i + c).toNNReal
            invFun := fun r => Ψ (fun i => (r i : ℝ) - c)
            source := V
            target := {r | (fun i => (r i : ℝ) - c) ∈ Metric.ball t0 ε ∩ Ψ ⁻¹' V}
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hV
            open_target := hTo.preimage hsh
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, hx, rfl, ?_⟩
  · intro y hy
    show (fun i => (((g y i + c).toNNReal : ℝ≥0) : ℝ) - c) ∈ Metric.ball t0 ε ∩ Ψ ⁻¹' V
    rw [hco y hy]
    refine ⟨(hV' y hy).1, ?_⟩
    show Ψ (g y) ∈ V
    rw [(hV' y hy).2]
    exact hy
  · intro r hr
    exact hr.2
  · intro y hy
    show Ψ (fun i => (((g y i + c).toNNReal : ℝ≥0) : ℝ) - c) = y
    rw [hco y hy]
    exact (hV' y hy).2
  · intro r hr
    funext i
    show (g (Ψ (fun i => (r i : ℝ) - c)) i + c).toNNReal = r i
    rw [hgl _ (hbK hr.1)]
    show (((r i : ℝ) - c) + c).toNNReal = r i
    rw [sub_add_cancel, Real.toNNReal_coe]
  · exact continuousOn_pi.2 fun i =>
      continuous_real_toNNReal.comp_continuousOn
        (((continuous_apply i).comp_continuousOn hgc).add continuousOn_const)
  · exact (hc.mono hbK).comp hsh.continuousOn (fun r hr => hr.1)
  · intro y hy
    show (g y 0 + c).toNNReal ≠ 0
    exact (Real.toNNReal_pos.2 (hpos _ (hV' y hy).1)).ne'

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior
