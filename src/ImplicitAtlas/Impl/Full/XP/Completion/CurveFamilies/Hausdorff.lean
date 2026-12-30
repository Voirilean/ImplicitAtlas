import Mathlib

/-! Pardon, Definition 9.1.3 for compact fibres of a continuous open map.
The upper estimate uses closedness, the lower one a finite subcover. -/
open scoped Topology
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]

theorem fibre_near {p : X → Y} (hc : Continuous p) (ho : IsOpenMap p)
    (y : Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, hausdorffDist (p ⁻¹' {z}) (p ⁻¹' {y}) < ε := by
  let S := p ⁻¹' {y}
  have hS : IsCompact S := (isClosed_singleton.preimage hc).isCompact
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  let U := ⋃ x ∈ S, ball x δ
  have hu : IsOpen U := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hu' : y ∉ p '' Uᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx (mem_iUnion₂.mpr ⟨x, he, mem_ball_self hd⟩)
  have hupper : (p '' Uᶜ)ᶜ ∈ 𝓝 y :=
    (hu.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl.mem_nhds hu'
  obtain ⟨t, hts, hcov⟩ := hS.elim_nhds_subcover (fun x => ball x δ)
    (fun _ _ => ball_mem_nhds _ hd)
  have hl : ∀ᶠ z in 𝓝 y, ∀ x ∈ (↑t : Set X), z ∈ p '' ball x δ := by
    apply t.finite_toSet.eventually_all.mpr
    intro x hx
    have he : p x = y := hts x hx
    exact he ▸ ho.image_mem_nhds (ball_mem_nhds x hd)
  filter_upwards [hupper, hl] with z hz hz'
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (show 0 ≤ δ+δ by positivity) ?_ ?_)
    (by unfold δ; linarith)
  · intro u hu
    have h : u ∈ U := by
      by_contra h
      exact hz ⟨u, h, hu⟩
    obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp h
    exact ⟨v, hv, (mem_ball.mp huv).le.trans (le_add_of_nonneg_right hd.le)⟩
  · intro u hu
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.mp (hcov hu)
    obtain ⟨v, hv, hvz⟩ := hz' x hx
    refine ⟨v, hvz, (dist_triangle u x v).trans (add_le_add (mem_ball.mp hux).le ?_)⟩
    rw [dist_comm]
    exact (mem_ball.mp hv).le

theorem near_fibre {p : X → Y} (hc : Continuous p) {y : Y} (h : (p ⁻¹' {y}).Nonempty)
    {U : Set Y} (hu : U ∈ 𝓝 y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, (p ⁻¹' {z}).Nonempty →
      hausdorffDist (p ⁻¹' {z}) (p ⁻¹' {y}) < ε → z ∈ U := by
  obtain ⟨x, hx⟩ := h
  have he : p x = y := hx
  have hv : p ⁻¹' U ∈ 𝓝 x := hc.continuousAt (by rwa [he])
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε, hε, fun z hz hd => ?_⟩
  rw [hausdorffDist_comm] at hd
  obtain ⟨u, hu', hxu⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd
    (hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨x,hx⟩ hz
      (isClosed_singleton.preimage hc).isCompact.isBounded
      (isClosed_singleton.preimage hc).isCompact.isBounded)
  have hm : p u ∈ U := heps (mem_ball.mpr (by rwa [dist_comm]))
  exact (show p u = z from hu') ▸ hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
