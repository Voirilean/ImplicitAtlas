import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCap

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]

theorem near_away {D : Set M} (hd : D.Finite) {U : Set M} {a : M} (hu : U ∈ 𝓝 a) :
    ∃ y ∈ U, y ∉ D := by
  let e := chartAt ℂ a
  have he : a ∈ e.source := mem_chart_source ℂ a
  have hD : (D \ {a})ᶜ ∈ 𝓝 a :=
    (hd.diff (t := {a})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  have ht := e.map_source he
  have h : e.symm ⁻¹' (U ∩ (D \ {a})ᶜ) ∈ 𝓝 (e a) :=
    (e.continuousAt_symm ht).preimage_mem_nhds (by rw [e.left_inv he];exact inter_mem hu hD)
  obtain ⟨z,⟨⟨hu',hd'⟩,hz⟩,hne⟩ := Filter.nonempty_of_mem
    (show (e.symm ⁻¹' (U ∩ (D \ {a})ᶜ) ∩ e.target ∩ {e a}ᶜ) ∈ 𝓝[≠] (e a) from
      inter_mem (nhdsWithin_le_nhds (inter_mem h (e.open_target.mem_nhds ht))) self_mem_nhdsWithin)
  refine ⟨e.symm z,hu',fun hy => hd' ⟨hy,fun h => hne ?_⟩⟩
  exact (e.right_inv hz).symm.trans (congrArg e (show e.symm z = a from h))

theorem cap_dense_disjoint {X : Type*} {p : M → X} {x : X}
    (hf : (p ⁻¹' {x}).Finite) {U V : Set M} (hu : IsOpen U) (hv : IsOpen V)
    (h : Disjoint (U \ (p ⁻¹' {x})) (V \ (p ⁻¹' {x}))) : Disjoint U V := by
  apply disjoint_left.mpr
  intro y h1 h2
  obtain ⟨z,⟨h3,h4⟩,hne⟩ := near_away hf ((hu.inter hv).mem_nhds (show y ∈ U ∩ V from ⟨h1,h2⟩))
  exact disjoint_left.mp h ⟨h3,hne⟩ ⟨h4,hne⟩

def smallCap (e : ℕ) (r : ℝ) : Set ℂ :=
  closedBall 0 1 ∩ (fun z : ℂ => z ^ e) ⁻¹' closedBall 0 r

theorem smallCap_compact (e : ℕ) (r : ℝ) : IsCompact (smallCap e r) :=
  (isCompact_closedBall (0 : ℂ) 1).inter_right ((isCompact_closedBall (0 : ℂ) r).isClosed.preimage
    (show Continuous (fun z : ℂ => z ^ e) from continuous_id.pow e))

theorem smallCap_sub {r b : ℝ} (h : r < b) (e : ℕ) : smallCap e r ⊆ cap e b :=
  fun z hz => (show z^e ∈ ball (0 : ℂ) b from closedBall_subset_ball h (show z^e ∈ closedBall 0 r from hz.2))

theorem mem_smallCap {r : ℝ} (h : r ≤ 1) {e : ℕ} {z : ℂ} (hz : z ^ e ∈ ball 0 r) :
    z ∈ smallCap e r := by
  simp only [smallCap,mem_inter_iff,mem_preimage]
  refine ⟨mem_closedBall_zero_iff.mpr ?_,ball_subset_closedBall hz⟩
  by_contra! hh
  have hn := (mem_ball_zero_iff.mp hz).trans_le h
  rw [norm_pow] at hn
  exact (not_le_of_gt hn) (one_le_pow₀ hh.le)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
