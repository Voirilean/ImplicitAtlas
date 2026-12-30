import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverScale
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverVacant

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

namespace Rechart

variable {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) ω T]

theorem auxiliary {U : Set T} (ho : IsOpen U) (hu : U.Nonempty)
    (P : Set T) (hp : P.Finite) (m : ℕ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (u : Fin m → T) (e : Fin m → PartialHomeomorph T ℂ), Function.Injective u ∧
      (∀ j, u j ∈ U) ∧ (∀ j, compatible (e j)) ∧
      (∀ j, u j ∈ (e j).source ∧ e j (u j) = 0) ∧
      (∀ j, Metric.closedBall 0 ρ ⊆ (e j).target) ∧
      (∀ j, (e j).symm '' Metric.closedBall 0 ρ ⊆ U \ P) ∧
      Pairwise (fun j k => Disjoint ((e j).symm '' Metric.closedBall 0 ρ)
        ((e k).symm '' Metric.closedBall 0 ρ)) := by
  classical
  have hn : (U \ P).Nonempty :=
    Set.diff_nonempty.mpr fun h => open_infinite ho hu (hp.subset h)
  have ho' : IsOpen (U \ P) := ho.inter hp.isClosed.isOpen_compl
  obtain ⟨u,hi,hu'⟩ := many_points ho' hn m
  obtain ⟨V,hV,hD⟩ := (finite_range u).t2_separation
  choose e he hs h0 hcap hsub using fun j => small_chart
    (inter_mem (ho'.mem_nhds (hu' j)) ((hV (u j)).2.mem_nhds (hV (u j)).1)) hr
  refine ⟨u,e,hi,fun j => (hu' j).1,he,fun j => ⟨hs j,h0 j⟩,hcap,
    fun j => (hsub j).trans inter_subset_left,?_⟩
  intro j k hjk
  exact (hD (mem_range_self j) (mem_range_self k) (hi.ne hjk)).mono
    ((hsub j).trans inter_subset_right) ((hsub k).trans inter_subset_right)

end Rechart

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
