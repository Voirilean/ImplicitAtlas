import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapConvex
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCollarPoint

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {K T : Type} [TopologicalSpace T] [Finite K]
  (e : K → ℕ) (R : K → ℝ) (g : K → PartialHomeomorph ℂ T)

def spare : Set T := (⋃ k, g k '' closedCap (e k) (R k/2))ᶜ

theorem spare_open [T2Space T]
    (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k)
    (hs : ∀ k, (g k).source = cap (e k) (R k)) :
    IsOpen (spare e R g) := by
  refine isOpen_compl_iff.mpr ?_
  apply IsCompact.isClosed
  apply isCompact_iUnion
  intro k
  apply (closedCap_compact (he k) _).image_of_continuousOn
  apply (g k).continuousOn.mono
  rw [hs]
  exact closedCap_sub (half_lt_self (hr k))

omit [Finite K] in
theorem spare_meets
    (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k)
    (hs : ∀ k, (g k).source = cap (e k) (R k))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))
    (x : T) : ∃ y ∈ spare e R g, y ∈ connectedComponent x := by
  by_cases hx : x ∈ spare e R g
  · exact ⟨x,hx,mem_connectedComponent⟩
  have hh : ∀ k, closedCap (e k) (R k/2) ⊆ (g k).source :=
    fun k => by rw [hs];exact closedCap_sub (half_lt_self (hr k))
  obtain ⟨k,z,hz,rfl⟩ := mem_iUnion.mp (not_not.mp hx)
  let w := sampleZ (R k) (e k)
  have hn : ‖w ^ e k‖ = 3*R k/4 := sample_norm (hr k) (he k)
  have hw : w ∈ (g k).source := by
    rw [hs]
    exact mem_ball_zero_iff.mpr (show ‖w ^ e k‖ < R k by linarith [hr k])
  refine ⟨g k w,?_,?_⟩
  · intro h
    obtain ⟨l,y,hy,heq⟩ := mem_iUnion.mp h
    have hl : k = l := by
      by_contra hne
      exact disjoint_left.mp (hd hne) ((g k).map_source hw)
        (heq ▸ (g l).map_source (hh _ hy))
    subst l
    have hyw := (g k).injOn (hh _ hy) hw heq
    subst y
    have h : ‖w ^ e k‖ ≤ R k/2 := hy
    linarith [hr k]
  have hc : IsPreconnected (g k).target := by
    rw [← (g k).image_source_eq_target]
    have h : IsPreconnected (g k).source := by rw [hs];exact (cap_convex _ _).isPreconnected
    exact h.image _ (g k).continuousOn
  exact hc.subset_connectedComponent ((g k).map_source (hh _ hz)) ((g k).map_source hw)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
