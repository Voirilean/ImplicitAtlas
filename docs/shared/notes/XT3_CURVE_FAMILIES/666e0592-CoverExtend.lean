import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCoreLifts

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M M' K : Type} {U : Set M} {D : K → Set ℂ}
  {u : K → ℂ → M} {u' : K → ℂ → M'} {g : M → M'}

theorem extend_map
    (hi : ∀ k, InjOn (u k) (D k))
    (hd : Pairwise (fun k l => Disjoint (u k '' D k) (u l '' D l)))
    (hg : ∀ k z, z ∈ D k → u k z ∈ U → g (u k z) = u' k z) :
    ∃ G : M → M', (∀ x ∈ U, G x = g x) ∧ ∀ k z, z ∈ D k → G (u k z) = u' k z := by
  classical
  have h : ∀ x, ∃ y : M', (x ∈ U → y = g x) ∧ ∀ k z, z ∈ D k → u k z = x → y = u' k z := by
    intro x
    by_cases hx : ∃ k z, z ∈ D k ∧ u k z = x
    · obtain ⟨k,z,hz,rfl⟩ := hx
      refine ⟨u' k z,fun h => (hg k z hz h).symm,?_⟩
      intro l w hw he
      have hl : l = k := by
        by_contra hn
        exact disjoint_left.mp (hd hn) ⟨w,hw,he⟩ ⟨z,hz,rfl⟩
      subst l
      exact congrArg (u' k) (hi k hz hw he.symm)
    exact ⟨g x,fun _ => rfl,fun k z hz he => False.elim (hx ⟨k,z,hz,he⟩)⟩
  choose G hg' hu' using h
  exact ⟨G,hg',fun k z hz => hu' _ k z hz rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
