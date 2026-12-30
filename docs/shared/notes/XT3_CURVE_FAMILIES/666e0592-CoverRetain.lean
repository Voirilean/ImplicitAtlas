import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverComparisonIso

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M M' T K : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace T]
  [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [ChartedSpace ℂ T]
  {U : Set M} {U' : Set M'} {D H : K → Set ℂ} {a : K → ℂ → M}
  {a' : K → ℂ → M'} {h : K → PartialHomeomorph ℂ T}

theorem retain_exterior
    (G : PartialHomeomorph M M') (hs : G.source = U) (ht : G.target = U')
    (hg : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G G.source)
    (hg' : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G.symm G.target)
    (he : ∀ k z, z ∈ D k → G (a k z) = a' k z)
    (he' : ∀ k z, z ∈ D k → G.symm (a' k z) = a k z)
    (f : PartialHomeomorph M T) (hfs : f.source = U)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target)
    (hfh : ∀ x ∈ U, ∀ k z, z ∈ H k → (f x = h k z ↔ z ∈ D k ∧ a k z = x)) :
    ∃ f' : PartialHomeomorph M' T,
      f'.source = U' ∧ f'.target = f.target ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f' f'.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f'.symm f'.target ∧
      ∀ x ∈ U', ∀ k z, z ∈ H k → (f' x = h k z ↔ z ∈ D k ∧ a' k z = x) := by
  let F := G.symm.trans f
  have hmap : MapsTo G.symm G.target f.source := by
    rw [hfs,← hs]
    exact fun _ hx => G.map_target hx
  have hmap' : MapsTo f.symm f.target G.source := by
    rw [hs,← hfs]
    exact fun _ hx => f.map_target hx
  have hFs : F.source = G.target :=
    Set.inter_eq_self_of_subset_left (show G.target ⊆ G.symm ⁻¹' f.source from hmap)
  have hFt : F.target = f.target :=
    Set.inter_eq_self_of_subset_left (show f.target ⊆ f.symm ⁻¹' G.source from hmap')
  refine ⟨F,hFs.trans ht,hFt,?_,?_,?_⟩
  · rw [hFs]
    exact hf.comp hg' hmap
  · rw [hFt]
    exact hg.comp hf' hmap'
  intro x hx k z hz
  have hx' : x ∈ G.target := ht.symm ▸ hx
  have hu : G.symm x ∈ U := hfs ▸ hmap hx'
  change f (G.symm x) = h k z ↔ _
  rw [hfh _ hu _ _ hz]
  constructor
  · rintro ⟨hd,ha⟩
    exact ⟨hd,(he k z hd).symm.trans ((congrArg G ha).trans (G.right_inv hx'))⟩
  rintro ⟨hd,ha⟩
  exact ⟨hd,(he' k z hd).symm.trans (congrArg G.symm ha)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
