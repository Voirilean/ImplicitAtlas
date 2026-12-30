import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverJoin

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] {J : Type} [Finite J]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

omit [T2Space M] in
theorem ambient_chart (W : Opens M) [Nonempty W] (a : PartialHomeomorph W Y)
    (has : a.source = univ)
    (ha : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω a a.source)
    (ha' : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω a.symm a.target) :
    ∃ f : PartialHomeomorph M Y, f.source = (W : Set M) ∧ f.target = a.target ∧
      (∀ w : W, f w.val = a w) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target := by
  obtain ⟨i,his,hit,_,hil,hi,hi'⟩ := plumbNorm_incl W
  let f := i.symm.trans a
  have hs : f.source = (W : Set M) := by
    simp only [f,PartialHomeomorph.trans_source,PartialHomeomorph.symm_source,hit,has,
      preimage_univ,inter_univ]
  have ht : f.target = a.target := by
    simp only [f,PartialHomeomorph.trans_target,PartialHomeomorph.symm_target,his,
      preimage_univ,inter_univ]
  refine ⟨f,hs,ht,fun w => congrArg a (hil w),?_,?_⟩
  · refine ha.comp (hi'.mono ?_) ?_
    · rw [hs,hit]
    intro x _
    simp [has]
  refine hi.comp (ha'.mono ?_) ?_
  · rw [ht]
  intro x _
  simp [his]

/-- Glue finitely many open subdiscs to the outer region of a surface.
The graph condition is checked in the ambient coordinates. -/
theorem join_surface (W : Opens M) [Nonempty W] (V : J → Opens ℂ) [∀ j, Nonempty (V j)]
    (u : J → PartialHomeomorph ℂ M)
    (hf : ∀ j, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u j) (u j).source)
    (hi : ∀ j, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u j).symm (u j).target)
    (hd : Pairwise (fun j k => Disjoint (u j).target (u k).target))
    (hcl : ∀ j, IsClosed {p : W × (V j) | p.2.val ∈ (u j).source ∧ u j p.2.val = p.1.val}) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : ChartedSpace ℂ T)
      (_ : IsManifold 𝓘(ℂ,ℂ) ω T)
      (f : PartialHomeomorph M T) (h : J → PartialHomeomorph ℂ T),
      f.source = (W : Set M) ∧ (∀ j, (h j).source = (V j : Set ℂ)) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target ∧
      (∀ j, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h j) (h j).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h j).symm (h j).target) ∧
      (∀ x ∈ W, ∀ j z, z ∈ V j → (f x = h j z ↔ z ∈ (u j).source ∧ u j z = x)) ∧
      Pairwise (fun j k => Disjoint (h j).target (h k).target) ∧
      f.target ∪ (⋃ j, (h j).target) = univ := by
  classical
  choose φ hφ hφ' hφeq using fun j => open_join W (V j) (u j) (hf j) (hi j)
  have hdφ : Pairwise (fun j k => Disjoint (φ j).source (φ k).source) := by
    have hsub : ∀ j, (φ j).source ⊆ Subtype.val ⁻¹' (u j).target := by
      intro j w hw
      obtain ⟨hu,he⟩ := (hφeq j w _).mp ⟨hw,rfl⟩
      exact show w.val ∈ (u j).target from he ▸ (u j).map_source hu
    intro j k hjk
    exact disjoint_left.mpr fun _ h h' => disjoint_left.mp (hd hjk) (hsub j h) (hsub k h')
  have hcφ : ∀ j, IsClosed {p : W × (V j) | p.1 ∈ (φ j).source ∧ φ j p.1 = p.2} := by
    intro j
    simpa only [hφeq] using hcl j
  obtain ⟨T,i1,i2,i3,i4,a,b,has,hbs,ha,ha',hb,hab,hdisj,hcover⟩ :=
    plumbingGlue ℂ W J (fun j => V j) φ hφ hφ' hdφ hcφ
  obtain ⟨f,hfs,hft,hfa,hf,hf'⟩ := ambient_chart W a has ha ha'
  choose h hhs hht hhb hh hh' using fun j =>
    ambient_chart (V j) (b j) (hbs j) (hb j).1 (hb j).2
  refine ⟨T,i1,i2,i3,i4,f,h,hfs,hhs,hf,hf',fun j => ⟨hh j,hh' j⟩,?_,?_,?_⟩
  · intro x hx j z hz
    rw [hfa ⟨x,hx⟩,hhb j ⟨z,hz⟩,hab,hφeq]
  · intro j k hjk
    rw [hht,hht]
    exact hdisj hjk
  simpa only [hft,hht] using hcover

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
