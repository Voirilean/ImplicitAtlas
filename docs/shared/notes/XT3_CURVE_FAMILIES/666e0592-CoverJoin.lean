import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Norm.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] {J : Type} [Finite J]

/- Restrict a collar chart to the two open pieces before gluing. -/
omit [T2Space M] in
theorem open_join (W : Opens M) [Nonempty W] (V : Opens ℂ) [Nonempty V]
    (u : PartialHomeomorph ℂ M)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u u.source)
    (hi : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u.symm u.target) :
    ∃ φ : PartialHomeomorph W V,
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω φ φ.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω φ.symm φ.target ∧
      (∀ w : W, ∀ z : V, (w ∈ φ.source ∧ φ w = z) ↔
        (z.val ∈ u.source ∧ u z.val = w.val)) := by
  obtain ⟨a,has,hat,ha,hal,hah,hah'⟩ := plumbNorm_incl W
  obtain ⟨b,hbs,hbt,hb,hbl,hbh,hbh'⟩ := plumbNorm_incl V
  let φ := (a.trans u.symm).trans b.symm
  refine ⟨φ,?_,?_,?_⟩
  · intro w hw
    change w ∈ (a.trans u.symm).source ∩ (a.trans u.symm) ⁻¹' b.target at hw
    have h1 := hah.contMDiffAt (a.open_source.mem_nhds hw.1.1)
    have h2 := hi.contMDiffAt (u.open_target.mem_nhds hw.1.2)
    have h3 := hbh'.contMDiffAt (b.open_target.mem_nhds hw.2)
    exact (h3.comp w (h2.comp w h1)).contMDiffWithinAt
  · intro z hz
    change z ∈ b.source ∩ b ⁻¹' (a.trans u.symm).target at hz
    have h1 := hbh.contMDiffAt (b.open_source.mem_nhds hz.1)
    have h2 := hf.contMDiffAt (u.open_source.mem_nhds hz.2.1)
    have h3 := hah'.contMDiffAt (a.open_target.mem_nhds hz.2.2)
    exact (h3.comp z (h2.comp z h1)).contMDiffWithinAt
  intro w z
  constructor
  · rintro ⟨hw,rfl⟩
    have h1 : a w ∈ u.target := hw.1.2
    have h2 : u.symm (a w) ∈ b.target := hw.2
    have h3 : (φ w).val = u.symm (a w) := (hb _).symm.trans (b.right_inv h2)
    rw [h3,u.right_inv h1,ha]
    exact ⟨u.map_target (ha w ▸ h1),rfl⟩
  rintro ⟨hz,h⟩
  have h1 : a w = u z.val := (ha w).trans h.symm
  have h2 : u.symm (a w) = z.val := (congrArg u.symm h1).trans (u.left_inv hz)
  have h3 : u.symm (a w) ∈ b.target := by rw [h2,hbt];exact z.property
  refine ⟨⟨⟨show w ∈ a.source from has.symm ▸ mem_univ _,show a w ∈ u.target from h1.symm ▸ u.map_source hz⟩,h3⟩,?_⟩
  change b.symm (u.symm (a w)) = z
  rw [h2,hbl]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
