import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.CylChain

/-!
# Linearization formula on open cylinders in the node frame (Pardon B.5, B.7.2–3)

Combines interior Sobolev differentiability (`FieldReg`), the smooth node-frame multiplier
`neckR` (`NodeMap`), and cylinder-coordinate differentiation of `ResidueAt` (`CylChain`)
to prove `ImplicitAtlas.Full.GW.AtlasFamilyNeck.Linearization`.
-/

noncomputable section
open scoped Topology
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.Basic

/-- Main theorem proving `ImplicitAtlas.Full.GW.AtlasFamilyNeck.Linearization`. -/
theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyNeck.Linearization := by
  intro I g w σ hg hw _ _
  refine ⟨neckR g, fun j => ⟨neckR_zero g j, contDiffOn_neckR hg j⟩, ?_⟩
  obtain ⟨_, r, _, hr_pos, hemb⟩ := hw.2.2.2.2.1
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ, hemb, hw.2.2.2.2.2] with p hp hEmb ⟨hSp, hEq, _, _, _⟩
  intro ξ j b y hy
  have hf_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ξ) j b) y :=
    differentiableAt_neckField hg hp (hSp.2.2.1 ξ) j b hy
  have hx_diff : DifferentiableAt ℝ (position g p j b) y :=
    differentiableAt_position hg hp j b hy
  refine ⟨hf_diff, ?_⟩
  have hdom : ∀ᶠ s : ℝ in 𝓝 0, s • ξ ∈ w.dom p := by
    have hcont : Continuous (fun s : ℝ => ‖s • ξ‖) :=
      (continuous_id.smul continuous_const).norm
    have hlt : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ‖s • ξ‖ < r := by
      have h0 : ‖(0 : ℝ) • ξ‖ < r := by simpa using hr_pos
      exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hlt] with s hs
    exact (hEmb (s • ξ)).1 hs.le
  have hres : ∀ᶠ s : ℝ in 𝓝 0, w.ResidueAt p (s • ξ) ((w.f p).F (s • ξ)) :=
    hdom.mono fun s hs => hEq.1 (s • ξ) hs
  have hreg : ((g.D.norm p).ν (g.c.cyl p j b y)).val ∈ g.D.reg :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y (interior_subset_wide hy)).2.1
  have hder : ∀ v : ℂ,
      HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (s • ξ)) (g.c.cyl p j b y) v)
        (w.form p ((w.f p).D ξ) (g.c.cyl p j b y) v) 0 :=
    fun v => hEq.2.2.2 ξ (g.c.cyl p j b y) hreg v
  exact neckForm_linearization hg w hp ξ j b hy hres hder hf_diff hx_diff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.Basic
