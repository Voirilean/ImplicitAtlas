import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Comparison
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main

noncomputable section
open scoped Manifold Topology
open Filter

namespace ImplicitAtlas.Full.GW.Vertical

/-- 中心自同构平凡时，切片附近每个稳定代表的自同构都平凡 -/
theorem verify_XT3_GW_REG_SLICE_TRIVIAL_AUT :
    ∀ {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
      {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
      {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
      (a : StableThickened J β α) (S : Slice a.val),
      atlas.Holomorphic → S.Assembled →
      (∀ e ∈ thickAut a.val, e = Equiv.refl _) →
      ∀ hc : S.center.IsModuliPoint S.input,
      ∀ᶠ t in 𝓝 (⟨S.center, hc⟩ : S.Solutions),
        ∀ b : StableThickened J β α, S.Same t b.classOf →
          ∀ e ∈ thickAut b.val, e = Equiv.refl _ :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main.proved

end ImplicitAtlas.Full.GW.Vertical
end
