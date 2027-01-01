import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.OrbitChart.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 带有限群的加厚族存在（轨道图卡） -/
theorem verify_XT3_GW_ATLAS_ORBIT_CHART :
    ∀ (atlas : ThickeningAtlas), atlas.Holomorphic →
      ∀ (g n r : ℕ) (hr : markedRange g n r) (A : DM.StableMarked g (n + r)),
        ∃ (F : ThickeningFamily g n r)
          (_ : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
          (m₀ : F.M), Nonempty (MarkedCurve.Iso A.val (F.obj m₀).val) :=
  @ImplicitAtlas.Impl.Full.GW.OrbitChart.Main.proved
