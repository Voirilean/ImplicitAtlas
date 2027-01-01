import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.NodeField
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Cover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Unique

/-!
# The central kernel of the atlas family

Every kernel vector of the linearized operator at the centre of the family is smooth on the
normalization of the central curve, and it is determined by its values on the compact part.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {I : Context} {g : G I} {w : W g}

/-- Every kernel vector at the centre is smooth. -/
lemma centralSmooth (hg : g.Good) (hw : w.Good) : CentralSmooth w := by
  intro κ z₀
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases cover_cases hg z₀ with ⟨i, y₀, hy₀, rfl⟩ | ⟨j, b, y₀, hy₀, rfl⟩ | ⟨j, hν⟩
  · exact core_smooth hg hw κ i hy₀
  · exact cyl_smooth hg hw κ j b (lt_trans (by norm_num) hy₀)
  · exact node_smooth hg hw κ (((hg.2.2.1.2 0 h0Ω).1 _).2 ⟨j, rfl, hν⟩)

namespace Basic

/-- The central kernel is smooth and determined by its values on the compact part. -/
theorem proved : UniqueContinuation → CentralKernel := fun hUC _ _ _ hg hw =>
  ⟨centralSmooth hg hw, centralUnique hUC hg hw (centralSmooth hg hw)⟩

end Basic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
