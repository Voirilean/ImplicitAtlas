import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_SURFACE_LOCAL :
    ∀ S : AN.NormalizingSurface,
    ∀ z : S.carrier, (AN.localOrientationClasses S z).Subsingleton :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic.proved
