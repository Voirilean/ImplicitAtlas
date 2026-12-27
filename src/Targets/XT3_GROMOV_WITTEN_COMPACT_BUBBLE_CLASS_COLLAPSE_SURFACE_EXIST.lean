import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_SURFACE_EXIST :
    ∀ S : AN.NormalizingSurface,
    ∃ c : AN.SingHom.Homology 2 S.carrier, AN.IsFundamentalClass S c :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic.proved
