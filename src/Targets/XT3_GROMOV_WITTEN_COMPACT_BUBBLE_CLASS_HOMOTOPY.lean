import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
open ImplicitAtlas.Full
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_HOMOTOPY :
    ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      {f g : C(Y, Z)} (_ : ContinuousMap.Homotopic f g) (c : AN.SingHom.Homology 2 Y),
      AN.SingHom.homologyMap f 2 c = AN.SingHom.homologyMap g 2 c :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic.proved
