import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.Basic

noncomputable section
open ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_WELLPOSED_PRODUCT :
    ProductOrientationWellPosed :=
  @ImplicitAtlas.Full.EQ.MFWellPosed.Product.proved

end
