import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic

noncomputable section
open ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_WELLPOSED_FACE :
    FaceOrientationWellPosed :=
  @ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved

end
