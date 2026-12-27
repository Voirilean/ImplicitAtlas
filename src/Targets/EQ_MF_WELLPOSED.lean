import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Proof

noncomputable section
open ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_WELLPOSED :
    FaceOrientationWellPosed ∧ ProductOrientationWellPosed :=
  ImplicitAtlas.Full.EQ.MFWellPosed.proved

end
