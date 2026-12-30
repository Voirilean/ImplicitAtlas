import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFSatExtendHom.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_SAT_EXTEND_HOM :
  ∀ {K J I : Type} (U : MFSet K) (V : MFSet J) (Y : MFSet I),
    Y.toFaceIndex.IsSaturated →
    ∀ (u : U.toFaceIndex.Hom V.toFaceIndex)
      (f : U.toFaceIndex.Hom Y.toFaceIndex),
      u.Valid → Function.Injective u.toFun → f.Valid →
      ∃ ψ : V.toFaceIndex.Hom Y.toFaceIndex,
        ψ.Valid ∧ FaceIndex.Hom.comp ψ u = f :=
  @ImplicitAtlas.Full.EQ.MFSatExtendHom.proved
