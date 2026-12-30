import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFSquareZero.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_SQUARE_ZERO : ImplicitAtlas.Full.EQ.MFSquareZero :=
  ImplicitAtlas.Full.EQ.MFSquare.mfSquareZero

theorem verify_EQ_MF_SQUARE_ZERO_augmented {I : Type} (Y : MFSet I) (A X : Type)
    [TopologicalSpace X] (n : ℕ) :
    (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0 :=
  ImplicitAtlas.Full.EQ.MFSquare.augmentedDiff_sq Y A X n
