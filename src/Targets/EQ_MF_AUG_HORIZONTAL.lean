import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFAugHorizontal.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_AUG_HORIZONTAL_sq {I : Type} (Y : MFSet I) (A : Type) [LinearOrder A]
    (X : Type) [TopologicalSpace X] (n : ℕ) :
    (augmentedHorizDiff Y A X n).comp (augmentedHorizDiff Y A X (n + 1)) = 0 :=
  ImplicitAtlas.Full.EQ.MFHoriz.augmentedHorizDiff_sq Y A X n

theorem verify_EQ_MF_AUG_HORIZONTAL_anticomm {I : Type} (Y : MFSet I) (A : Type) [LinearOrder A]
    (X : Type) [TopologicalSpace X] (n : ℕ) :
    (augmentedDiff Y A X n).comp (augmentedHorizDiff Y A X (n + 1)) +
      (augmentedHorizDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0 :=
  ImplicitAtlas.Full.EQ.MFHoriz.augmented_anticomm Y A X n

theorem verify_EQ_MF_AUG_HORIZONTAL_exists {I : Type} (Y : MFSet I) (A X : Type)
    [TopologicalSpace X] [o : LinearOrder A]
    (hv : ∀ n, (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0) :
    ∃ h : AugmentedHorizontal Y A X, h.indexOrder = o :=
  ImplicitAtlas.Full.EQ.MFHoriz.exists_augmentedHorizontal Y A X hv

theorem verify_EQ_MF_AUG_HORIZONTAL_relative {I I' : Type} (Y : MFSet I) (Y' : MFSet I')
    (A X : Type) [TopologicalSpace X] (X' : Set X)
    (φ : Y'.toFaceIndex.Hom Y.toFaceIndex) (hφ : φ.Valid) (h : AugmentedHorizontal Y A X) :
    Nonempty (AugmentedRelativeHorizontal Y Y' A X X' φ h) :=
  ImplicitAtlas.Full.EQ.MFHoriz.nonempty_relative Y Y' A X X' φ hφ h
