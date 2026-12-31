import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFAugTotal.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_AUG_TOTAL :
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X) (n : ℕ),
      ∃ e : mfHomology Y.toFaceIndex X n ≃ₗ[ℤ] augmentedTotalHomology h n,
        ∀ z : mfCycles Y.toFaceIndex X n, ∃ w : augmentedTotalCycles h n,
          w.val = augZero Y A X n z.val ∧ e (Submodule.mkQ _ z) = Submodule.mkQ _ w :=
  @ImplicitAtlas.Full.EQ.MFAugTotal.proved
