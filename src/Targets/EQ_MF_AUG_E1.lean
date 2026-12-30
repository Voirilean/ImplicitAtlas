import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFAugE1.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_AUG_E1 :
  AugmentedE1Statement ∧
  (∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ),
      let S := fun n => Submodule.span ℤ
        {x : augmentedChainK Y A X k n | ∃ g : AugmentedGenKN Y A X k n,
          (∀ (m : Y.toFaceIndex.cell g.1.1.i) (v w : (a : A) → mfSimplex (g.1.1.k a)),
            g.1.1.f (m, v) = g.1.1.f (m, w)) ∧
          x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenKN Y A X k n)
            (fun p => AugmentedOr Y A X p.1.1) g)}
      (∀ n (z : augmentedCyclesK Y A X k n),
        ∃ b : augmentedChainK Y A X k (n+1), z.val - augmentedDiffK Y A X k n b ∈ S n) ∧
      (∀ n (x : augmentedChainK Y A X k (n+1)), augmentedDiffK Y A X k n x ∈ S n →
        ∃ b ∈ S (n+1), augmentedDiffK Y A X k n b = augmentedDiffK Y A X k n x)) :=
  @ImplicitAtlas.Full.EQ.MFAugE1.proved
