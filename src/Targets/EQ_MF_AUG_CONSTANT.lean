import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFAugConstant.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_AUG_CONSTANT :
  ∀ {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X),
    let S := fun n => Submodule.span ℤ
      {x : augmentedChain Y A X n | ∃ g : AugmentedGenN Y A X n,
        (∀ (m : Y.toFaceIndex.cell g.1.i) (v w : (a : A) → mfSimplex (g.1.k a)),
          g.1.f (m, v) = g.1.f (m, w)) ∧
        x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenN Y A X n)
          (fun p => AugmentedOr Y A X p.1) g)}
    (∀ n (z : augmentedTotalCycles h n), z.val ∈ S n →
      ∃ w : mfCycles Y.toFaceIndex X n,
        z.val - augZero Y A X n w.val ∈ augmentedTotalBoundaries h n) ∧
    (∀ n (w : mfCycles Y.toFaceIndex X n) (x : augmentedChain Y A X (n+1)),
      x ∈ S (n+1) → augmentedTotalDiff h n x = augZero Y A X n w.val →
      w.val ∈ mfBoundaries Y.toFaceIndex X n) :=
  @ImplicitAtlas.Full.EQ.MFAugConstant.proved
