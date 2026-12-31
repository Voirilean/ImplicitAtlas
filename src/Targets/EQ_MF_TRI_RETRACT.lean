import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriRetract.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_TRI_RETRACT :
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
      ∀ (X : Type) [TopologicalSpace X],
        ∃ (H : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X (n+1))
          (R : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex X n),
          R 0 = LinearMap.id + (mfDiff Y.toFaceIndex X 0).comp (H 0) ∧
          (∀ n, R (n+1) = LinearMap.id + (mfDiff Y.toFaceIndex X (n+1)).comp (H (n+1))
            + (H n).comp (mfDiff Y.toFaceIndex X n)) ∧
          (∀ n, LinearMap.range (R n) ≤ LinearMap.range (mfPush X φ n)) ∧
          (∀ n, (R n).comp (mfPush X φ n) = mfPush X φ n) :=
  @ImplicitAtlas.Full.EQ.MFTriRetract.proved
