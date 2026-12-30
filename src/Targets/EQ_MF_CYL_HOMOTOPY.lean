import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_CYL_HOMOTOPY :
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
      (f g : C(X, Z)) (F : C(X × unitInterval, Z)),
      (∀ x, F (x, 0) = f x) → (∀ x, F (x, 1) = g x) →
      let post := fun (a : C(X, Z)) (n : ℕ) =>
        show mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z n from
        DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain Y.toFaceIndex Z n)
          (fun p => DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n)
            (fun r => MFOr Y.toFaceIndex r.1.1) ⟨⟨p.1.1, a.comp p.1.2⟩, p.2⟩)
      ∃ H : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z (n + 1),
        (mfDiff Y.toFaceIndex Z 0).comp (H 0) = post g 0 - post f 0 ∧
        ∀ n, (mfDiff Y.toFaceIndex Z (n+1)).comp (H (n+1)) +
          (H n).comp (mfDiff Y.toFaceIndex X n) = post g (n+1) - post f (n+1) :=
  @ImplicitAtlas.Full.EQ.MFCylHomotopy.proved
