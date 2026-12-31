import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFSimplexHIso.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_SIMPLEX_HISO :
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
      ∀ (X : Type) [TopologicalSpace X] (n : ℕ),
        ∃ β, IsInducedHomologyMap φ X n β ∧ Function.Bijective β :=
  @ImplicitAtlas.Full.EQ.MFSimplexHIso.proved
