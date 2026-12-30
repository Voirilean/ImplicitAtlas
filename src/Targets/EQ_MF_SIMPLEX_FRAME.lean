import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFSimplexFrame.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_SIMPLEX_FRAME_hom (Δ : MFSet ℕ) (hΔ : IsSimplexModel Δ.toFaceIndex)
    {I : Type} (Y : MFSet I) (hY : Y.toFaceIndex.IsSaturated) :
    ∃ φ : Δ.toFaceIndex.Hom Y.toFaceIndex, φ.Valid :=
  ImplicitAtlas.Full.EQ.MFFrame.exists_hom Δ hΔ Y hY

theorem verify_EQ_MF_SIMPLEX_FRAME {I₀ I : Type} {Y₀ : MFSet I₀} (F : SimplexFrame Y₀)
    (Y : MFSet I) (hY : Y.toFaceIndex.IsSaturated) : Nonempty (SimplexFrame Y) :=
  ImplicitAtlas.Full.EQ.MFFrame.nonempty_frame F Y hY
