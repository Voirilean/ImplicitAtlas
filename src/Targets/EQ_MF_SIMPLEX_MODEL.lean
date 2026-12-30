import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_SIMPLEX_MODEL : ∃ Δ : MFSet ℕ, Nonempty (SimplexFrame Δ) :=
  ImplicitAtlas.Full.EQ.MFSimplex.exists_frame

theorem verify_EQ_MF_SIMPLEX_MODEL_isModel : ∃ Δ : MFSet ℕ, IsSimplexModel Δ.toFaceIndex :=
  ImplicitAtlas.Full.EQ.MFSimplex.exists_simplexModel
