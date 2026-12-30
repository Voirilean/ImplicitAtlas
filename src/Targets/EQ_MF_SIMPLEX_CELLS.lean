import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.Main

open ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_SIMPLEX_CELLS : SimplexMFSetValid :=
  ImplicitAtlas.Full.EQ.MFSimplex.Cells.simplexMFSetValid
