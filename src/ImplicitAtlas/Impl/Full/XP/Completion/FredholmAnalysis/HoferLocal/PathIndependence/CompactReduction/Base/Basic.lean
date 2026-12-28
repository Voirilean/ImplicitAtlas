import ImplicitAtlas.Specs.Full.XP.HoferLocalCompactReduction

/-!
# Basepoint of the operator path of a `FloerUnitaryLoop`

Proves `FloerUnitaryLoopBasepoint`: for every `L : FloerUnitaryLoop m`,
`(L.path 0).val = m.op`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.Base

open ImplicitAtlas.Full.EL

theorem proved : FloerUnitaryLoopBasepoint := by
  intro T p q k δ m L
  rw [L.path.source]
  ext v
  simp [conjugated]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.Base
