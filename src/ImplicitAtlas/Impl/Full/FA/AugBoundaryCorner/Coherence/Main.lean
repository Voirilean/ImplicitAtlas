import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Coherence.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Main

/-!
# Iterated boundary orientations at corners commute with products and faces
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Coherence

theorem proved : ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence.CornerCoherenceProdStatement ∧
    ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence.CornerCoherenceFaceStatement :=
  ⟨ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.proved ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.proved, ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.proved⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Coherence
end
