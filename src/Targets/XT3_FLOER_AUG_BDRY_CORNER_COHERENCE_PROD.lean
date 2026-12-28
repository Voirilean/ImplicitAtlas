import ImplicitAtlas.Specs.Full.FA.AugCornerChart
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.Main

open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

theorem verify_XT3_FLOER_AUG_BDRY_CORNER_COHERENCE_PROD (h : ProdChartIndependenceStatement) : CornerCoherenceProdStatement :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.proved h
