import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalProduct
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.CentralCoordinates
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalPair
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.FiniteCover

/-!
# Matched product charts over a compact part of the smooth locus of a nodal central fibre

This is the cover / transition part of Kodaira–Spencer completeness at nodal fibres, away from the
nodes (Deligne–Mumford 1969 §1, Lemmas (1.3), (1.4); Kodaira–Spencer 1958).

* `exists_product_chart_at_smooth` (`LocalProduct.lean`): at a smooth point `x ∉ nodes` of the
  fibre over `b`, the projection is a holomorphic submersion, so the inverse function theorem gives
  a holomorphic product chart adapted to the marked sections.
* `exists_local_normalization_param` and `centralCoordinateChange_smooth_point`
  (`CentralCoordinates.lean`): a product chart at a smooth point of the central fibre induces a
  local biholomorphism from a disc of the normalization surface to `ℂ`; comparing the charts on
  `F` and `Q` through `e` gives a biholomorphism `h` of discs matching the central coordinates.
* `existsMatchedPair_nodal` (`LocalPair.lean`): matched unit product charts of `F` and `Q` at
  corresponding smooth points `x` and `e x` of isomorphic central fibres, with matched central
  coordinates and adapted to the marks.
* `exists_matched_charts_nodal` (`FiniteCover.lean`): compactness of the image of
  `K ∪ {marks}` produces finitely many such charts whose radius `1/2` discs cover `K`, whose base
  domains are intersected, and such that each mark is the zero section of one chart and avoids all
  other chart domains.
-/
