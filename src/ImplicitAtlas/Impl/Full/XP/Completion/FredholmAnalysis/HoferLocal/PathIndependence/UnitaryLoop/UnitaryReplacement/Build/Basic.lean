import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryBuild
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Local.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Field.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.Basic

open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Build

theorem proved : FloerSmoothLoopToUnitary := by
  intro T p q k δ m hm endCut u hu
  obtain ⟨U⟩ := Local.proved T p q m.stage.path
  obtain ⟨F⟩ := Field.proved T p q k δ m hm endCut u hu U
  exact Family.proved T p q k δ m hm endCut u hu F

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Build
