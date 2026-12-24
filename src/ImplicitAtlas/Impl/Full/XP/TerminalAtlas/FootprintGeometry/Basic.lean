import ImplicitAtlas.Impl.Full.GA.VirtualOrientation.FootprintCorrection

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry

/-- Pardon Def. 3.1.1(i)--(v): for a compatible footprint system the
actual kernel identification and induced quotient homeomorphism hold.
The upstream GA07 correction makes the atlas compatibility axiom explicit
on the input side; the historically false quantification is refuted in
FootprintCorrection.not_legacy. -/
theorem footprintGeometry : ImplicitAtlas.Full.GA.FootprintGeometry :=
  ImplicitAtlas.Full.GA.FootprintCorrection.corrected

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry
