import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseTopology.VersalBaseIsOpenMap

open ImplicitAtlas.Full ImplicitAtlas.Full.DM

theorem verify_PRC02A2_OPEN (g n : ℕ) (P : CurvePatch g n) (hP : VersalPatch P) :
    @IsOpenMap P.B (StableClasses g n) P.topB (ImplicitAtlas.Full.WT.dmTopology g n) P.base :=
  ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.versalBase_isOpenMap g n P hP
