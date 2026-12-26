import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_STRATUM_TOTAL :
    ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
    CoboundaryAnticommute (SA := SA) ∧
    ∀ (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R),
    StratumSquareZeroStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
    StratumSupportStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
    ∀ F : StratumFrames SA,
    StratumQuasiIsoStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) ∧
    StratumOrientationSquareStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.proved
