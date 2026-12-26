import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.LowProjChain
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Sheaf
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Vertex
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Gen
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Data
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Start
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Interior
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Compare
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.QI
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.RelAbs
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqChain
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqCorner
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Anticommute
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Support
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqPoint
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqMain

/-!
# Pardon, Proposition 6.2.3 and the statements of §6.2
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

theorem proved :
    ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
    CoboundaryAnticommute (SA := SA) ∧
    ∀ (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R),
    StratumSquareZeroStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
    StratumSupportStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
    ∀ F : StratumFrames SA,
    StratumQuasiIsoStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) ∧
    StratumOrientationSquareStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) := by
  intro X S _ _ _ _ _ ι _ _ d SA
  refine ⟨coboundaryAnticommute (SA := SA), fun hv R _ h => ⟨fun hA K q x =>
    stratumD_sq SA hv R h K hA q x, stratumSupport (SA := SA) (hv := hv) (R := R) (h := h),
    fun F => ⟨stratumQuasiIso SA hv R h F, orientationSquare SA hv R h F⟩⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
