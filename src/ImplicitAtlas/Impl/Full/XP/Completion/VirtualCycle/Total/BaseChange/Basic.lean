import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.Basic

/-!
# Pardon, end of Definition 4.2.7: compatibility with any change of coefficient ring

The partial comparisons, their passage to the homotopy colimits and the compatibility with
enlargement of sub-atlases are assembled into `VirtualBaseChangeStatement`.
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

noncomputable section

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange

theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R), VirtualBaseChangeStatement A R h := by
  intro X _ _ _ ι _ _ d A R _ h T _ _
  obtain ⟨p⟩ := Partial.proved A R h T
  obtain ⟨b, -⟩ := Hocolim.proved A R h T p
  exact ⟨⟨b, fun S _ g u => Enlarge.proved A R h T S g u b⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange

end
