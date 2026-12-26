import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental.Basic

/-!
Pardon §§4.1-4.2, Def. 4.2.6-4.2.7: conjunct 1 of `ImplicitAtlas.Full.VA.VirtualCycle`, assembled
from freeness, base change, compatibility of enlargement with the obstruction pushforward and the
product of vector fundamental classes.
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total

/-- Conjunct 1 of the virtual cycle statement. -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
      VirtualTotalStatement (A := A) (R := R) (h := h) := by
  intro X _ _ _ ι _ _ d A R _ h
  exact ⟨Freeness.proved A R h, BaseChange.proved A R h,
    fun S _ g u => EnlargementPush.proved A R h S g u,
    fun S _ g => EnlargementFundamental.proved A R h S g⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total
