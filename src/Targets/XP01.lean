import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Specs.Full.XP.GeneralComparison

noncomputable section
namespace ImplicitAtlas.Full.XP

example : pureComparisonAll ↔ (
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    HA.pureComparisonClaim R X) := Iff.rfl

example : atlasAndLine ↔ (
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] (d : ℤ) (A : GA.Atlas X ι d),
    GA.FiniteSubatlasExists A ∧ ∀ (R : Type) [CommRing R], GA.OrientationExists A R) := Iff.rfl

example : absoluteAndRelative ↔ (
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] [Fintype ι]
    (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    VA.pureComparison A R h) := Iff.rfl

example : universalFunctional ↔ (
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] (d : ℤ) (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
    GA.LocallyOrientable A → ∀ e : GA.ChartIdentification A R O,
    GA.CompatibleIdentification A R O e → ∃! v, VA.IsVFCWith A R h O e v) := Iff.rfl

end ImplicitAtlas.Full.XP
end
