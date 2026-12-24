import ImplicitAtlas.Impl.Full.GA.OrientationDescent.PullbackRegression
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeSections

open ImplicitAtlas.Full.GA
open ImplicitAtlas.Full.GA.PullbackCounterexample

theorem verify_pullback_section_correction :
  LocallyOrientable coverAtlas ∧ firstSheet.chart ≠ secondSheet.chart ∧
  (∀ {R : Type} [CommRing R] (O : OrientationSystem Unit R)
    (a b : O.fiber ()), a ≠ b →
    ∃ s : ∀ z : RegularZero coverAtlas I₁, O.fiber ((fun _ : RegularZero coverAtlas I₁ => ()) z),
      IsPulledBackSection O (fun _ : RegularZero coverAtlas I₁ => ()) s ∧
      ¬ LegacyPulledBackSection O (fun _ : RegularZero coverAtlas I₁ => ()) s) :=
  ⟨coverLocallyOrientable, distinctSheets, fun O a b h => actualAtlasSheetRegression O a b h⟩
