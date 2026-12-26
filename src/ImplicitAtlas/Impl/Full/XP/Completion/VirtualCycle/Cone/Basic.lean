import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Basic

/-!
Pardon Theorem 4.3.4 and Proposition 4.4.2: conjuncts 5 and 6 of
`ImplicitAtlas.Full.VA.VirtualCycle`, assembled from the two completed parts
`Cone.LongExact.proved` (virtual cone and boundary long exact sequence) and
`Cone.Pair.proved` (pair sequence for orientation data on `X` and `∂X`).
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

/-- Conjuncts 5 and 6 of the virtual cycle statement. -/
theorem proved :
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
      Nonempty (VirtualCone A R h) ∧
      ∀ φ : VirtualCone A R h, VirtualLongExactStatement (A := A) (R := R) (h := h) (φ := φ)) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
        (he := he) (eb := eb) (heb := heb) (h := h)) :=
  And.intro @LongExact.proved @Pair.proved

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
