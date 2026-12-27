import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassUnique.Basic

/-!
# Pardon Lemma 5.2.4: `δ^∨ [X]^vir = [∂X]^vir`

The sign is the library's `(-1)^(d-1)`.  Existence of a connecting class with the stated value
(`ClassExist`) and uniqueness of connecting classes (`ClassUnique`) combine to the statement for
every connecting class.
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Class

theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      BoundaryClassStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
        (e := e) (he := he) (eb := eb) (heb := heb) := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo v w hv hw a a' b b' hpush hconn hheq
  obtain ⟨b₀, hb₀, hval⟩ :=
    ClassExist.proved A R h O hb Obd e he eb heb hlo v w hv hw a a' hpush
  have hbb : b = b₀ :=
    ClassUnique.proved A R h O hb Obd e he eb heb hlo (d - 1) a' b b₀ hconn hb₀
  subst hbb
  exact hval b' hheq

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Class
