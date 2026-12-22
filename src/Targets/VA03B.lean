import ImplicitAtlas.Specs.Full.VA.VirtualScalars

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :
    VirtualFree A R h ↔
      (∀ K : KSet X, ∀ q : ℤ,
        Module.Free R ↥(((virtualRel A R h).obj K).X q) ∧
        Module.Free R ↥(((virtualAbs A R h).obj K).X q)) := by
  exact virtualFree_iff A R h
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T] (b : VirtualBaseChange A R h T) (K : KSet X) :
    ∃ u : GA.UnitsAt A.lab T,
      Nonempty (DR.extendComplex T ((virtualRel A R h).obj K) ≅ (virtualRel A T u).obj K) ∧
      Nonempty (DR.extendComplex T ((virtualAbs A R h).obj K) ≅ (virtualAbs A T u).obj K) := by
  exact virtualBaseChange_iso A R h T b K

end ImplicitAtlas.Full.VA
end
