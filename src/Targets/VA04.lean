import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

noncomputable section
namespace ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
example : pureComparison A R h ↔ (GA.LocallyOrientable A →
    HA.pureK (virtualAbs A R h) ∧ HA.pureK (virtualRel A R h) ∧
    HA.comparison (virtualAbs A R h) ∧ HA.comparison (virtualRel A R h)) := Iff.rfl
example (F G : HA.KComplex R X) (j : HA.KArrow (HA.degreeZero F) G)
    (q : ℤ) (c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.compactCechH G q) :
    comparisonSquare F G j q c ↔
      ∀ z, ∃ w, HA.coefficient (HA.zeroArrow F) q w =
        HA.coefficient (HA.truncArrow F) q (HA.augment F q z) ∧ HA.coefficient j q w = c z :=
  Iff.rfl
example (O : GA.OrientationSystem X R) (q : ℤ) :
    Set (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (orientationComplex O A.boundary) q) :=
  relativeIdentification A R h O q

end ImplicitAtlas.Full.VA
end
