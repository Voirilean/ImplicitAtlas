import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_ENLARGE :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
        ∀ (S T : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)) (hT : GA.CoversBy A (↑T : Set ι)),
          S ⊆ T →
          ∀ v w : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R,
            finiteFormula A R h O e S hS v → finiteFormula A R h O e T hT w → v = w :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlargement
