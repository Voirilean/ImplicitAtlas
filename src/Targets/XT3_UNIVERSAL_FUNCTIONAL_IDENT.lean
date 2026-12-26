import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_IDENT :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
        ∀ (S : Finset ι) (hv : GA.RestrictionValid A (↑S : Set ι))
          (u : GA.NormalProductLaws (A.restrict (↑S : Set ι) hv) R),
          (∃! j : HA.KArrow (HA.degreeZero (virtualRel (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h))) (orientationComplex O A.boundary),
            IsRelativeOrientationIdentification (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h) O u
              (restrictFrames A (↑S : Set ι) hv R O e) j) ∧
          ∀ j : HA.KArrow (HA.degreeZero (virtualRel (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h))) (orientationComplex O A.boundary),
            IsRelativeOrientationIdentification (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h) O u
              (restrictFrames A (↑S : Set ι) hv R O e) j →
            ∃! c : ((virtualRel (A.restrict (↑S : Set ι) hv) R
                (unitsAt_restrict A (↑S : Set ι) hv R h)).obj (fullSupport X)).homology d ≃ₗ[R]
                HA.compactCechH (orientationComplex O A.boundary) d,
              comparisonSquare (virtualRel (A.restrict (↑S : Set ι) hv) R
                (unitsAt_restrict A (↑S : Set ι) hv R h)) (orientationComplex O A.boundary) j d c :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.identification
