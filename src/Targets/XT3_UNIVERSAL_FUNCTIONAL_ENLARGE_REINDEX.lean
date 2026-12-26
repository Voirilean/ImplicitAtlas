import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_ENLARGE_REINDEX :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
        ∀ (S T : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)), S ⊆ T →
          ∀ (hv : GA.RestrictionValid A (↑T : Set ι))
            (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
            finiteFormula A R h O e S hS v →
              ∃ hS' : GA.CoversBy (A.restrict (↑T : Set ι) hv)
                  (↑(S.subtype (fun a => a ∈ (↑T : Set ι))) : Set ↥(↑T : Set ι)),
                finiteFormula (A.restrict (↑T : Set ι) hv) R
                  (unitsAt_restrict A (↑T : Set ι) hv R h) O
                  (restrictFrames A (↑T : Set ι) hv R O e)
                  (S.subtype (fun a => a ∈ (↑T : Set ι))) hS' v :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlargementReindex
