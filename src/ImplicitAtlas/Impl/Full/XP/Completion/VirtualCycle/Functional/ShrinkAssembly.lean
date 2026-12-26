import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkAssembly.Basic

/-!
Pardon, arXiv:1309.2370v6, Lemma 5.2.2: the finite formula (5.1.1) is preserved by shrinking
the charts.

The finite formula is stated on the subatlas indexed by all of `ι`.  A shrinking of `A`
induces a shrinking of that subatlas, and shrinking it gives the subatlas of the shrunken
atlas.  The core statement for this induced shrinking (taken as a hypothesis) then gives
the data of the finite formula on the shrunken side, with the same trace.
-/
open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem shrinkAssembly :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (κ : Type) [DecidableEq κ]
      [Fintype κ] (d : ℤ) (B : GA.Atlas X κ d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable B →
      ∀ e : GA.ChartIdentification B R O, GA.CompatibleIdentification B R O e →
      ∀ (Sh : GA.Shrinking B) (hv : GA.ShrinkValid Sh)
        (e' : GA.ChartIdentification (B.shrink Sh hv) R O),
        GA.CompatibleIdentification (B.shrink Sh hv) R O e' → FramesShrink B R O Sh hv e e' →
      ∀ (u : GA.NormalProductLaws B R)
        (j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary))
        (c : ((virtualRel B R h).obj (fullSupport X)).homology d ≃ₗ[R]
          HA.compactCechH (orientationComplex O B.boundary) d),
        IsRelativeOrientationIdentification B R h O u e j →
        comparisonSquare (virtualRel B R h) (orientationComplex O B.boundary) j d c →
        ∃ (u' : GA.NormalProductLaws (B.shrink Sh hv) R)
          (j' : HA.KArrow (HA.degreeZero (virtualRel (B.shrink Sh hv) R h))
            (orientationComplex O B.boundary))
          (c' : ((virtualRel (B.shrink Sh hv) R h).obj (fullSupport X)).homology d ≃ₗ[R]
            HA.compactCechH (orientationComplex O B.boundary) d),
          IsRelativeOrientationIdentification (B.shrink Sh hv) R h O u' e' j' ∧
          comparisonSquare (virtualRel (B.shrink Sh hv) R h) (orientationComplex O B.boundary)
            j' d c' ∧
          ∀ v : HA.compactCechH (orientationComplex O B.boundary) d,
            virtualPushClass (B.shrink Sh hv) R h (c'.symm v) =
              virtualPushClass B R h (c.symm v)) →
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh)
        (e' : GA.ChartIdentification (A.shrink Sh hv) R O),
        GA.CompatibleIdentification (A.shrink Sh hv) R O e' → FramesShrink A R O Sh hv e e' →
      ∀ (hS : GA.CoversBy A ↑(Finset.univ : Finset ι))
        (hS' : GA.CoversBy (A.shrink Sh hv) ↑(Finset.univ : Finset ι))
        (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
        finiteFormula A R h O e Finset.univ hS v →
          finiteFormula (A.shrink Sh hv) R h O e' Finset.univ hS' v) := by
  intro core X _ _ _ ι _ _ d A R _ h O hA e he Sh hv e' he' hframes hS hS' v hfin
  obtain ⟨hvr, u, j, c, τ, hj, hsq, hτ, hvv⟩ := hfin
  have hvr' : GA.RestrictionValid (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι) :=
    GA.restrictionValid_of_isSubatlas _ hS'
  have hvS : GA.ShrinkValid
      (shrinkAssemblyShrinking A (↑(Finset.univ : Finset ι) : Set ι) hvr Sh) := hvr'
  have hloc : GA.LocallyOrientable
      (A.restrict (↑(Finset.univ : Finset ι) : Set ι) hvr) :=
    GA.UniversalIdent.locallyOrientable_restrict hvr hA
  have heB : GA.CompatibleIdentification (A.restrict (↑(Finset.univ : Finset ι) : Set ι) hvr) R O
      (restrictFrames A (↑(Finset.univ : Finset ι) : Set ι) hvr R O e) :=
    GA.UniversalIdent.compatible_restrict hvr O e he
  have he'B : GA.CompatibleIdentification
      ((A.restrict (↑(Finset.univ : Finset ι) : Set ι) hvr).shrink
        (shrinkAssemblyShrinking A (↑(Finset.univ : Finset ι) : Set ι) hvr Sh) hvS) R O
      (restrictFrames (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι) hvr' R O e') :=
    GA.UniversalIdent.compatible_restrict hvr' O e' he'
  have hfr : FramesShrink (A.restrict (↑(Finset.univ : Finset ι) : Set ι) hvr) R O
      (shrinkAssemblyShrinking A (↑(Finset.univ : Finset ι) : Set ι) hvr Sh) hvS
      (restrictFrames A (↑(Finset.univ : Finset ι) : Set ι) hvr R O e)
      (restrictFrames (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι) hvr' R O e') := by
    intro I g inj hbd hn hg x y p p' s w
    have hn' : GA.regDim (A.shrink Sh hv) (GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I) =
        GA.regDim A (GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I) :=
      (regDim_restrict (A.shrink Sh hv) _ hvr' I).symm.trans
        (hn.trans (regDim_restrict A _ hvr I))
    have key := hframes (GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I) g inj hbd hn' hg x y
      (restrict_foot (A.shrink Sh hv) (↑(Finset.univ : Finset ι) : Set ι) hvr' p)
      (restrict_foot A (↑(Finset.univ : Finset ι) : Set ι) hvr p') s
      (obsReindex A.lab (↑(Finset.univ : Finset ι) : Set ι) I R w)
    refine eq_of_heq ((shrinkAssembly_chartPush_heq R (A.shrink Sh hv) A
      (↑(Finset.univ : Finset ι) : Set ι) hvr' hvr I g inj hbd hn hn' y _ _
      (shrinkAssembly_symm_heq (chartLine_restrict (A.shrink Sh hv)
        (↑(Finset.univ : Finset ι) : Set ι) hvr' R I y) _)).trans ?_)
    exact (heq_of_eq key).trans (shrinkAssembly_symm_heq (chartLine_restrict A
      (↑(Finset.univ : Finset ι) : Set ι) hvr R I (g y)) _).symm
  obtain ⟨u', j', c', hj', hsq', hpush⟩ :=
    core X _ d (A.restrict (↑(Finset.univ : Finset ι) : Set ι) hvr) R
      (unitsAt_restrict A (↑(Finset.univ : Finset ι) : Set ι) hvr R h) O hloc _ heB
      (shrinkAssemblyShrinking A (↑(Finset.univ : Finset ι) : Set ι) hvr Sh) hvS _ he'B hfr
      u j c hj hsq
  refine ⟨hvr', u', j', c', τ, hj', hsq', hτ, ?_⟩
  rw [hvv]
  apply LinearMap.ext
  intro a
  exact congrArg τ (hpush a).symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
end
