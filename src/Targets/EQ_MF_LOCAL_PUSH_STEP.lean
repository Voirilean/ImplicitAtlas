import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFLocalPush.Main
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic
import ImplicitAtlas.Impl.Full.VA.PartialExtension.Weight
import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_LOCAL_PUSH_STEP :
  ∀ {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
    {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
    (geom : FA.AugmentedFlow.AugmentationData Ab R)
    {I : Type} (Y : MFSet I) {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (M : MFAtlasAssembly (FA.AugmentedFlow.closedA geom t h) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u))
    (N : MFAtlasAssembly (FA.AugmentedFlow.closedA geom t i) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u'))
    (O : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u).atlas.lab Finset.univ)
    (O' : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u').atlas.lab Finset.univ)
    (p : MFLocalPush M O) (p' : MFLocalPush N O'),
    let j := fun a => FA.restrIdx (D := D) (Abar := Ab.index) (t := t)
      (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := D) (Abar := Ab.index) (t := t)
      (s := u') (s' := u) r
    ∀ (F : MFAtlasStep (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := M) (tgt := N) (j := j) (hj := hj)
        ((s.codim : ℤ) - (s'.codim : ℤ))
        (step := fun U V hUV => CellSteps.transStep geom h i l r Y U V hUV j hj
          (fun _ => rfl)))
      (G : FixedStepFormula (δ := 0)
        (L := (Ab.atlas t u).atlas.lab) (L' := (Ab.atlas t u').atlas.lab)
        (step := CellSteps.transObsStep geom h i l r Y)
        (M := O.raw) (N := O'.raw) (act := O.act) (act' := O'.act)
        (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
        (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ)),
      FA.AugmentedFlow.shiftMap
        (totalAt (A := FA.AugmentedFlow.closedA geom t h)
          (A' := FA.AugmentedFlow.closedA geom t i)
          (units := geom.units t u) (units' := geom.units t u')
          (src := M) (tgt := N) (j := j) (hj := hj)
          (δ := (s.codim : ℤ) - (s'.codim : ℤ))
          F (s.codim : ℤ) (s'.codim : ℤ) (by ring)) (-t.vdim) ≫
        FA.AugmentedFlow.translateShift N.virtualRel t.vdim (s'.codim : ℤ)
          ((Ab.atlas t u').baseStrata.dim ⟨s',i⟩)
          (by rw [Ab.baseStrata_eq]; exact D.stratification_dim t s') ≫
        p'.push =
      FA.AugmentedFlow.translateShift M.virtualRel t.vdim (s.codim : ℤ)
          ((Ab.atlas t u).baseStrata.dim ⟨s,h⟩)
          (by rw [Ab.baseStrata_eq]; exact D.stratification_dim t s) ≫
        p.push ≫ G.comp ≫ (shiftCxZeroIso O'.cx).hom :=
  @ImplicitAtlas.Full.EQ.MFLocalPushStep.local_push_step
