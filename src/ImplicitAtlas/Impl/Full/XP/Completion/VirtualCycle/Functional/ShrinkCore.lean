import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Point
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

/-!
# Shrinking the atlas preserves the virtual class formula

Pardon, Lemma 5.2.2. The inclusions of the deformation spaces of a shrunken atlas give a morphism
of relative virtual cochains which commutes with the obstruction projection, and pulls an
orientation identification of the original atlas back to one of the shrunken atlas. The comparison
with compactly supported Čech cohomology of the two atlases therefore agrees.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- The comparison of the degree-zero cohomology presheaf is injective, by purity. -/
theorem Shc.coefficient_zeroArrow_injective {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt B.lab R) (O : GA.OrientationSystem X R)
    (hlo : GA.LocallyOrientable B) (u : GA.NormalProductLaws B R)
    (e : GA.OrientationIdentification B R O) (he : GA.CompatibleIdentification B R O e) (q : ℤ) :
    Function.Injective (HA.coefficient (HA.zeroArrow (virtualRel B R h)) q) := by
  classical
  obtain ⟨θd, hdesc, θ, hdiag, hcont, hcompat⟩ := stalk_data B R h O hlo u e he
  obtain ⟨loc, hzr, hval, hcr⟩ := loc_data B R h O hlo θ hcont hcompat
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d B R h hlo
  have hUc : HA.gluingCover B.regularImage := AbsoluteRelative.regular_cover B
  have hS : ∀ I J x, x ∈ outsideFoot B I J ∪ B.boundary ↔
      x ∈ B.boundary ∨ x ∉ B.regularImage I ∩ B.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm]
  have hF : HA.pureKDiagram (AbsoluteRelative.relK B R h) := fun I J hIJ => (hP I J hIJ).1
  let E := relGluing B R h O hUc loc hzr hcr hS
  obtain ⟨hpure, -, -, -⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O B.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O B.boundary) (AbsoluteRelative.relK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  have hcomp : HA.comparison (virtualRel B R h) :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X _ hpure
  exact (hcomp q).2.2.1

/-- Lemma 5.2.2: the virtual push class through the orientation comparison does not change when
the atlas is shrunk. -/
theorem shrinkCore :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (κ : Type) [DecidableEq κ]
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
              virtualPushClass B R h (c.symm v) := by
  intro X _ _ _ κ _ _ d B R _ h O hlo e he Sh hv e' he' hF u j c hj hsq
  have u' : GA.NormalProductLaws (B.shrink Sh hv) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws κ X d
      (B.shrink Sh hv) R
  have hlo' : GA.LocallyOrientable (B.shrink Sh hv) := Functional.Shr.locallyOrientable_shrink hlo
  let j' := HA.KArrow.comp (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) j
  have hj' : Shc.PointFormula (B.shrink Sh hv) R h O u' e' j' :=
    Shc.formula_shrink Sh hv R h O u u' e e' hF j hj.2
  have at' := atlas_identification (B.shrink Sh hv) R h O hlo' u' e' he'
  obtain ⟨j₀, hj₀, -⟩ := at'.1
  have ej : j' = j₀ :=
    Shc.formula_unique (B.shrink Sh hv) R h O u' e' hlo' he' j' j₀ hj' hj₀.2 hj₀.1
  have hIR : IsRelativeOrientationIdentification (B.shrink Sh hv) R h O u' e' j' := by
    rw [ej]; exact hj₀
  obtain ⟨c', hc', -⟩ := at'.2 j' hIR
  refine ⟨u', j', c', hIR, hc', fun v => ?_⟩
  have key : ∀ z, c' z = c ((HomologicalComplex.homologyMap
      ((Shc.phi Sh hv R h).app (fullSupport X)) d).hom z) := by
    intro z
    obtain ⟨w', h1', h2'⟩ := hc' z
    obtain ⟨w, h1, h2⟩ := hsq ((HomologicalComplex.homologyMap
      ((Shc.phi Sh hv R h).app (fullSupport X)) d).hom z)
    have hw : HA.coefficient (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) d w' = w := by
      apply Shc.coefficient_zeroArrow_injective B R h O hlo u e he d
      have a1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) (HA.zeroArrow (virtualRel B R h)) d) w'
      have a2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.zeroArrow (virtualRel (B.shrink Sh hv) R h))
        (HA.CompactCech.truncKMap (Shc.phi Sh hv R h)) d) w'
      rw [ImplicitAtlas.Full.EQ.zeroArrow_natural] at a1
      have b1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (Shc.phi Sh hv R h) (HA.truncArrow (virtualRel B R h)) d)
        (HA.augment (virtualRel (B.shrink Sh hv) R h) d z)
      have b2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.truncArrow (virtualRel (B.shrink Sh hv) R h))
        (HA.CompactCech.truncKMap (Shc.phi Sh hv R h)) d)
        (HA.augment (virtualRel (B.shrink Sh hv) R h) d z)
      rw [ImplicitAtlas.Full.EQ.truncArrow_natural] at b1
      rw [LinearMap.comp_apply] at a1 a2 b1 b2
      refine a1.symm.trans (a2.trans ?_)
      rw [h1', h1, ← b2, b1, ImplicitAtlas.Full.EQ.augment_natural]
    rw [← h2', ← h2, ← hw]
    exact LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroKMap (Shc.phi Sh hv R h)) j d) w'
  rw [Shc.virtualPushClass_phi]
  refine congrArg _ (c.injective ?_)
  rw [c.apply_symm_apply, ← key]
  exact c'.apply_symm_apply v

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
