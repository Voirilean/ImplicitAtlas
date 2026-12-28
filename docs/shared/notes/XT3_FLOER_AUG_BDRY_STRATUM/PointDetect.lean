import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Vanishing
import ImplicitAtlas.Impl.Full.HA.PureStalkGluing.Basic
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Sheaf
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification

/-!
# Detection of degree zero relative virtual classes at interior points

`H⁰_vir(- rel ∂)` of a locally orientable atlas is a compact sheaf, and its stalks at the
boundary vanish, so a class is zero once its values at all interior points are zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.SheafImages

/-- The stalk of the sheaf of orientation sections vanishing on `B` is zero at points of `B`. -/
theorem subsingleton_orientationSections_point {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (y : X) (hy : y ∈ B) :
    Subsingleton ((orientationSections O B).obj ⟨{y}, isCompact_singleton⟩) := by
  have key : ∀ z : aroundSections (vanishingOpen O B) ({y} : Set X), z = 0 := by
    intro z
    obtain ⟨U, hU, x, hx⟩ := germ_rep (vanishingOpen O B) ⟨{y}, isCompact_singleton⟩ z
    have hyU : y ∈ U := hU rfl
    have h0 : (aroundι O.openModule U ⟨{y}, isCompact_singleton⟩ hU).hom x.val = 0 :=
      x.2 y hyU hy
    obtain ⟨V, hV, i, hi⟩ := germ_eq_zero O.openModule ⟨{y}, isCompact_singleton⟩ U hU x.val h0
    have hr : ((vanishingOpen O B).res U V i).hom x = 0 := Subtype.ext hi
    have e := congrArg (fun f => f.hom x)
      (colimit.w (openAroundDiagram (vanishingOpen O B) ({y} : Set X))
        (show op (⟨U, hU⟩ : OpenAround ({y} : Set X)) ⟶ op ⟨V, hV⟩ from (homOfLE i).op))
    rw [← hx]
    refine e.symm.trans ?_
    change (aroundι (vanishingOpen O B) V ⟨{y}, isCompact_singleton⟩ hV).hom
      (((vanishingOpen O B).res U V i).hom x) = 0
    rw [hr, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- A degree zero class of `C_vir(X rel ∂)` whose values at all interior points vanish is
zero. -/
theorem virtualRel_eq_zero_of_points {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (hlo : GA.LocallyOrientable A)
    (a : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology 0)
    (ha : ∀ y : X, y ∉ A.boundary →
      (HomologicalComplex.homologyMap ((virtualRel A R h).res ⟨Set.univ, isCompact_univ⟩
        ⟨{y}, isCompact_singleton⟩ (Set.subset_univ _)) 0).hom a = 0) : a = 0 := by
  have hF : pureK (virtualRel A R h) :=
    ((ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.proved A R h).1 hlo).2.1
  have hH := ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB.compactSheaf_H0 R _ hF
  obtain ⟨O, e, he⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      ι X d A R h hlo
  have u := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    ι X d A R
  obtain ⟨j, hj, -⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
      A R h O hlo u e he).1
  refine ImplicitAtlas.Impl.Full.HA.PureStalkGluing.eq_zero_of_points
    (homologyModuleK (virtualRel A R h) 0) hH ⟨Set.univ, isCompact_univ⟩ a (fun y _ => ?_)
  by_cases hy : y ∈ A.boundary
  · have hs := subsingleton_orientationSections_point O A.boundary y hy
    have : Subsingleton (((virtualRel A R h).obj ⟨{y}, isCompact_singleton⟩).homology 0) :=
      (hj.1 ⟨{y}, isCompact_singleton⟩).injective.subsingleton
    exact this.elim _ _
  · exact ha y hy

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
