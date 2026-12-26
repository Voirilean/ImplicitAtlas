import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

/-!
# Points for the two squares of Proposition 4.4.2

Both squares are natural in the compactum and their targets are compact sections of a sheaf, so
they are checked at points.  This file contains the reduction and the facts about the virtual
cochains over one point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- Diagram chase used for both squares: restrict to a point, move the restriction to the
front on both sides, and compare there. -/
theorem chase_square {R : Type} [CommRing R] {A A' B B' C D E E' : ModuleCat.{0} R}
    {iL : A ⟶ B} {zL : B ⟶ C} {resG : C ⟶ D} {resA : A ⟶ A'} {i : A' ⟶ B'} {z : B' ⟶ D}
    {jL : A ⟶ E} {uL : E ⟶ C} {j : A' ⟶ E'} {u : E' ⟶ D}
    (hL : iL ≫ zL ≫ resG = resA ≫ i ≫ z) (hR : jL ≫ uL ≫ resG = resA ≫ j ≫ u)
    (hsq : ∀ x, z (i x) = u (j x)) (x : A) : resG (zL (iL x)) = resG (uL (jL x)) := by
  have a := ConcreteCategory.congr_hom hL x
  have b := ConcreteCategory.congr_hom hR x
  simp only [ConcreteCategory.comp_apply] at a b
  exact a.trans ((hsq _).trans b.symm)

/-- A compact section of a sheaf is determined by its values at the points. -/
theorem sections_ext {R : Type} [CommRing R] (H : HA.CompactModule R X)
    (hH : HA.CompactSheafCondition H) (K : KSet X) (s t : H.obj K)
    (h : ∀ (y : X) (hy : y ∈ K.1),
      (H.res K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy)).hom s =
        (H.res K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy)).hom t) :
    s = t := by
  refine sub_eq_zero.1 (ImplicitAtlas.Impl.Full.HA.PureStalkGluing.eq_zero_of_points H hH K _ ?_)
  intro y hy
  rw [map_sub, sub_eq_zero]
  exact h y hy

theorem orientationSections_sheaf {R : Type} [CommRing R] (O : GA.OrientationSystem X R)
    (B : Set X) : HA.CompactSheafCondition (orientationSections O B) :=
  ImplicitAtlas.Full.XP.SheafImages.sheaf_equivalence.1 _
    (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.vanishingOpen_sheaf O B)

theorem boundarySections_sheaf (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (Obd : GA.OrientationSystem ↥A.boundary R) :
    HA.CompactSheafCondition (boundarySections A R Obd) :=
  ImplicitAtlas.Full.XP.SheafImages.sheaf_equivalence.1 _
    (HA.openSheafCondition_directOpen (GA.boundaryInclusion A) Obd.sheaf)

theorem regDim_int (A : GA.Atlas X ι d) (I : Finset ι) (y : A.Regular I) :
    (GA.regDim A I : ℤ) = d + GA.dimE A.lab I := by
  have p := (A.compatible.1 I y.val y.val).2 rfl
  rcases (A.lifts I I (Finset.Subset.refl I) y.val y.val p y.property).2.1 with
    ⟨m, hm, _⟩ | ⟨m, hm, _⟩ <;> (unfold GA.regDim; omega)

theorem chainDeg_zero (A : GA.Atlas X ι d) (I : Finset ι) (y : A.Regular I) :
    (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
  have h1 := regDim_int A I y
  have h2 := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.dim_split A
    (Finset.empty_subset I)
  simp only [Finset.sdiff_empty] at h2
  change chainShift A - ((GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
  unfold chainShift
  push_cast
  omega

variable (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Away from the boundary the boundary complexes vanish. -/
theorem bd_subsingleton (K : KSet X) (hK : ∀ z ∈ K.1, z ∉ A.boundary) (q : ℤ) :
    Subsingleton (((virtualBd A R h).obj K).X q) := by
  have hx : ∀ (p : ℕ) (σ : HA.BarFlag (Finset ι) p),
      Subsingleton ((HA.flagValue (bdDiagram A R h K) σ).X (q + (p : ℤ))) := fun p σ =>
    boundaryK_subsingleton A R (σ 0) (σ (Fin.last p)) K hK (q + p)
  change Subsingleton (HA.flagSum (bdDiagram A R h K) q)
  exact ⟨fun x y => DFinsupp.ext fun p => DFinsupp.ext fun σ => (hx p σ).elim _ _⟩

/-- Away from the boundary the inclusion of the relative virtual cochains is bijective. -/
theorem incl_bijective (φ : VirtualCone A R h) (K : KSet X)
    (hK : ∀ z ∈ K.1, z ∉ A.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) 0).hom := by
  have h1 : IsIso ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K) := by
    have hf : ∀ q, IsIso (((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K).f q) := by
      intro q
      rw [ConcreteCategory.isIso_iff_bijective]
      have hs := bd_subsingleton A R h K hK (q+1)
      constructor
      · intro a b hab
        have e : ∀ c : ((virtualRel A R h).obj K).X q,
            ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K).f q c =
              ((0, c) : ((virtualBd A R h).obj K).X (q+1) × ((virtualRel A R h).obj K).X q) :=
          fun c => HA.coneIncl_apply ((virtualBoundaryArrow A R h).app K) q c
        have hab' : ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K).f q a =
            ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K).f q b := hab
        have h' := (e a).symm.trans (hab'.trans (e b))
        exact congrArg (fun z : ((virtualBd A R h).obj K).X (q+1) ×
          ((virtualRel A R h).obj K).X q => z.2) h'
      · intro w
        obtain ⟨x, y⟩ := (w : ((virtualBd A R h).obj K).X (q+1) × ((virtualRel A R h).obj K).X q)
        refine ⟨y, (HA.coneIncl_apply ((virtualBoundaryArrow A R h).app K) q y).trans ?_⟩
        rw [hs.elim x 0]
    exact HomologicalComplex.Hom.isIso_of_components _
  have h2 : IsIso ((virtualIncl A R h).app K) := by
    have e : (virtualIncl A R h).app K =
        (HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K ≫ (φ.iso K).inv := by
      rw [← φ.incl K, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  have h3 : IsIso (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) 0) := by
    change IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      ((virtualIncl A R h).app K))
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) 0)

/-- Over a point of `V_I` the vertex `I` carries the degree zero cohomology. -/
theorem vertex_bijective (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (I : Finset ι) (y : X) (hy : y ∈ A.regularImage I) :
    Function.Bijective (HomologicalComplex.homologyMap
      (HA.vertexIncl (absDiagram A R h ⟨{y}, isCompact_singleton⟩) I) 0).hom := by
  obtain ⟨hG, hex⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι d A R h O hlo u e he
  obtain ⟨loc, glob, hzr, hglob, -, hvert⟩ := hG hlo he
  obtain rfl : glob = ja := hex.unique hglob hja
  have hsub : (∅ : Set X) ⊆ outsideFoot A I I := Set.empty_subset _
  have hclosed : IsClosed (outsideFoot A I I) :=
    ((A.regularImage_open I).inter (A.regularImage_open I)).isClosed_compl
  have hyo : y ∉ outsideFoot A I I := fun hm => hm ⟨hy, hy⟩
  have h1 : Function.Bijective (HA.aroundStalkMap (coeffInclusion O hsub) {y}).hom :=
    around_coeffInclusion_bijective O hsub hclosed y hyo
  have h2 := h1.comp (hzr I I (Finset.Subset.refl I) ⟨{y}, isCompact_singleton⟩)
  refine (Function.Bijective.of_comp_iff'
    (hglob.1 ⟨{y}, isCompact_singleton⟩) _).1 ?_
  have e2 : (zerothMap glob ⟨{y}, isCompact_singleton⟩) ∘
      (HomologicalComplex.homologyMap
        (HA.vertexIncl (absDiagram A R h ⟨{y}, isCompact_singleton⟩) I) 0).hom =
      (HA.aroundStalkMap (coeffInclusion O hsub) {y}).hom ∘
        (zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩) :=
    funext fun z => hvert I hsub ⟨{y}, isCompact_singleton⟩ z
  rw [e2]
  exact h2

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
