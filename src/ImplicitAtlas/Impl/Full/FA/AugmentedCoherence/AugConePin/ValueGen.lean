import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic

/-!
# The class of a cycle through an objectwise identification of compact presheaves

These statements are about arbitrary compact presheaves of complexes, so that the concrete
virtual cochains are never unfolded when they are applied.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

open ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

section
variable {F G : HA.KComplex R X} (i : ∀ K : KSet X, F.obj K ≅ G.obj K)

/-- The class in `H⁰F(K)` of a class of `G(K)`. -/
def gClass (K : KSet X) : (G.obj K).homology 0 →ₗ[R] (F.obj K).homology 0 :=
  (HomologicalComplex.homologyMap (i K).inv 0).hom

theorem gClass_res
    (nat : ∀ (K L : KSet X) (hKL : L.1 ⊆ K.1),
      F.res K L hKL ≫ (i L).hom = (i K).hom ≫ G.res K L hKL)
    (K L : KSet X) (hKL : L.1 ⊆ K.1) (z : (G.obj K).homology 0) :
    gClass i L (HomologicalComplex.homologyMap (G.res K L hKL) 0 z) =
      HomologicalComplex.homologyMap (F.res K L hKL) 0 (gClass i K z) := by
  have e : G.res K L hKL ≫ (i L).inv = (i K).inv ≫ F.res K L hKL := by
    rw [Iso.comp_inv_eq, Category.assoc, nat K L hKL, Iso.inv_hom_id_assoc]
  have e' := congrArg (fun f => HomologicalComplex.homologyMap f 0) e
  simp only [HomologicalComplex.homologyMap_comp] at e'
  exact ConcreteCategory.congr_hom e' z

theorem gClass_cancel (K : KSet X) (z : (F.obj K).homology 0) :
    gClass i K (HomologicalComplex.homologyMap (i K).hom 0 z) = z := by
  have e' := congrArg (fun f => HomologicalComplex.homologyMap f 0) (i K).hom_inv_id
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e'
  exact ConcreteCategory.congr_hom e' z

theorem gClass_inv (K : KSet X) (z : (G.obj K).homology 0) :
    HomologicalComplex.homologyMap (i K).hom 0 (gClass i K z) = z := by
  have e' := congrArg (fun f => HomologicalComplex.homologyMap f 0) (i K).inv_hom_id
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e'
  exact ConcreteCategory.congr_hom e' z

end

theorem valueAt_res (O : GA.OrientationSystem X R) (B : Set X) (K L : KSet X) (hLK : L.1 ⊆ K.1)
    (x : X) (hx : x ∈ L.1) (s : (orientationSections O B).obj K) :
    valueAt O B K x (hLK hx) s = valueAt O B L x hx ((orientationSections O B).res K L hLK s) := by
  have h := (orientationSections O B).res_comp K L ⟨{x}, isCompact_singleton⟩ hLK
    (Set.singleton_subset_iff.mpr hx)
  unfold valueAt
  rw [← h]
  rfl

section
variable {F G : HA.KComplex R X} (i : ∀ K : KSet X, F.obj K ≅ G.obj K)
  (nat : ∀ (K L : KSet X) (hKL : L.1 ⊆ K.1),
    F.res K L hKL ≫ (i L).hom = (i K).hom ≫ G.res K L hKL)
  (O : GA.OrientationSystem X R)
  (ja : HA.KArrow (HA.degreeZero F) (orientationComplex O ∅))
include nat

theorem valueAt_gClass (K L : KSet X) (hLK : L.1 ⊆ K.1) (x : X) (hx : x ∈ L.1)
    (z : (G.obj K).homology 0) (w : (G.obj L).homology 0)
    (hres : HomologicalComplex.homologyMap (G.res K L hLK) 0 z = w) :
    valueAt O ∅ K x (hLK hx) (zerothMap ja K (gClass i K z)) =
      valueAt O ∅ L x hx (zerothMap ja L (gClass i L w)) := by
  have h1 : gClass i L w =
      HomologicalComplex.homologyMap (F.res K L hLK) 0 (gClass i K z) :=
    (congrArg (gClass i L) hres.symm).trans (gClass_res i nat K L hLK z)
  have h2 : zerothMap ja L (gClass i L w) =
      (orientationSections O ∅).res K L hLK (zerothMap ja K (gClass i K z)) :=
    (congrArg (zerothMap ja L) h1).trans (ConcreteCategory.congr_hom
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res ja K L hLK) _)
  rw [h2]
  exact valueAt_res O ∅ K L hLK x hx _

end

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
