import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic

/-!
# Uniqueness of the trace and functoriality of vanishing sections

Auxiliary statements for the change of the orientation identification.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The trace `[E] ↦ 1` is determined by its defining property. -/
theorem trace_unique {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (hu : GA.UnitsAt L R)
    {τ τ' : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R}
    (hτ : IsObstructionTrace R L τ) (hτ' : IsObstructionTrace R L τ') : τ = τ' := by
  have hv := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
    R ι L Finset.univ) hu
  obtain ⟨x0, hx0, -⟩ := hv.1
  apply LinearMap.ext
  intro z
  have hsur : Function.Surjective (vectorTop R L) :=
    (((vectorChains R L Finset.univ).extendHomologyIso
      (chainIndex (GA.dimE L Finset.univ : ℤ))
      (vector_top_index L)).symm.toLinearEquiv).surjective
  obtain ⟨y, rfl⟩ := hsur z
  obtain ⟨r, hr⟩ := (hv.2.1 x0 hx0).2 y
  subst hr
  simp only [map_smul, hτ x0 hx0, hτ' x0 hx0]

section Sheaf
variable {X R : Type} [TopologicalSpace X] [CommRing R] {O O' : GA.OrientationSystem X R}
  (φ : O.openModule.Hom O'.openModule) (B : Set X)

theorem mapVanishing_incl :
    mapVanishing φ B ≫ vanishingIncl O' B = vanishingIncl O B ≫ φ := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem mapVanishing_inverse (ψ : O'.openModule.Hom O.openModule) (h : φ ≫ ψ = 𝟙 _) :
    mapVanishing φ B ≫ mapVanishing ψ B = 𝟙 (vanishingOpen O B).diagram := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have h1 := congrArg (fun f => f.app U) h
  simp only [NatTrans.comp_app, NatTrans.id_app] at h1
  exact ConcreteCategory.congr_hom h1 a.val

end Sheaf

/-- Composition with a morphism of coefficient modules, on `K`-sections. -/
theorem zerothMap_comp_module {R X : Type} [CommRing R] [TopologicalSpace X]
    {F : HA.KComplex R X} {G H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (u : G.Hom H) (K : KSet X) :
    zerothMap (HA.KArrow.comp j (HA.CompactCech.moduleKArrow u)) K =
      zerothMap j K ≫ u.app (op K) := by
  unfold zerothMap
  change _ ≫ ((j.app K).f 0 ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (u.app (op K))).f 0) ≫ _ = _
  rw [HomologicalComplex.single_map_f_self]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
end
