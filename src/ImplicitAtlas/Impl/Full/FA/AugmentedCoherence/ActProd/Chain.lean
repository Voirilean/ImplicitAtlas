/-
XT3_FLOER_AUG_ACT_PROD: the chain-level identity between the product deformation maps and the
transports, for arbitrary relative subsets.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Sum

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA (singularPair pairMap)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc (pm_pm pm_congr)

set_option maxHeartbeats 400000

variable (R : Type) [CommRing R]

/-- The hexagon identity for the relative chain maps, as an identity of chain maps. -/
theorem pairMap_hexagon_mor {Z₁ Z₂ Z₃ Z₄ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] [TopologicalSpace Z₄]
    {S₁ : Set Z₁} {S₂ : Set Z₂} {S₃ S₃' : Set Z₃} {T₁ T₂ : Set Z₄}
    (α : C(Z₁, Z₂)) (hα : Set.MapsTo α S₁ S₂) (β : C(Z₂, Z₃)) (hβ : Set.MapsTo β S₂ S₃)
    (hm' : Set.MapsTo (ContinuousMap.id Z₃) S₃ S₃')
    (γ : C(Z₁, Z₄)) (hγ : Set.MapsTo γ S₁ T₁) (hm : Set.MapsTo (ContinuousMap.id Z₄) T₁ T₂)
    (ρ : C(Z₄, Z₃)) (hρ : Set.MapsTo ρ T₂ S₃')
    (h : ∀ z, β (α z) = ρ (γ z)) :
    pairMap R S₁ S₂ α hα ≫ pairMap R S₂ S₃ β hβ ≫
        pairMap R S₃ S₃' (ContinuousMap.id Z₃) hm' =
      pairMap R S₁ T₁ γ hγ ≫ pairMap R T₁ T₂ (ContinuousMap.id Z₄) hm ≫
        pairMap R T₂ S₃' ρ hρ := by
  have L : pairMap R S₁ S₂ α hα ≫ pairMap R S₂ S₃ β hβ ≫
        pairMap R S₃ S₃' (ContinuousMap.id Z₃) hm' =
      pairMap R S₁ S₃' ((ContinuousMap.id Z₃).comp (β.comp α))
        (hm'.comp (hβ.comp hα)) := by
    rw [← Category.assoc, HA.pairMap_comp R S₁ S₂ S₃ α β hα hβ]
    exact HA.pairMap_comp R S₁ S₃ S₃' (β.comp α) (ContinuousMap.id Z₃) (hβ.comp hα) hm'
  have R' : pairMap R S₁ T₁ γ hγ ≫ pairMap R T₁ T₂ (ContinuousMap.id Z₄) hm ≫
        pairMap R T₂ S₃' ρ hρ =
      pairMap R S₁ S₃' (ρ.comp ((ContinuousMap.id Z₄).comp γ))
        (hρ.comp (hm.comp hγ)) := by
    rw [← Category.assoc, HA.pairMap_comp R S₁ T₁ T₂ γ (ContinuousMap.id Z₄) hγ hm]
    exact HA.pairMap_comp R S₁ T₂ S₃' ((ContinuousMap.id Z₄).comp γ) ρ (hm.comp hγ) hρ
  rw [L, R']
  apply ImplicitAtlas.Full.FA.CycleProduct.pairMap_congr R S₁ S₃'
  ext z
  simpa using h z

/-- The same identity on elements of the chain modules. -/
theorem pairMap_hexagon_elem {Z₁ Z₂ Z₃ Z₄ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] [TopologicalSpace Z₄]
    {S₁ : Set Z₁} {S₂ : Set Z₂} {S₃ S₃' : Set Z₃} {T₁ T₂ : Set Z₄}
    (α : C(Z₁, Z₂)) (hα : Set.MapsTo α S₁ S₂) (β : C(Z₂, Z₃)) (hβ : Set.MapsTo β S₂ S₃)
    (hm' : Set.MapsTo (ContinuousMap.id Z₃) S₃ S₃')
    (γ : C(Z₁, Z₄)) (hγ : Set.MapsTo γ S₁ T₁) (hm : Set.MapsTo (ContinuousMap.id Z₄) T₁ T₂)
    (ρ : C(Z₄, Z₃)) (hρ : Set.MapsTo ρ T₂ S₃')
    (h : ∀ z, β (α z) = ρ (γ z)) (N : ℕ) (w : (singularPair R S₁).X N) :
    ((pairMap R S₃ S₃' (ContinuousMap.id Z₃) hm').f N).hom'
        (((pairMap R S₂ S₃ β hβ).f N).hom' (((pairMap R S₁ S₂ α hα).f N).hom' w)) =
      ((pairMap R T₂ S₃' ρ hρ).f N).hom'
        (((pairMap R T₁ T₂ (ContinuousMap.id Z₄) hm).f N).hom'
          (((pairMap R S₁ T₁ γ hγ).f N).hom' w)) := by
  have hmor := pairMap_hexagon_mor R α hα β hβ hm' γ hγ hm ρ hρ h
  have hcomp := congrArg (fun k : singularPair R S₁ ⟶ singularPair R S₃' => (k.f N).hom' w) hmor
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using hcomp

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
