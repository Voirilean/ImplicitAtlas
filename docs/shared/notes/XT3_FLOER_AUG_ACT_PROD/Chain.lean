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

/-- Two composites of maps of relative singular chains agree when the underlying maps of spaces
do; stated on abstract spaces so that applying it only needs first-order unification. -/
theorem pairMap_hexagon {Z₁ Z₂ Z₃ Z₄ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] [TopologicalSpace Z₄]
    {S₁ : Set Z₁} {S₂ : Set Z₂} {S₃ S₃' : Set Z₃} {T₁ T₂ : Set Z₄}
    (α : C(Z₁, Z₂)) (hα : Set.MapsTo α S₁ S₂) (β : C(Z₂, Z₃)) (hβ : Set.MapsTo β S₂ S₃)
    (hm' : Set.MapsTo (ContinuousMap.id Z₃) S₃ S₃')
    (γ : C(Z₁, Z₄)) (hγ : Set.MapsTo γ S₁ T₁) (hm : Set.MapsTo (ContinuousMap.id Z₄) T₁ T₂)
    (r : singularPair R T₂ ⟶ singularPair R S₃') (ρ : C(Z₄, Z₃)) (hρ : Set.MapsTo ρ T₂ S₃')
    (hr : r = pairMap R T₂ S₃' ρ hρ) (h : ∀ z, β (α z) = ρ (γ z))
    (N : ℕ) (w : (singularPair R S₁).X N) :
    ((pairMap R S₃ S₃' (ContinuousMap.id _) hm').f N).hom
        (((pairMap R S₂ S₃ β hβ).f N).hom' (((pairMap R S₁ S₂ α hα).f N).hom' w)) =
      (r.f N).hom (((pairMap R T₁ T₂ (ContinuousMap.id _) hm).f N).hom
        (((pairMap R S₁ T₁ γ hγ).f N).hom' w)) := by
  subst hr
  change ((pairMap R S₃ S₃' (ContinuousMap.id _) hm').f N).hom'
        (((pairMap R S₂ S₃ β hβ).f N).hom' (((pairMap R S₁ S₂ α hα).f N).hom' w)) =
      ((pairMap R T₂ S₃' ρ hρ).f N).hom' (((pairMap R T₁ T₂ (ContinuousMap.id _) hm).f N).hom'
        (((pairMap R S₁ T₁ γ hγ).f N).hom' w))
  rw [pm_pm, pm_pm, pm_pm, pm_pm]
  exact pm_congr R _ _ _ _ _ _ h _ _

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
