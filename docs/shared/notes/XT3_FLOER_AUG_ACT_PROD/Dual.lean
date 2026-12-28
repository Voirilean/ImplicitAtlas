/-
XT3_FLOER_AUG_ACT_PROD: naturality of the product of the dual orientation lines under the maps of
atlases, stated on its own so that it elaborates against variables only.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Sum

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput
open ImplicitAtlas.Full.HA (singularPair pairMap relativeShuffleSet relativeShuffle)

set_option maxHeartbeats 400000

variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y₁] [CompactSpace Y₁]
  [T2Space Y₁] [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
  {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {d e d' e' : ℤ}
  {A : GA.Atlas X₁ ι d} {B : GA.Atlas X₂ κ e} {P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)}
  {A' : GA.Atlas Y₁ ι' d'} {B' : GA.Atlas Y₂ κ' e'}
  {P' : GA.Atlas (Y₁ × Y₂) (ι' ⊕ κ') (d' + e')}
  
theorem prodDual_obs (R : Type) [CommRing R] (χ : AtlasMap P P') (φ : AtlasMap A A')
    (ψ : AtlasMap B B') (hidx : ∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀)
    (hl : ∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
      HEq (χ.obs (Sum.inl a) v) (φ.obs a v'))
    (hr : ∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
      HEq (χ.obs (Sum.inr b) v) (ψ.obs b v'))
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (Φ' : (GA.E A'.lab Finset.univ × GA.E B'.lab Finset.univ) ≃L[ℝ] GA.E P'.lab Finset.univ)
    (hΦ' : IsProductObsEquiv Φ')
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (hdim' : GA.dimE A'.lab Finset.univ + GA.dimE B'.lab Finset.univ = GA.dimE P'.lab Finset.univ)
    (u : Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (v : Module.Dual R (GA.ObsLine B.lab Finset.univ R)) :
    dualObsMap (χ.fin _ _ χ.mem_univ) R
        (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
          (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _)
          u v) =
      ExteriorDual.prodDual R Φ' (GA.dimE A'.lab Finset.univ) (GA.dimE B'.lab Finset.univ)
        (GA.dimE P'.lab Finset.univ) hdim' (finrank_obstruction _ _) (finrank_obstruction _ _)
        (dualObsMap (φ.fin _ _ φ.mem_univ) R u) (dualObsMap (ψ.fin _ _ ψ.mem_univ) R v) :=
  prodDual_nat R Φ Φ' (obsEq (φ.fin _ _ φ.mem_univ)) (obsEq (ψ.fin _ _ ψ.mem_univ))
    (obsEq (χ.fin _ _ χ.mem_univ))
    (fun a b => obsEq_sum χ φ ψ hidx hl hr Φ hΦ Φ' hΦ' (a, b)) _ _ _ _ _ _ hdim hdim'
    (dimE_eq (φ.fin _ _ φ.mem_univ)) (dimE_eq (ψ.fin _ _ ψ.mem_univ))
    (dimE_eq (χ.fin _ _ χ.mem_univ)) (finrank_obstruction _ _) (finrank_obstruction _ _)
    (finrank_obstruction _ _) (finrank_obstruction _ _) u v

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
