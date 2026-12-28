/-
XT3_FLOER_AUG_ACT_PROD: the partial product formula in total degree `p + q`.
(Pardon, arXiv:1309.2370v6, Definition 6.3.2).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Sum
import ImplicitAtlas.Specs.Full.VA.VirtualExtension

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA (singularPair pairMap relativeShuffleSet relativeShuffle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rv_rin rv_injective exists_rin pm_pm pm_congr formula_free)

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

variable (R : Type) [CommRing R]

/-! ### The product formula in total degree `p + q` -/

theorem map_relCast_comp {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {M : ModuleCat.{0} R} (h : M = M) (f : V →ₗ[R] M) (c : R) (t : V ⊗[R] W) :
    c • TensorProduct.map (ImplicitAtlas.Full.HA.relCast R h ∘ₗ f) (LinearMap.id : W →ₗ[R] W) t =
      c • TensorProduct.map f LinearMap.id t := rfl

section FormulaPQ

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}

theorem formula_pq (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (pp : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (hf : PartialProductFormula A B P chart pp)
    (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
      (ψ : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
        ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))))
      (hψ : Set.MapsTo ψ
        (relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
        (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ)
      (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ),
      IsProductObsEquiv Φ ∧ IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂ ψ ∧
      ∀ (p q : ℕ) (x : (twistedChains A R I₁ J₁ K₁).X p) (y : (twistedChains B R I₂ J₂ K₂).X q)
        (D i j : ℤ) (hi : i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
        (hj : j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) (hij : i + j = D)
        (hD : D = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ)),
        fixedVal R P.lab Finset.univ _ _ (p + q)
          (rv R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))
            D (p + q) hD
            ((pp I₁ J₁ I₂ J₂ K₁ K₂).f D
              (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) D i j hij
                (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I₁ J₁ K₁) i p hi x
                  ⊗ₜ[R]
                 rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R I₂ J₂ K₂) j q hj y)))) =
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
            (GA.dimE A.lab Finset.univ : ℤ) * e) •
          TensorProduct.map (((pairMap R _ _ ψ hψ).f (p + q)).hom') LinearMap.id
            (TwistedShuffle.tensorPair
              (relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q)
              (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
                (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ p x) (fixedVal R B.lab Finset.univ _ _ q y)) := by
  obtain ⟨Φ, ψ, hψ, hdim, hΦ, hψm, F⟩ := formula_free A B P R chart pp hf I₁ J₁ I₂ J₂ K₁ K₂
  exact ⟨Φ, ψ, hψ, hdim, hΦ, hψm, fun p q x y D i j hi hj hij hD =>
    (F p q (p + q) rfl x y D i j hi hj hij hD).trans (map_relCast_comp R _ _ _ _)⟩

end FormulaPQ


end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
