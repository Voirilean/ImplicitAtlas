import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_PARTIAL :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart) (hP : GA.UnitsAt P.lab R),
    ∃ partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂),
      (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
          (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
          (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
              ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
            partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂)) ∧
      (∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
          ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
            partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
              (productSupport L₁ L₂) (productSupport_mono h₁ h₂)) ∧
      PartialProductFormula A B P chart partialProduct :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.proved
