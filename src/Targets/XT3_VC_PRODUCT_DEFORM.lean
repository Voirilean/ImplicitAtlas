import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_DEFORM :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e),
    (∀ (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
      ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ _ : GA.UnitsAt P.lab R, ProductAtlasData A B P) ∧
    ∀ (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart),
      ∃ Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ,
        IsProductObsEquiv Φ ∧
        ∃ hom : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ),
            ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) ≃ₜ
              ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
          (∀ I₁ J₁ I₂ J₂, IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂
            ⟨(hom I₁ I₂ J₁ J₂).symm, (hom I₁ I₂ J₁ J₂).symm.continuous⟩) ∧
          (∀ I₁ I₂ J₁ J₂ (K₁ : KSet X) (K₂ : KSet Y) z,
            z ∈ supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ supp A I₁ J₁ K₁ ∧
                (hom I₁ I₂ J₁ J₂ z).2 ∈ supp B I₂ J₂ K₂) ∧
          (∀ I₁ I₂ J₁ J₂ z,
            z ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ boundaryPart A I₁ J₁ ∨
                (hom I₁ I₂ J₁ J₂ z).2 ∈ boundaryPart B I₂ J₂) ∧
          (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
              (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
              (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) z,
            hom I₁' I₂' J₁' J₂'
                (deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
                  (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂) z) =
              (deformMap A I₁ J₁ h₁ h₁' hj₁ (hom I₁ I₂ J₁ J₂ z).1,
                deformMap B I₂ J₂ h₂ h₂' hj₂ (hom I₁ I₂ J₁ J₂ z).2)) ∧
          ∀ (hlab : P.lab = productLabels A.lab B.lab) (g : GA.Gamma P.lab Finset.univ)
              (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)
              (z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))),
            hom I₁ I₂ J₁ J₂ (deformAct P (productIndex I₁ I₂) (productIndex J₁ J₂) g z) =
              (deformAct A I₁ J₁ (productGammaLeft hlab g) (hom I₁ I₂ J₁ J₂ z).1,
                deformAct B I₂ J₂ (productGammaRight hlab g) (hom I₁ I₂ J₁ J₂ z).2) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.proved
