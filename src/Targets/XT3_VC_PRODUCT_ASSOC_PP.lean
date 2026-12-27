import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_ASSOC_PP
      {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
      [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
      (R : Type) [CommRing R] (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
      (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
      (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
      (c₁ : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (c₂ : ∀ (I : Finset (ι ⊕ κ)) (J : Finset μ),
        Q.charts.space (productIndex I J) ≃ₜ P.charts.space I × C.charts.space J)
      (c₃ : ∀ (I : Finset κ) (J : Finset μ),
        S.charts.space (productIndex I J) ≃ₜ B.charts.space I × C.charts.space J)
      (c₄ : ∀ (I : Finset ι) (J : Finset (κ ⊕ μ)),
        Q'.charts.space (productIndex I J) ≃ₜ A.charts.space I × S.charts.space J)
      (p₁ : IsProductCharts A B P c₁) (p₂ : IsProductCharts P C Q c₂)
      (p₃ : IsProductCharts B C S c₃) (p₄ : IsProductCharts A S Q' c₄)
      (pp₁ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₂ : ∀ (I₁ J₁ : Finset (ι ⊕ κ)) (I₂ J₂ : Finset μ) (K₁ : KSet (X × Y)) (K₂ : KSet Z),
        HA.tensorCx ((partialRel P R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
          (partialRel Q R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₃ : ∀ (I₁ J₁ : Finset κ) (I₂ J₂ : Finset μ) (K₁ : KSet Y) (K₂ : KSet Z),
        HA.tensorCx ((partialRel B R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
          (partialRel S R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₄ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset (κ ⊕ μ)) (K₁ : KSet X) (K₂ : KSet (Y × Z)),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel S R I₂ J₂).obj K₂) ⟶
          (partialRel Q' R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (f₁ : PartialProductFormula A B P c₁ pp₁) (f₂ : PartialProductFormula P C Q c₂ pp₂)
      (f₃ : PartialProductFormula B C S c₃ pp₃) (f₄ : PartialProductFormula A S Q' c₄ pp₄)
      (K₁ : KSet X) (K₂ : KSet Y) (K₃ : KSet Z)
      (a b : Finset ι × Finset κ × Finset μ)
      (g : (partialRel Q' R (tripleRight a) (tripleRight b)).obj
            (productSupport K₁ (productSupport K₂ K₃)) ⟶
          (partialRel Q R (tripleLeft a) (tripleLeft b)).obj
            (productSupport (productSupport K₁ K₂) K₃))
      (hg : IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ (productSupport (productSupport K₁ K₂) K₃)
        (productSupport K₁ (productSupport K₂ K₃)) a b g)
      (α : HA.tensorCx (HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
              ((partialRel B R a.2.1 b.2.1).obj K₂)) ((partialRel C R a.2.2 b.2.2).obj K₃) ≅
          HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
            (HA.tensorCx ((partialRel B R a.2.1 b.2.1).obj K₂)
              ((partialRel C R a.2.2 b.2.2).obj K₃)))
      (hα : tensorCxAssociator _ _ _ α) :
    HA.tensorMap (pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂) (𝟙 _) ≫
        pp₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2 (productSupport K₁ K₂) K₃ =
      α.hom ≫ HA.tensorMap (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) ≫
        pp₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2) K₁
          (productSupport K₂ K₃) ≫ g :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.proved A B C R P S Q Q' c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄
    pp₁ pp₂ pp₃ pp₄ f₁ f₂ f₃ f₄ K₁ K₂ K₃ a b g hg α hα
