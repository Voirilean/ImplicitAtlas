import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_ASSOC_MAP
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
      (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
      (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
      (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val) :
    ∃ v : HA.DiagramHom
        (comapDiagram (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR))
        (comapDiagram (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
          (relDiagram Q R hQ KL)),
      ∀ (a b : Finset ι × Finset κ × Finset μ) (hab : a ≤ b),
        IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ KL KR a b (v.app a b hab) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison.proved A B C R P S Q Q' c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ hQ hQ' KL KR h
