import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_ASSOC_EZ (R : Type) [CommRing R] :
    (∀ (A B C : CochainComplex (ModuleCat R) ℤ),
      ∃ α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C),
        tensorCxAssociator A B C α) ∧
    (∀ (S : Type) [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
        (h : StrictMono (fun s : S => s)), reindexTotal (fun s => s) h G = 𝟙 _) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (φ : S → T) (hφ : StrictMono φ) (ψ : T → U) (hψ : StrictMono ψ)
        (G : HA.Diagram R U),
      reindexTotal φ hφ (comapDiagram ψ hψ G) ≫ reindexTotal ψ hψ G =
        reindexTotal (fun s => ψ (φ s)) (hψ.comp hφ) G) ∧
    (∀ (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] (e : S ≃o T)
        (G : HA.Diagram R T), IsIso (reindexTotal e e.strictMono G)) ∧
    (∀ (S S' T T' : Type) [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
        [PartialOrder T] [Fintype T] [PartialOrder T'] [Fintype T']
        (φ : S' → S) (hφ : StrictMono φ) (ψ : T' → T) (hψ : StrictMono ψ)
        (F : HA.Diagram R S) (G : HA.Diagram R T) (h : HA.EZCommutes F G)
        (h' : HA.EZCommutes (comapDiagram φ hφ F) (comapDiagram ψ hψ G))
        (hm : StrictMono (Prod.map φ ψ)),
      HA.tensorMap (reindexTotal φ hφ F) (reindexTotal ψ hψ G) ≫ HA.ezArrow h =
        HA.ezArrow h' ≫ reindexTotal (Prod.map φ ψ) hm (F.tensor G)) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
        (hFG : HA.EZCommutes F G) (hGH : HA.EZCommutes G H)
        (h₁ : HA.EZCommutes (F.tensor G) H) (h₂ : HA.EZCommutes F (G.tensor H))
        (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))),
      ∃ m : HA.DiagramHom (F.tensor (G.tensor H))
          (comapDiagram (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H)),
        (∀ a b hab α, tensorCxAssociator _ _ _ α → m.app a b hab = α.inv) ∧
        ∀ α : HA.tensorCx (HA.tensorCx (HA.totalDiagram F) (HA.totalDiagram G))
              (HA.totalDiagram H) ≅
            HA.tensorCx (HA.totalDiagram F)
              (HA.tensorCx (HA.totalDiagram G) (HA.totalDiagram H)),
          tensorCxAssociator _ _ _ α →
            HA.tensorMap (HA.ezArrow hFG) (𝟙 _) ≫ HA.ezArrow h₁ =
              α.hom ≫ HA.tensorMap (𝟙 _) (HA.ezArrow hGH) ≫ HA.ezArrow h₂ ≫ HA.totalMap m ≫
                reindexTotal (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
                  ((F.tensor G).tensor H)) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.proved R
