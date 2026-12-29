import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.EZAssoc
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA AugmentedFlow ActObs
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1000000

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem mixedHEq {S₁ S₂ T S₁' S₂' : Type} [PartialOrder S₁] [Fintype S₁]
    [PartialOrder S₂] [Fintype S₂] [PartialOrder T] [Fintype T] [PartialOrder S₁'] [Fintype S₁']
    [PartialOrder S₂'] [Fintype S₂'] {κ : Type} {M : κ → Type}
    [∀ i, PartialOrder (M i)] [∀ i, Fintype (M i)] (K : ∀ i, HA.Diagram R (M i))
    {i j : κ} (e : i=j)
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {K₁ : HA.Diagram R T}
    {F₂ : HA.Diagram R S₁'} {G₂ : HA.Diagram R S₂'}
    (σ₁ : S₁ → S₁') (h₁ : StrictMono σ₁) (σ₂ : S₂ → S₂') (h₂ : StrictMono σ₂)
    (τ : T → M i) (hτ : StrictMono τ) (Q : S₁ × S₂ → T) (hQ : StrictMono Q)
    (Q' : S₁' × S₂' → M j) (hQ' : StrictMono Q')
    (α₁ : HA.DiagramHom F₁ (comapDiagram σ₁ h₁ F₂))
    (α₂ : HA.DiagramHom G₁ (comapDiagram σ₂ h₂ G₂))
    (β : HA.DiagramHom K₁ (comapDiagram τ hτ (K i)))
    (m : HA.DiagramHom (F₁.tensor G₁) (comapDiagram Q hQ K₁))
    (m' : HA.DiagramHom (F₂.tensor G₂) (comapDiagram Q' hQ' (K j)))
    (z : HA.EZCommutes F₁ G₁) (z' : HA.EZCommutes F₂ G₂)
    (hσ : ∀ x, HEq (τ (Q x)) (Q' (σ₁ x.1, σ₂ x.2)))
    (hm : ∀ a b h, HEq (m.app a b h ≫ β.app (Q a) (Q b) (hQ.monotone h))
      (HA.tensorMap (α₁.app a.1 b.1 h.1) (α₂.app a.2 b.2 h.2) ≫
        m'.app (σ₁ a.1, σ₂ a.2) (σ₁ b.1, σ₂ b.2) ⟨h₁.monotone h.1, h₂.monotone h.2⟩)) :
    HEq ((HA.ezArrow z ≫ HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
        (HA.totalMap β ≫ reindexTotal τ hτ (K i)))
      (HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂)
          (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫
        HA.ezArrow z' ≫ HA.totalMap m' ≫ reindexTotal Q' hQ' (K j)) := by
  subst j
  exact heq_of_eq (prod_square σ₁ h₁ σ₂ h₂ τ hτ Q hQ Q' hQ' α₁ α₂ β m m' z z'
    (fun x => eq_of_heq (hσ x)) hm)

theorem ezHEq {A B C I J : Type}
    [PartialOrder A] [Fintype A] [PartialOrder B] [Fintype B] [PartialOrder C] [Fintype C]
    [PartialOrder I] [Fintype I] [PartialOrder J] [Fintype J] {κ : Type} {M : κ → Type}
    [∀ i, PartialOrder (M i)] [∀ i, Fintype (M i)] (W : ∀ i, HA.Diagram R (M i))
    {s t : κ} (e : s=t)
    (F : HA.Diagram R A) (G : HA.Diagram R B) (H : HA.Diagram R C)
    (U : HA.Diagram R I) (V : HA.Diagram R J)
    (i : A × B → I) (hi : StrictMono i) (j : I × C → M s) (hj : StrictMono j)
    (k : B × C → J) (hk : StrictMono k) (l : A × J → M t) (hl : StrictMono l)
    (a : HA.DiagramHom (F.tensor G) (comapDiagram i hi U))
    (b : HA.DiagramHom (U.tensor H) (comapDiagram j hj (W s)))
    (c : HA.DiagramHom (G.tensor H) (comapDiagram k hk V))
    (d : HA.DiagramHom (F.tensor V) (comapDiagram l hl (W t)))
    (za : HA.EZCommutes F G) (zb : HA.EZCommutes U H)
    (zc : HA.EZCommutes G H) (zd : HA.EZCommutes F V)
    (hs : ∀ x y z, HEq (j (i (x,y),z)) (l (x,k (y,z))))
    (hm : ∀ (x x' : A) (y y' : B) (z z' : C) (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
      HEq ((assocIso (F.obj x x' u) (G.obj y y' v) (H.obj z z' w)).inv ≫
        HA.tensorMap (a.app (x,y) (x',y') ⟨u,v⟩) (𝟙 _) ≫
          b.app (i (x,y),z) (i (x',y'),z') ⟨hi.monotone ⟨u,v⟩,w⟩)
        (HA.tensorMap (𝟙 _) (c.app (y,z) (y',z') ⟨v,w⟩) ≫
          d.app (x,k (y,z)) (x',k (y',z')) ⟨u,hk.monotone ⟨v,w⟩⟩)) :
    HEq ((assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).inv ≫
      HA.tensorMap (HA.ezArrow za ≫ HA.totalMap a ≫ reindexTotal i hi U) (𝟙 _) ≫
        HA.ezArrow zb ≫ HA.totalMap b ≫ reindexTotal j hj (W s))
      (HA.tensorMap (𝟙 _) (HA.ezArrow zc ≫ HA.totalMap c ≫ reindexTotal k hk V) ≫
        HA.ezArrow zd ≫ HA.totalMap d ≫ reindexTotal l hl (W t)) := by
  subst t
  exact heq_of_eq ((Iso.inv_comp_eq _).mpr (ezTriple F G H U V (W s) i hi j hj k hk l hl a b c d
    za zb zc zd (fun x y z => eq_of_heq (hs x y z)) hm))

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
