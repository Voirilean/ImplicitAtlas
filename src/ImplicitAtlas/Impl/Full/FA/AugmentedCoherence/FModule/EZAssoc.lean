import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsFace

/-! Associativity of multiplication on the two-sided total complexes.
Separate the Eilenberg–Zilber shuffle from the component identities. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA AugmentedFlow ActObs
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced (tensorHom ezArrow_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 1000000
variable {R : Type} [CommRing R]

theorem mappedMono {A B C D : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    [PartialOrder D] {f : A → B} {g : C → D} (h₁ : StrictMono f) (h₂ : StrictMono g) :
    StrictMono (Prod.map f g) := by
  intro x y hxy
  rcases Prod.lt_iff.1 hxy with ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩
  · exact Prod.lt_iff.2 (Or.inl ⟨h₁ k₁,h₂.monotone k₂⟩)
  · exact Prod.lt_iff.2 (Or.inr ⟨h₁.monotone k₁,h₂ k₂⟩)

theorem ezPair {S₁ S₂ S₁' S₂' : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂]
    [Fintype S₂] [PartialOrder S₁'] [Fintype S₁'] [PartialOrder S₂'] [Fintype S₂']
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {F₂ : HA.Diagram R S₁'}
    {G₂ : HA.Diagram R S₂'} (σ₁ : S₁ → S₁') (h₁ : StrictMono σ₁) (σ₂ : S₂ → S₂')
    (h₂ : StrictMono σ₂) (hm' : StrictMono (Prod.map σ₁ σ₂))
    (α₁ : HA.DiagramHom F₁ (comapDiagram σ₁ h₁ F₂))
    (α₂ : HA.DiagramHom G₁ (comapDiagram σ₂ h₂ G₂))
    (z : HA.EZCommutes F₁ G₁) (z' : HA.EZCommutes F₂ G₂) :
    HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂)
        (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫ HA.ezArrow z' =
      HA.ezArrow z ≫ (HA.totalMap (tensorHomProd σ₁ h₁ σ₂ h₂ hm' α₁ α₂) ≫
        reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂)) := by
  have hz : HA.EZCommutes (comapDiagram σ₁ h₁ F₂) (comapDiagram σ₂ h₂ G₂) :=
    ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R _ _ _ _
  let t := tensorHomProd σ₁ h₁ σ₂ h₂ hm' α₁ α₂
  have a1 := ezArrow_reindex σ₁ h₁ σ₂ h₂ F₂ G₂ z' hz hm'
  have a2 := ezArrow_natural α₁ α₂ z hz
  have a3 : HA.totalMap (tensorHom α₁ α₂) ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂) =
      HA.totalMap t ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂) := rfl
  rw [HA.tensorMap_comp]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (HA.tensorMap (HA.totalMap α₁) (HA.totalMap α₂) ≫ ·) a1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂)) a2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (HA.ezArrow z ≫ ·) a3


theorem totalSame {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S) :
    HA.totalMap (HA.DiagramHom.id F) ≫ reindexTotal (fun s => s) strictMono_id F =
      𝟙 _ := by
  rw [HA.totalMap_id, reindexTotal_id]
  exact Category.id_comp _

theorem ezComposeLeft {A B C D : HA.ComplexOf R} (f : A ⟶ B) (g : B ⟶ C) :
    HA.tensorMap (f ≫ g) (𝟙 D) = HA.tensorMap f (𝟙 D) ≫ HA.tensorMap g (𝟙 D) := by
  rw [← HA.tensorMap_comp, Category.id_comp]

theorem ezComposeRight {A B C D : HA.ComplexOf R} (f : A ⟶ B) (g : B ⟶ C) :
    HA.tensorMap (𝟙 D) (f ≫ g) = HA.tensorMap (𝟙 D) f ≫ HA.tensorMap (𝟙 D) g := by
  rw [← HA.tensorMap_comp, Category.id_comp]


theorem ezCalc {A B C D E K L M V W : HA.ComplexOf R}
    (a : HA.tensorCx A B ⟶ D) (a' : D ⟶ K)
    (b : HA.tensorCx K C ⟶ L) (b' : L ⟶ W)
    (c : HA.tensorCx B C ⟶ E) (c' : E ⟶ M)
    (d : HA.tensorCx A M ⟶ V) (d' : V ⟶ W)
    {P Q : HA.ComplexOf R}
    (f : HA.tensorCx D C ⟶ P) (g : HA.tensorCx A E ⟶ Q)
    (z : Q ⟶ P) (v : P ⟶ L) (w : Q ⟶ V)
    (hx : HA.tensorMap a' (𝟙 C) ≫ b = f ≫ v)
    (hy : HA.tensorMap (𝟙 A) c' ≫ d = g ≫ w)
    (ht : HA.tensorMap a (𝟙 C) ≫ f =
      (assocIso A B C).hom ≫ HA.tensorMap (𝟙 A) c ≫ g ≫ z)
    (hw : z ≫ v ≫ b' = w ≫ d') :
    HA.tensorMap (a ≫ a') (𝟙 C) ≫ b ≫ b' =
      (assocIso A B C).hom ≫ HA.tensorMap (𝟙 A) (c ≫ c') ≫ d ≫ d' := by
  rw [ezComposeLeft, ezComposeRight, Category.assoc, Category.assoc (HA.tensorMap (𝟙 A) c),
    ← Category.assoc _ b, hx, ← Category.assoc _ d, hy, Category.assoc f,
    Category.assoc g, ← Category.assoc _ f, ht, Category.assoc, Category.assoc,
    Category.assoc, hw]

theorem ezTriple {A B C I J K : Type}
    [PartialOrder A] [Fintype A] [PartialOrder B] [Fintype B] [PartialOrder C] [Fintype C]
    [PartialOrder I] [Fintype I] [PartialOrder J] [Fintype J] [PartialOrder K] [Fintype K]
    (F : HA.Diagram R A) (G : HA.Diagram R B) (H : HA.Diagram R C)
    (U : HA.Diagram R I) (V : HA.Diagram R J) (W : HA.Diagram R K)
    (i : A × B → I) (hi : StrictMono i) (j : I × C → K) (hj : StrictMono j)
    (k : B × C → J) (hk : StrictMono k) (l : A × J → K) (hl : StrictMono l)
    (a : HA.DiagramHom (F.tensor G) (comapDiagram i hi U))
    (b : HA.DiagramHom (U.tensor H) (comapDiagram j hj W))
    (c : HA.DiagramHom (G.tensor H) (comapDiagram k hk V))
    (d : HA.DiagramHom (F.tensor V) (comapDiagram l hl W))
    (za : HA.EZCommutes F G) (zb : HA.EZCommutes U H)
    (zc : HA.EZCommutes G H) (zd : HA.EZCommutes F V)
    (hs : ∀ x y z, j (i (x,y),z) = l (x,k (y,z)))
    (hm : ∀ (x x' : A) (y y' : B) (z z' : C) (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
      HEq ((assocIso (F.obj x x' u) (G.obj y y' v) (H.obj z z' w)).inv ≫
        HA.tensorMap (a.app (x,y) (x',y') ⟨u,v⟩) (𝟙 _) ≫
          b.app (i (x,y),z) (i (x',y'),z') ⟨hi.monotone ⟨u,v⟩,w⟩)
        (HA.tensorMap (𝟙 _) (c.app (y,z) (y',z') ⟨v,w⟩) ≫
          d.app (x,k (y,z)) (x',k (y',z')) ⟨u,hk.monotone ⟨v,w⟩⟩)) :
    HA.tensorMap (HA.ezArrow za ≫ HA.totalMap a ≫ reindexTotal i hi U) (𝟙 _) ≫
        HA.ezArrow zb ≫ HA.totalMap b ≫ reindexTotal j hj W =
      (assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).hom ≫
        HA.tensorMap (𝟙 _) (HA.ezArrow zc ≫ HA.totalMap c ≫ reindexTotal k hk V) ≫
        HA.ezArrow zd ≫ HA.totalMap d ≫ reindexTotal l hl W := by
  have zL : HA.EZCommutes (F.tensor G) H := XP.diagram_ez_commutes_proved R _ _ _ _
  have zR : HA.EZCommutes F (G.tensor H) := XP.diagram_ez_commutes_proved R _ _ _ _
  have hL := mappedMono hi (strictMono_id : StrictMono (fun x : C => x))
  have hR := mappedMono (strictMono_id : StrictMono (fun x : A => x)) hk
  have hβ : StrictMono (fun s : A × B × C => ((s.1,s.2.1),s.2.2)) := by
    intro s t h
    exact ⟨⟨⟨h.le.1,h.le.2.1⟩,h.le.2.2⟩,fun g => h.2 ⟨g.1.1,g.1.2,g.2⟩⟩
  have h₁ := ezPair (F₁ := F.tensor G) (G₁ := H) (F₂ := U) (G₂ := H) i hi (fun x : C => x) strictMono_id hL a
    (HA.DiagramHom.id H) zL zb
  have h₂ := ezPair (F₁ := F) (G₁ := G.tensor H) (F₂ := F) (G₂ := V) (fun x : A => x) strictMono_id k hk hR
    (HA.DiagramHom.id F) c zR zd
  rw [totalSame H] at h₁
  rw [totalSame F] at h₂
  let t₁ := tensorHomProd i hi (fun x : C => x) strictMono_id hL a (HA.DiagramHom.id H)
  let t₂ := tensorHomProd (fun x : A => x) strictMono_id k hk hR (HA.DiagramHom.id F) c
  refine ezCalc (HA.ezArrow za) (HA.totalMap a ≫ reindexTotal i hi U)
    (HA.ezArrow zb) (HA.totalMap b ≫ reindexTotal j hj W)
    (HA.ezArrow zc) (HA.totalMap c ≫ reindexTotal k hk V)
    (HA.ezArrow zd) (HA.totalMap d ≫ reindexTotal l hl W)
    (HA.ezArrow zL) (HA.ezArrow zR)
    (HA.totalMap (tripleHom F G H hβ) ≫
      reindexTotal (fun s : A × B × C => ((s.1,s.2.1),s.2.2)) hβ ((F.tensor G).tensor H))
    (HA.totalMap t₁ ≫ reindexTotal _ hL (U.tensor H))
    (HA.totalMap t₂ ≫ reindexTotal _ hR (F.tensor V))
    h₁ h₂ (ez_assoc F G H za zc zL zR hβ) ?_
  have e₁ := totalMap_reindex_comp (G₁ := (F.tensor G).tensor H) (G₂ := U.tensor H)
    (G₃ := W) _ hL _ hj t₁ b
  have e₂ := totalMap_reindex_comp (G₁ := F.tensor (G.tensor H)) (G₂ := F.tensor V)
    (G₃ := W) _ hR _ hl t₂ d
  have e₃ := totalMap_reindex_comp (G₁ := F.tensor (G.tensor H))
    (G₂ := (F.tensor G).tensor H) (G₃ := W) _ hβ _ (hj.comp hL) (tripleHom F G H hβ)
    (t₁.comp (comapHom _ hL b))
  refine (congrArg ((HA.totalMap (tripleHom F G H hβ) ≫
    reindexTotal _ hβ ((F.tensor G).tensor H)) ≫ ·) e₁).trans (e₃.trans (Eq.trans ?_ e₂.symm))
  refine eq_of_heq (totalMap_reindex_congr (G := fun _ : Unit => W) (i := ()) (i' := ())
    (G₁ := F.tensor (G.tensor H)) rfl _ _ ((hj.comp hL).comp hβ) (hl.comp hR)
    (fun s => heq_of_eq (hs s.1 s.2.1 s.2.2))
    ((tripleHom F G H hβ).comp (comapHom _ hβ (t₁.comp (comapHom _ hL b))))
    (t₂.comp (comapHom _ hR d)) (fun s t h => ?_))
  exact hm s.1 t.1 s.2.1 t.2.1 s.2.2 t.2.2 h.1 h.2.1 h.2.2

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
