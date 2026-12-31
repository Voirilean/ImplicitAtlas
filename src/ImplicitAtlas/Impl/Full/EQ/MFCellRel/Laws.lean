import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Diagram
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Layers

/-! Pardon, arXiv:1309.2370v6, §7.3: the four composition laws of the relative complexes of an
augmented resolution cell follow from the corresponding identities on the terms of the stratum
diagrams. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

section Maps
variable {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}

/-- The face morphism followed by the boundary arrow. -/
def rF (d : FA.FaceDatum T X) :
    HA.DiagramHom (rD c X)
      (comapDiagram (FA.faceStratum (W := (Dg c).X) d)
        (faceStratum_strictMono (D := Dg c) d) (rD c T)) :=
  (bF c d).comp (comapHom _ (faceStratum_strictMono (D := Dg c) d) (uApp c T))

/-- The product morphism followed by the boundary arrow. -/
def rP (d : FA.ProdDatum T X Y) :
    HA.DiagramHom ((rD c X).tensor (rD c Y))
      (comapDiagram (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
        FA.prodStratum (W := (Dg c).X) d z.1 z.2)
        (prodStratum_strictMono (D := Dg c) d) (rD c T)) :=
  (bP c d).comp (comapHom _ (prodStratum_strictMono (D := Dg c) d) (uApp c T))

theorem nF_nU (d : FA.FaceDatum T X) :
    nF c d ≫ nU c T =
      HA.totalMap (rF c d) ≫
        reindexTotal (FA.faceStratum (W := (Dg c).X) d) (faceStratum_strictMono (D := Dg c) d)
          (rD c T) :=
  FM.postTotal _ (faceStratum_strictMono (D := Dg c) d) (bF c d) (uApp c T)

/-- The product map into the boundary complex, on the total complex of the tensor diagram. -/
def prodT (d : FA.ProdDatum T X Y) : HA.tensorCx (rK c X) (rK c Y) ⟶ bK c T :=
  HA.ezArrow (ezR c X Y) ≫ HA.totalMap (bP c d) ≫
    reindexTotal (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
      FA.prodStratum (W := (Dg c).X) d z.1 z.2) (prodStratum_strictMono (D := Dg c) d) (bD c T)

/-- The product map into the relative complex, on the total complex of the tensor diagram. -/
def prodR (d : FA.ProdDatum T X Y) : HA.tensorCx (rK c X) (rK c Y) ⟶ rK c T :=
  HA.ezArrow (ezR c X Y) ≫ HA.totalMap (rP c d) ≫
    reindexTotal (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
      FA.prodStratum (W := (Dg c).X) d z.1 z.2) (prodStratum_strictMono (D := Dg c) d) (rD c T)

theorem nP_nU (d : FA.ProdDatum T X Y) :
    nP c d ≫ nU c T = FM.compareTensor (rK c X) (rK c Y) ≫ prodR c d := by
  unfold nP nU prodR
  rw [Category.assoc, Category.assoc]
  exact congrArg (FM.compareTensor (rK c X) (rK c Y) ≫ ·)
    (congrArg (HA.ezArrow (ezR c X Y) ≫ ·)
      (FM.postTotal _ (prodStratum_strictMono (D := Dg c) d) (bP c d) (uApp c T)))
end Maps

/-- Face--face on the terms of the diagrams. -/
def TermFaceFace : Prop :=
  ∀ {T X Y V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y) (p : FA.FaceDatum X V) (q : FA.FaceDatum Y V),
    a.k.val < b.k.val → p.k.val = b.k.val - 1 → q.k.val = a.k.val →
    ∀ {s t : (Dg c).X.Strata V} (h : s ≤ t),
      HEq ((rF c p).app s t h ≫
          (bF c a).app _ _ (faceStratum_mono (Dg c).X p h))
        ((rF c q).app s t h ≫
          (bF c b).app _ _ (faceStratum_mono (Dg c).X q h))

/-- Face times product on the left, on the terms of the diagrams. -/
def TermLeft : Prop :=
  ∀ {T X Y X' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X X') (d' : FA.ProdDatum T' X' Y)
    (e' : FA.FaceDatum T T'), e'.k.val = e.k.val → d'.k.val + 1 = d.k.val →
    ∀ {x x' : (Dg c).X.Strata X'} {y y' : (Dg c).X.Strata Y} (h : x ≤ x') (k : y ≤ y'),
      HEq ((rP c d').app (x, y) (x', y') ⟨h, k⟩ ≫
          (bF c e').app _ _ (prodStratum_mono (Dg c).X d' h k))
        (HA.tensorMap ((rF c e).app x x' h) (𝟙 ((rD c Y).obj y y' k)) ≫
          (bP c d).app (FA.faceStratum (W := (Dg c).X) e x, y)
            (FA.faceStratum (W := (Dg c).X) e x', y') ⟨faceStratum_mono (Dg c).X e h, k⟩)

/-- Face times product on the right, on the terms of the diagrams. -/
def TermRight : Prop :=
  ∀ {T X Y Y' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y Y') (d' : FA.ProdDatum T' X Y')
    (e' : FA.FaceDatum T T'), d'.k.val = d.k.val → e'.k.val = d.k.val + e.k.val →
    ∀ {x x' : (Dg c).X.Strata X} {y y' : (Dg c).X.Strata Y'} (h : x ≤ x') (k : y ≤ y'),
      HEq ((rP c d').app (x, y) (x', y') ⟨h, k⟩ ≫
          (bF c e').app _ _ (prodStratum_mono (Dg c).X d' h k))
        (HA.tensorMap (𝟙 ((rD c X).obj x x' h)) ((rF c e).app y y' k) ≫
          (bP c d).app (x, FA.faceStratum (W := (Dg c).X) e y)
            (x', FA.faceStratum (W := (Dg c).X) e y') ⟨h, faceStratum_mono (Dg c).X e k⟩)

/-- Product associativity on the terms of the diagrams. -/
def TermAssoc : Prop :=
  ∀ {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
    (d₄ : FA.ProdDatum T A₁ T₂)
    {x x' : (Dg c).X.Strata A₁} {y y' : (Dg c).X.Strata B} {z z' : (Dg c).X.Strata C}
    (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
    HEq ((assocIso ((rD c A₁).obj x x' u) ((rD c B).obj y y' v) ((rD c C).obj z z' w)).inv ≫
        HA.tensorMap ((rP c d₁).app (x, y) (x', y') ⟨u, v⟩) (𝟙 ((rD c C).obj z z' w)) ≫
          (bP c d₂).app (FA.prodStratum (W := (Dg c).X) d₁ x y, z)
            (FA.prodStratum (W := (Dg c).X) d₁ x' y', z')
            ⟨prodStratum_mono (Dg c).X d₁ u v, w⟩)
      (HA.tensorMap (𝟙 ((rD c A₁).obj x x' u)) ((rP c d₃).app (y, z) (y', z') ⟨v, w⟩) ≫
          (bP c d₄).app (x, FA.prodStratum (W := (Dg c).X) d₃ y z)
            (x', FA.prodStratum (W := (Dg c).X) d₃ y' z')
            ⟨u, prodStratum_mono (Dg c).X d₃ v w⟩)

theorem faceFace_of (hf : TermFaceFace c)
    {T X Y V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y) (p : FA.FaceDatum X V) (q : FA.FaceDatum Y V)
    (h₁ : a.k.val < b.k.val) (h₂ : p.k.val = b.k.val - 1) (h₃ : q.k.val = a.k.val) :
    nF c p ≫ nU c X ≫ nF c a = nF c q ≫ nU c Y ≫ nF c b := by
  have eqs := ResolutionPullback.Atlas.faceStratum_faceStratum (Dg c).X a b p q h₁ h₂ h₃
  simp only [← Category.assoc, nF_nU]
  unfold nF
  simp only [ActObs.totalMap_reindex_comp]
  refine eq_of_heq (ActObs.totalMap_reindex_congr (G := fun T => bD c T) rfl
    _ _ _ _ (fun v => heq_of_eq (eqs v)) _ _ fun s t h => ?_)
  exact hf a b p q h₁ h₂ h₃ h

theorem left_of (hf : TermLeft c)
    {T X Y X' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X X') (d' : FA.ProdDatum T' X' Y)
    (e' : FA.FaceDatum T T') (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val) :
    HA.tensorMap (nF c e ≫ nU c X) (𝟙 (rK c Y)) ≫ prodT c d = prodR c d' ≫ nF c e' := by
  rewrite [nF_nU]
  symm
  have HV := ActObs.prod_square (F₁ := rD c X') (G₁ := rD c Y) (K₁ := rD c T')
    (F₂ := rD c X) (G₂ := rD c Y) (K₂ := bD c T)
    (FA.faceStratum (W := (Dg c).X) e) (faceStratum_strictMono (D := Dg c) e)
    (fun s => s) strictMono_id
    (FA.faceStratum (W := (Dg c).X) e') (faceStratum_strictMono (D := Dg c) e')
    (fun p => FA.prodStratum (W := (Dg c).X) d' p.1 p.2) (prodStratum_strictMono (D := Dg c) d')
    (fun p => FA.prodStratum (W := (Dg c).X) d p.1 p.2) (prodStratum_strictMono (D := Dg c) d)
    (rF c e) (HA.DiagramHom.id (rD c Y)) (bF c e') (rP c d') (bP c d)
    (ezR c X' Y) (ezR c X Y)
    (fun p => (ResolutionPullback.Atlas.prodStratum_faceStratum_left (Dg c).X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => hf d e d' e' h₁ h₂ h.1 h.2)
  exact HV.trans (congrArg (fun m => HA.tensorMap
    (HA.totalMap (rF c e) ≫ reindexTotal (FA.faceStratum (W := (Dg c).X) e)
      (faceStratum_strictMono (D := Dg c) e) (rD c X)) m ≫ prodT c d) (FM.totalId (rD c Y)))

theorem right_of (hf : TermRight c)
    {T X Y Y' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y Y') (d' : FA.ProdDatum T' X Y')
    (e' : FA.FaceDatum T T') (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val) :
    HA.tensorMap (𝟙 (rK c X)) (nF c e ≫ nU c Y) ≫ prodT c d = prodR c d' ≫ nF c e' := by
  rewrite [nF_nU]
  symm
  have HV := ActObs.prod_square (F₁ := rD c X) (G₁ := rD c Y') (K₁ := rD c T')
    (F₂ := rD c X) (G₂ := rD c Y) (K₂ := bD c T)
    (fun s => s) strictMono_id
    (FA.faceStratum (W := (Dg c).X) e) (faceStratum_strictMono (D := Dg c) e)
    (FA.faceStratum (W := (Dg c).X) e') (faceStratum_strictMono (D := Dg c) e')
    (fun p => FA.prodStratum (W := (Dg c).X) d' p.1 p.2) (prodStratum_strictMono (D := Dg c) d')
    (fun p => FA.prodStratum (W := (Dg c).X) d p.1 p.2) (prodStratum_strictMono (D := Dg c) d)
    (HA.DiagramHom.id (rD c X)) (rF c e) (bF c e') (rP c d') (bP c d)
    (ezR c X Y') (ezR c X Y)
    (fun p => (ResolutionPullback.Atlas.prodStratum_faceStratum_right (Dg c).X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => hf d e d' e' h₁ h₂ h.1 h.2)
  exact HV.trans (congrArg (fun m => HA.tensorMap m
    (HA.totalMap (rF c e) ≫ reindexTotal (FA.faceStratum (W := (Dg c).X) e)
      (faceStratum_strictMono (D := Dg c) e) (rD c Y)) ≫ prodT c d) (FM.totalId (rD c X)))

theorem assoc_of (hf : TermAssoc c)
    {T T₁ T₂ A₁ B C : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d₁ : FA.ProdDatum T₁ A₁ B) (d₂ : FA.ProdDatum T T₁ C) (d₃ : FA.ProdDatum T₂ B C)
    (d₄ : FA.ProdDatum T A₁ T₂) :
    HA.tensorMap (prodR c d₁) (𝟙 (rK c C)) ≫ prodT c d₂ =
      (assocIso (rK c A₁) (rK c B) (rK c C)).hom ≫
        HA.tensorMap (𝟙 (rK c A₁)) (prodR c d₃) ≫ prodT c d₄ := by
  have HV := FM.ezTriple (rD c A₁) (rD c B) (rD c C) (rD c T₁) (rD c T₂) (bD c T)
    (fun q => FA.prodStratum (W := (Dg c).X) d₁ q.1 q.2) (prodStratum_strictMono (D := Dg c) d₁)
    (fun q => FA.prodStratum (W := (Dg c).X) d₂ q.1 q.2) (prodStratum_strictMono (D := Dg c) d₂)
    (fun q => FA.prodStratum (W := (Dg c).X) d₃ q.1 q.2) (prodStratum_strictMono (D := Dg c) d₃)
    (fun q => FA.prodStratum (W := (Dg c).X) d₄ q.1 q.2) (prodStratum_strictMono (D := Dg c) d₄)
    (rP c d₁) (bP c d₂) (rP c d₃) (bP c d₄)
    (ezR c A₁ B) (ezR c T₁ C) (ezR c B C) (ezR c A₁ T₂)
    (ResolutionPullback.Atlas.prodStratum_assoc (Dg c).X d₁ d₂ d₃ d₄)
    (fun x s y t z u h₁ h₂ h₃ => hf d₁ d₂ d₃ d₄ h₁ h₂ h₃)
  exact HV

theorem compositions_of (hf : TermFaceFace c) (hl : TermLeft c) (hr : TermRight c)
    (ha : TermAssoc c) : FM.Compositions (nF c) (nP c) (nU c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T T₁ T₂ A₁ B C a b d e
    exact FM.tripleOuter (nP c a) (nU c T₁) (prodT c b) (nP c d) (nU c T₂) (prodT c e)
      (prodR c a) (prodR c d) (nP_nU c a) (nP_nU c d) (assoc_of c ha a b d e)
  · intro T X Y V a b p q h₁ h₂ h₃
    exact faceFace_of c hf a b p q h₁ h₂ h₃
  · intro T X Y U W d e d' e' h₁ h₂
    exact FM.leftOuter (nF c e ≫ nU c X) (nP c d') (nU c W) (nF c e') (prodT c d)
      (prodR c d') (nP_nU c d') (left_of c hl d e d' e' h₁ h₂)
  · intro T X Y U W d e d' e' h₁ h₂
    exact FM.rightOuter (nF c e ≫ nU c Y) (nP c d') (nU c W) (nF c e') (prodT c d)
      (prodR c d') (nP_nU c d') (right_of c hr d e d' e' h₁ h₂)

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
