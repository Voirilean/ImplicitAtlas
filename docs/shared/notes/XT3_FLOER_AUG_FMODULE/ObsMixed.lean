import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.MixedIndex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Pin

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator (reindexTotal_id)

theorem faceSeeds (data : AugmentationData A R) {T X : FlowTriple P}
    (d : FaceDatum T X) (s : D.X.Strata X) :
    Preserves R (A.atlas X s).atlas.lab (A.atlas T (faceStratum D.X d s)).atlas.lab
      (data.seedAt X s) (data.seedAt T _) (faceIdx A.index d s) :=
  ⟨(data.ident.face_isRestriction d s).1, face_label data d s, face_seed data d s⟩

theorem idAdded (data : AugmentationData A R) (X : FlowTriple P) (s : D.X.Strata X) :
    IsAdded R (A.atlas X s).atlas.lab (A.atlas X s).atlas.lab (data.seedAt X s) id (𝟙 _) := by
  rw [← obsMap_self data X s]
  exact isAdded_restr data X (le_refl s)

/-- Reconcile the two final stratum presentations before comparing the added coordinates. -/
theorem squareHEq {α β γ ι κ T : Type}
    [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
    [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {μ : T → Type} [∀ t, DecidableEq (μ t)] [∀ t, Fintype (μ t)]
    {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
    {L' : GA.Labels.{0,0} ι} {M' : GA.Labels.{0,0} κ}
    {Q : GA.Labels.{0,0} (α ⊕ β)} {Q' : GA.Labels.{0,0} (ι ⊕ κ)}
    {r : α → ι} {s : β → κ} {j : α ⊕ β → γ}
    (U : ∀ t, GA.Labels.{0,0} (μ t)) (su : ∀ t, Seeds R (U t))
    {x y : T} (e : x = y) {i : ι ⊕ κ → μ x} {t : γ → μ y}
    (sl : Seeds R L') (sm : Seeds R M') (sn : Seeds R N)
    (hl : Preserves R L' (U x) sl (su x) (i ∘ Sum.inl))
    (hr : Preserves R M' (U x) sm (su x) (i ∘ Sum.inr))
    (ht : Preserves R N (U y) sn (su y) t) (hi : Function.Injective i)
    (eq : ∀ a, HEq (i (Sum.map r s a)) (t (j a)))
    {a : complex R L ⟶ complex R L'} {b : complex R M ⟶ complex R M'}
    {c : HA.tensorCx (complex R L') (complex R M') ⟶ complex R Q'}
    {d : complex R Q' ⟶ complex R (U x)}
    {u : HA.tensorCx (complex R L) (complex R M) ⟶ complex R Q}
    {v : complex R Q ⟶ complex R N} {w : complex R N ⟶ complex R (U y)}
    (ha : IsAdded R L L' sl r a) (hb : IsAdded R M M' sm s b)
    (hc : RepresentsCross R L' M' Q' c) (hd : IsAdded R Q' (U x) (su x) i d)
    (hu : RepresentsCross R L M Q u) (hv : IsAdded R Q N sn j v)
    (hw : IsAdded R N (U y) (su y) t w) :
    HEq (u ≫ v ≫ w) (HA.tensorMap a b ≫ c ≫ d) := by
  subst y
  exact heq_of_eq (blockSquare R sl sm sn (su x) hl hr ht hi
    (fun a => eq_of_heq (eq a)) ha hb hc hd hu hv hw).symm

theorem totalId {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S) :
    HA.totalMap (HA.DiagramHom.id F) ≫ reindexTotal (fun s => s) strictMono_id F =
      𝟙 _ := by
  rw [HA.totalMap_id, reindexTotal_id]
  exact Category.id_comp _
section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂

theorem leftApp (pin : ProductInput data d) (pin' : ProductInput data d')
    (s : D.X.Strata X') (t : D.X.Strata Y) :
    HEq (obsProdApp data pin' s t ≫ obsFaceApp data e' (prodStratum D.X d' s t))
      (HA.tensorMap (obsFaceApp data e s) (𝟙 _) ≫ obsProdApp data pin (faceStratum D.X e s) t) := by
  rw [obsProdApp_eq, obsProdApp_eq, Category.assoc]
  exact squareHEq (μ := cornerIndex D A.index T) (fun v => (A.atlas T v).atlas.lab)
    (data.seedAt T) (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ s t)
    _ _ _ (leftSeeds data d (faceStratum D.X e s) t) (rightSeeds data d (faceStratum D.X e s) t)
    (faceSeeds data e' _) (data.ident.prod_isRestrictionOfProd d _ _).1
    (leftIdx (A := A) d e d' e' h₁ h₂ s t)
    (isAdded_face data e s) (idAdded data Y t) (prodQ_cross data d pin (faceStratum D.X e s) t)
    (isAdded_prodW pin _ _) (prodQ_cross data d' pin' s t) (isAdded_prodW pin' s t)
    (isAdded_face data e' _)

theorem leftSquare (oc : ∀ t, ObsCoherent data t)
    {pin : ProductInput data d} {pin' : ProductInput data d'}
    (hp : ObsProdCoherent data pin) (hp' : ObsProdCoherent data pin')
    (fe : ObsFaceCoherent data e) (fe' : ObsFaceCoherent data e')
    (hz : HA.EZCommutes (obsDiag (oc X)) (obsDiag (oc Y)))
    (hz' : HA.EZCommutes (obsDiag (oc X')) (obsDiag (oc Y))) :
    HA.tensorMap (obsFace fe (oc X') (oc X)) (𝟙 _) ≫
        obsProd hp (oc X) (oc Y) (oc T) hz =
      obsProd hp' (oc X') (oc Y) (oc T') hz' ≫
        obsFace fe' (oc T') (oc T) := by
  symm
  erw [← totalId (obsDiag (oc Y))]
  refine prod_square (F₁ := obsDiag (oc X')) (G₁ := obsDiag (oc Y)) (K₁ := obsDiag (oc T'))
    (F₂ := obsDiag (oc X)) (G₂ := obsDiag (oc Y)) (K₂ := obsDiag (oc T))
    (faceStratum D.X e) (faceStratum_strictMono e) (fun s => s) strictMono_id
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (obsFaceHom fe (oc X') (oc X)) (HA.DiagramHom.id (obsDiag (oc Y)))
    (obsFaceHom fe' (oc T') (oc T))
    (obsProdHom hp' (oc X') (oc Y) (oc T')) (obsProdHom hp (oc X) (oc Y) (oc T))
    hz' hz (fun p => (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun _ p _ => ?_)
  dsimp only [obsFaceHom, obsProdHom, tensorDiagramHom, HA.DiagramHom.id]
  exact leftApp d e d' e' h₁ h₂ pin pin' p.1 p.2
end
section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂

theorem rightApp (pin : ProductInput data d) (pin' : ProductInput data d')
    (s : D.X.Strata X) (t : D.X.Strata Y') :
    HEq (obsProdApp data pin' s t ≫ obsFaceApp data e' (prodStratum D.X d' s t))
      (HA.tensorMap (𝟙 _) (obsFaceApp data e t) ≫ obsProdApp data pin s (faceStratum D.X e t)) := by
  rw [obsProdApp_eq, obsProdApp_eq, Category.assoc]
  exact squareHEq (μ := cornerIndex D A.index T) (fun v => (A.atlas T v).atlas.lab)
    (data.seedAt T) (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ s t)
    _ _ _ (leftSeeds data d s (faceStratum D.X e t)) (rightSeeds data d s (faceStratum D.X e t))
    (faceSeeds data e' _) (data.ident.prod_isRestrictionOfProd d _ _).1
    (rightIdx (A := A) d e d' e' h₁ h₂ s t)
    (idAdded data X s) (isAdded_face data e t) (prodQ_cross data d pin s (faceStratum D.X e t))
    (isAdded_prodW pin _ _) (prodQ_cross data d' pin' s t) (isAdded_prodW pin' s t)
    (isAdded_face data e' _)

theorem rightSquare (oc : ∀ t, ObsCoherent data t)
    {pin : ProductInput data d} {pin' : ProductInput data d'}
    (hp : ObsProdCoherent data pin) (hp' : ObsProdCoherent data pin')
    (fe : ObsFaceCoherent data e) (fe' : ObsFaceCoherent data e')
    (hz : HA.EZCommutes (obsDiag (oc X)) (obsDiag (oc Y)))
    (hz' : HA.EZCommutes (obsDiag (oc X)) (obsDiag (oc Y'))) :
    HA.tensorMap (𝟙 _) (obsFace fe (oc Y') (oc Y)) ≫
        obsProd hp (oc X) (oc Y) (oc T) hz =
      obsProd hp' (oc X) (oc Y') (oc T') hz' ≫
        obsFace fe' (oc T') (oc T) := by
  symm
  erw [← totalId (obsDiag (oc X))]
  refine prod_square (F₁ := obsDiag (oc X)) (G₁ := obsDiag (oc Y')) (K₁ := obsDiag (oc T'))
    (F₂ := obsDiag (oc X)) (G₂ := obsDiag (oc Y)) (K₂ := obsDiag (oc T)) 
    (fun s => s) strictMono_id (faceStratum D.X e) (faceStratum_strictMono e)
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (HA.DiagramHom.id (obsDiag (oc X))) (obsFaceHom fe (oc Y') (oc Y))
    (obsFaceHom fe' (oc T') (oc T))
    (obsProdHom hp' (oc X) (oc Y') (oc T')) (obsProdHom hp (oc X) (oc Y) (oc T))
    hz' hz (fun p => (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun _ p _ => ?_)
  dsimp only [obsFaceHom, obsProdHom, tensorDiagramHom, HA.DiagramHom.id]
  exact rightApp d e d' e' h₁ h₂ pin pin' p.1 p.2
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
