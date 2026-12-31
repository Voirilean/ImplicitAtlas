import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Terms
import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Transport

/-! The obstruction part of the MF-cell operations, Pardon (7.3.6)–(7.3.8), §8.7.4. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
namespace ImplicitAtlas.Impl.Full.EQ.MFCellObs
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4000
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ResolutionPinning ResolutionPullback.Atlas
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
open CellSteps
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)
local notation "Tr" => FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)
local notation "Dg" => (FA.ResolutionPullback.diagram E c.toSemiMap.toHom)


open ActObs

theorem fpin {T X : Tr} (d : FaceDatum T X) (s u : ((Dg).X).Strata X) (h : s ≤ u) :
    (c.obsFaceHom d).app s u h =
      (c.obsTermIso X s u h).hom ≫ (fa c d u).hom ≫
        (c.obsTermIso T _ _ (faceStratum_mono (Dg).X d h)).inv := by
  rw [c.obsFaceHom_pinned, Face.hom, Category.assoc] <;> rfl

theorem ppin {T X Y : Tr} (d : ProdDatum T X Y)
    (s u : ((Dg).X).Strata X × ((Dg).X).Strata Y) (h : s ≤ u) :
    (c.obsProdHom d).app s u h =
      HA.tensorMap (c.obsTermIso X s.1 u.1 h.1).hom (c.obsTermIso Y s.2 u.2 h.2).hom ≫
        (pr c d u.1 u.2).hom ≫ (c.obsTermIso T _ _ (prodStratum_mono (Dg).X d h.1 h.2)).inv :=
  c.obsProdHom_pinned d s u h

def prodMap {T X Y : Tr} (d : ProdDatum T X Y) : HA.tensorCx (c.obsK X) (c.obsK Y) ⟶ c.obsK T :=
  diagramObsProd (c.obsDiag X) (c.obsDiag Y) (c.obsDiag T)
    (fun p : ((Dg).X).Strata X × ((Dg).X).Strata Y => prodStratum (Dg).X d p.1 p.2)
    (prodStratum_strictMono (D := (Dg).toFlowCategoryDiagram) d)
    (c.obsProdHom d) (c.obsEZ d)

theorem pairFace {T X Y V : Tr} (a : FaceDatum T X) (b : FaceDatum T Y)
    (f : FaceDatum X V) (d : FaceDatum Y V)
    (h₁ : a.k.val < b.k.val) (h₂ : f.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val) :
    c.obsF f ≫ c.obsF a = c.obsF d ≫ c.obsF b := by
  have eqs := faceStratum_faceStratum (Dg).X a b f d h₁ h₂ h₃
  unfold MFCellPreData.obsF diagramObsFace
  erw [totalMap_reindex_comp, totalMap_reindex_comp]
  refine eq_of_heq (totalMap_reindex_congr (G := c.obsDiag) rfl _ _ _ _
    (fun x => heq_of_eq (eqs x)) _ _ fun s u h => ?_)
  change HEq ((c.obsFaceHom f).app s u h ≫ (c.obsFaceHom a).app _ _ (faceStratum_mono (Dg).X f h))
    ((c.obsFaceHom d).app s u h ≫ (c.obsFaceHom b).app _ _ (faceStratum_mono (Dg).X d h))
  rw [fpin,fpin,fpin,fpin,cancelMid,cancelMid]
  exact postIso (c.obsDiag T) (fun x => (tm c T x).cx) (c.obsTermIso T) (eqs s) (eqs u)
    (c.obsTermIso V s u h).hom (ffAt c a b f d h₁ h₂ h₃ u)

theorem leftFace {T X Y U V : Tr} (d : ProdDatum T X Y) (e : FaceDatum X U)
    (d' : ProdDatum V U Y) (e' : FaceDatum T V)
    (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val) :
    HA.tensorMap (c.obsF e) (𝟙 (c.obsK Y)) ≫ prodMap c d =
      prodMap c d' ≫ c.obsF e' := by
  symm
  have eqs := prodStratum_faceStratum_left (Dg).X d e d' e' h₁ h₂
  erw [← FM.totalId (c.obsDiag Y)]
  refine prod_square (F₁ := c.obsDiag U) (G₁ := c.obsDiag Y) (K₁ := c.obsDiag V)
    (F₂ := c.obsDiag X) (G₂ := c.obsDiag Y) (K₂ := c.obsDiag T)
    (faceStratum (Dg).X e) (faceStratum_strictMono e) (fun x => x) strictMono_id
    (faceStratum (Dg).X e') (faceStratum_strictMono e')
    (fun p => prodStratum (Dg).X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum (Dg).X d p.1 p.2) (prodStratum_strictMono d)
    (c.obsFaceHom e) (HA.DiagramHom.id (c.obsDiag Y))
    (c.obsFaceHom e') (c.obsProdHom d') (c.obsProdHom d) (c.obsEZ d') (c.obsEZ d)
    (fun p => (eqs p.1 p.2).symm) (fun s u h => ?_)
  dsimp only [HA.DiagramHom.id]
  rw [ppin, fpin, fpin, ppin, cancelMid, cancelLeft]
  exact (postIso (c.obsDiag T) (fun x => (tm c T x).cx) (c.obsTermIso T)
    (eqs s.1 s.2) (eqs u.1 u.2)
    (HA.tensorMap (c.obsTermIso U s.1 u.1 h.1).hom (c.obsTermIso Y s.2 u.2 h.2).hom)
    (leftAt c d e d' e' h₁ h₂ u.1 u.2)).symm

theorem rightFace {T X Y U V : Tr} (d : ProdDatum T X Y) (e : FaceDatum Y U)
    (d' : ProdDatum V X U) (e' : FaceDatum T V)
    (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val) :
    HA.tensorMap (𝟙 (c.obsK X)) (c.obsF e) ≫ prodMap c d =
      prodMap c d' ≫ c.obsF e' := by
  symm
  have eqs := prodStratum_faceStratum_right (Dg).X d e d' e' h₁ h₂
  erw [← FM.totalId (c.obsDiag X)]
  refine prod_square (F₁ := c.obsDiag X) (G₁ := c.obsDiag U) (K₁ := c.obsDiag V)
    (F₂ := c.obsDiag X) (G₂ := c.obsDiag Y) (K₂ := c.obsDiag T)
    (fun x => x) strictMono_id (faceStratum (Dg).X e) (faceStratum_strictMono e)
    (faceStratum (Dg).X e') (faceStratum_strictMono e')
    (fun p => prodStratum (Dg).X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum (Dg).X d p.1 p.2) (prodStratum_strictMono d)
    (HA.DiagramHom.id (c.obsDiag X)) (c.obsFaceHom e)
    (c.obsFaceHom e') (c.obsProdHom d') (c.obsProdHom d) (c.obsEZ d') (c.obsEZ d)
    (fun p => (eqs p.1 p.2).symm) (fun s u h => ?_)
  dsimp only [HA.DiagramHom.id]
  rw [ppin, fpin, fpin, ppin, cancelMid, cancelRight]
  exact (postIso (c.obsDiag T) (fun x => (tm c T x).cx) (c.obsTermIso T)
    (eqs s.1 s.2) (eqs u.1 u.2)
    (HA.tensorMap (c.obsTermIso X s.1 u.1 h.1).hom (c.obsTermIso U s.2 u.2 h.2).hom)
    (rightAt c d e d' e' h₁ h₂ u.1 u.2)).symm

theorem assocProduct {T U V X Y Z' : Tr} (a : ProdDatum U X Y) (b : ProdDatum T U Z')
    (d : ProdDatum V Y Z') (e : ProdDatum T X V) :
    HA.tensorMap (prodMap c a) (𝟙 (c.obsK Z')) ≫ prodMap c b =
      (assocIso (c.obsK X) (c.obsK Y) (c.obsK Z')).hom ≫
        HA.tensorMap (𝟙 _) (prodMap c d) ≫ prodMap c e := by
  have eqs := prodStratum_assoc (Dg).X a b d e
  refine FM.ezTriple (c.obsDiag X) (c.obsDiag Y) (c.obsDiag Z') (c.obsDiag U)
    (c.obsDiag V) (c.obsDiag T)
    (fun p => prodStratum (Dg).X a p.1 p.2) (prodStratum_strictMono a)
    (fun p => prodStratum (Dg).X b p.1 p.2) (prodStratum_strictMono b)
    (fun p => prodStratum (Dg).X d p.1 p.2) (prodStratum_strictMono d)
    (fun p => prodStratum (Dg).X e p.1 p.2) (prodStratum_strictMono e)
    (c.obsProdHom a) (c.obsProdHom b) (c.obsProdHom d) (c.obsProdHom e)
    (c.obsEZ a) (c.obsEZ b) (c.obsEZ d) (c.obsEZ e) eqs ?_
  intro x s y u z v h₁ h₂ h₃
  rw [ppin,ppin,ppin,ppin,cancelTriple,cancelRight]
  exact postIso (c.obsDiag T) (fun x => (tm c T x).cx) (c.obsTermIso T)
    (eqs x y z) (eqs s u v)
    (HA.tensorMap (c.obsTermIso X x s h₁).hom
      (HA.tensorMap (c.obsTermIso Y y u h₂).hom (c.obsTermIso Z' z v h₃).hom))
    (tripleAt c a b d e s u v)

/-- Pardon (7.3.6)–(7.3.8) on the augmented obstruction chains. -/
theorem obsCompositions : c.ObsCompositions := by
  refine ⟨?_,?_,?_,?_⟩
  · intro T U V X Y Z' a b d e
    simp only [Category.comp_id]
    exact FM.compareAssociative _ _ _ _ (assocProduct c a b d e)
  · intro T X Y V a b f d h₁ h₂ h₃
    simp only [Category.id_comp]
    exact pairFace c a b f d h₁ h₂ h₃
  · intro T X Y U V d e d' e' h₁ h₂
    simp only [MFCellPreData.obsP, Category.id_comp, Category.comp_id]
    rw [← tensorHom_id, ← Category.assoc, FM.compareTensor_natural, Category.assoc]
    exact (congrArg (FM.compareTensor (c.obsK U) (c.obsK Y) ≫ ·)
      (leftFace c d e d' e' h₁ h₂)).trans (Category.assoc _ _ _).symm
  · intro T X Y U V d e d' e' h₁ h₂
    simp only [MFCellPreData.obsP, Category.id_comp, Category.comp_id]
    rw [← id_tensorHom, ← Category.assoc, FM.compareTensor_natural, Category.assoc]
    exact (congrArg (FM.compareTensor (c.obsK X) (c.obsK U) ≫ ·)
      (rightFace c d e d' e' h₁ h₂)).trans (Category.assoc _ _ _).symm
end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

