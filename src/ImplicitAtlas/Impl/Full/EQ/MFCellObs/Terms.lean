import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Coordinates
import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Point
import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Laws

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


def tm (T : Tr) (u : ((Dg).X).Strata T) : Term R where
  I := c.Y.Idx T
  Y := c.Y.mf T
  A := implicitAtlasIndex (Dg).toFlowCategoryDiagram c.subAtlas.index T
  J := cornerIndex (Dg).toFlowCategoryDiagram c.subAtlas.index T u
  L := (c.subAtlas.atlas T u).atlas.lab
  obj := c.obsModel T u
  coord := frame c T u

def fa {T X : Tr} (d : FaceDatum T X) (u : ((Dg).X).Strata X) :
    Face (tm c X u) (tm c T (faceStratum (Dg).X d u)) where
  N := NewIdx (Set.range (faceIdx c.subAtlas.index d u))
  step := fs c d u
  pin := c.obsFaceStep d u
  r := faceIdx c.subAtlas.index d u
  coord := trackF c d u

def pr {T X Y : Tr} (d : ProdDatum T X Y) (u : ((Dg).X).Strata X) (v : ((Dg).X).Strata Y) :
    ProdStep (tm c X u) (tm c Y v) (tm c T (prodStratum (Dg).X d u v)) where
  N := NewIdx (Set.range (prodIdx c.subAtlas.index d u v))
  μ := (pm c d).1
  valid := (pm c d).2
  step := ps c d u v
  triv := rfl
  pin := c.obsProdStep d u v
  r := prodIdx c.subAtlas.index d u v
  coord := trackP c d u v

theorem ffAt {T X Y V : Tr} (a : FaceDatum T X) (b : FaceDatum T Y)
    (f : FaceDatum X V) (d : FaceDatum Y V)
    (h₁ : a.k.val < b.k.val) (h₂ : f.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val)
    (x : ((Dg).X).Strata V) :
    HEq ((fa c f x).hom ≫ (fa c a (faceStratum (Dg).X f x)).hom)
      ((fa c d x).hom ≫ (fa c b (faceStratum (Dg).X d x)).hom) := by
  have e := faceStratum_faceStratum (Dg).X a b f d h₁ h₂ h₃ x
  refine twoFaces (fa c f x) (fa c a (faceStratum (Dg).X f x))
    (fa c d x) (fa c b (faceStratum (Dg).X d x)) (congrArg (tm c T) e) (read_inj c T _) ?_
    (heq_of_eq (ffMor c a b f d h₁ h₂ h₃).symm) (heq_of_eq (Function.Embedding.ext fun _ => rfl))
  intro i
  change HEq (faceIdx c.subAtlas.index a _ (faceIdx c.subAtlas.index f x i))
    (faceIdx c.subAtlas.index b _ (faceIdx c.subAtlas.index d x i))
  refine FM.cornerIndex_heq (A := c.subAtlas) e (FM.slotFaces a b f d h₁ h₂ h₃ i.1.1) ?_
  simp only [faceIdx]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)


theorem leftAt {T X Y U V : Tr} (d : ProdDatum T X Y) (e : FaceDatum X U)
    (d' : ProdDatum V U Y) (e' : FaceDatum T V)
    (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
    (x : ((Dg).X).Strata U) (y : ((Dg).X).Strata Y) :
    HEq (HA.tensorMap (fa c e x).hom (𝟙 (tm c Y y).cx) ≫
        (pr c d (faceStratum (Dg).X e x) y).hom)
      ((pr c d' x y).hom ≫ (fa c e' (prodStratum (Dg).X d' x y)).hom) := by
  refine mixedLeft (fa c e x) (pr c d' x y) (pr c d (faceStratum (Dg).X e x) y)
    (fa c e' (prodStratum (Dg).X d' x y))
    (congrArg (tm c T) (prodStratum_faceStratum_left (Dg).X d e d' e' h₁ h₂ x y))
    (read_inj c T _) (FM.leftIdx (A := c.subAtlas) d e d' e' h₁ h₂ x y)
    (heq_of_eq (leftMor c d e d' e' h₁ h₂)) ?_
  intro j
  obtain ⟨j,rfl⟩ := toLex.surjective j
  cases j <;> rfl

theorem rightAt {T X Y U V : Tr} (d : ProdDatum T X Y) (e : FaceDatum Y U)
    (d' : ProdDatum V X U) (e' : FaceDatum T V)
    (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
    (x : ((Dg).X).Strata X) (y : ((Dg).X).Strata U) :
    HEq (HA.tensorMap (𝟙 (tm c X x).cx) (fa c e y).hom ≫
        (pr c d x (faceStratum (Dg).X e y)).hom)
      ((pr c d' x y).hom ≫ (fa c e' (prodStratum (Dg).X d' x y)).hom) := by
  refine mixedRight (fa c e y) (pr c d' x y) (pr c d x (faceStratum (Dg).X e y))
    (fa c e' (prodStratum (Dg).X d' x y))
    (congrArg (tm c T) (prodStratum_faceStratum_right (Dg).X d e d' e' h₁ h₂ x y))
    (read_inj c T _) (FM.rightIdx (A := c.subAtlas) d e d' e' h₁ h₂ x y)
    (heq_of_eq (rightMor c d e d' e' h₁ h₂)) ?_
  intro j
  obtain ⟨j,rfl⟩ := toLex.surjective j
  cases j <;> rfl

theorem tripleAt {T U V X Y Z' : Tr} (a : ProdDatum U X Y) (b : ProdDatum T U Z')
    (d : ProdDatum V Y Z') (e : ProdDatum T X V)
    (x : ((Dg).X).Strata X) (y : ((Dg).X).Strata Y) (z : ((Dg).X).Strata Z') :
    HEq ((assocIso (tm c X x).cx (tm c Y y).cx (tm c Z' z).cx).inv ≫
        HA.tensorMap (pr c a x y).hom (𝟙 _) ≫ (pr c b (prodStratum (Dg).X a x y) z).hom)
      (HA.tensorMap (𝟙 _) (pr c d y z).hom ≫ (pr c e x (prodStratum (Dg).X d y z)).hom) := by
  refine threeProducts (pr c a x y) (pr c b (prodStratum (Dg).X a x y) z)
    (pr c d y z) (pr c e x (prodStratum (Dg).X d y z))
    (congrArg (tm c T) (prodStratum_assoc (Dg).X a b d e x y z)) (read_inj c T _)
    ?_ (heq_of_eq (assocMor c a b d e)) ?_
  · rintro ((j|j)|j)
    · exact FM.idxA (A := c.subAtlas) a b d e x y z j
    · exact FM.idxB (A := c.subAtlas) a b d e x y z j
    · exact FM.idxC (A := c.subAtlas) a b d e x y z j
  · intro j
    obtain ⟨j,rfl⟩ := toLex.surjective j
    rcases j with j|j
    · obtain ⟨j,rfl⟩ := toLex.surjective j
      cases j <;> rfl
    · rfl
end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

