import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VApp
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Degree
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellLaws
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.HEqEZ
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem compEq {A B C : HA.ComplexOf R} {f f' : A ⟶ B} {g g' : B ⟶ C}
    (e : f=f') (k : g=g') : f ≫ g=f' ≫ g' := by subst f' g'; rfl

section
variable {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
  (c : FaceDatum X V) (d : FaceDatum Y V) (h₁ : a.k.val < b.k.val)
  (h₂ : c.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val)

include h₁ h₂ h₃


theorem ffCore (w : Stage data V) :
    HEq (faceVirtual data c w.h ≫ faceVirtual data a (faceStratum_mono D.X c w.h))
      (faceVirtual data d w.h ≫ faceVirtual data b (faceStratum_mono D.X d w.h)) := by
  have L := (compEq (w.fm_eq c) ((w.f c).fm_eq a)).trans
    (ActObs.totalMap_reindex_comp (G₁:=w.dg) (G₂:=(w.f c).dg) (G₃:=((w.f c).f a).dg)
      (w.fi c) (w.fi_strict c) ((w.f c).fi a) ((w.f c).fi_strict a)
      (w.fm c) ((w.f c).fm a))
  have H := (compEq (w.fm_eq d) ((w.f d).fm_eq b)).trans
    (ActObs.totalMap_reindex_comp (G₁:=w.dg) (G₂:=(w.f d).dg) (G₃:=((w.f d).f b).dg)
      (w.fi d) (w.fi_strict d) ((w.f d).fi b) ((w.f d).fi_strict b)
      (w.fm d) ((w.f d).fm b))
  refine (heq_of_eq L).trans (HEq.trans ?_ (heq_of_eq H.symm))
  exact ActObs.totalMap_reindex_congr (G := fun w : Stage data T => w.dg)
    (ffStage a b c d h₁ h₂ h₃ w) _ _ _ _ (ffFin a b c d h₁ h₂ h₃ w) _ _
    (fun I J e => ffCell a b c d h₁ h₂ h₃ ⟨w,I,J,e⟩)
end

theorem Stage.pm_eq (d : ProdDatum T X Y) (pin : ProductInput data d)
    (w : Stage data X) (v : Stage data Y) :
    prodCore d pin w.h v.h =
      HA.ezArrow (Stage.z w v) ≫ HA.totalMap (Stage.pm d pin w v) ≫
      reindexTotal (Stage.pi d pin w v) (Stage.pi_strict d pin w v) (Stage.p d w v).dg := by
  have h := growD_eq (pin.ident w.h v.h) (pin.units w.h v.h)
    (data.units T _) (pin.cycle w.t v.t).val (pin.cycle w.t v.t).closed
  have k := (raw_induced (pin.exterior w.h v.h)).choose_spec.choose_spec.2
  let P₀ := relDiagram (pin.atlas w.h v.h) R (pin.units w.h v.h) (fullSupport _)
  have A₀ := ActObs.totalMap_reindex_comp (G₁:=w.dg.tensor v.dg) (G₂:=P₀)
    (G₃:=(Stage.p d w v).dg)
    (fun s : Finset w.idx × Finset v.idx => productIndex s.1 s.2) productIndex_strictMono
    (enlI (pin.ident w.h v.h)) (enlStrict (pin.ident w.h v.h))
    (raw_induced (pin.exterior w.h v.h)).choose_spec.choose
    (growD (pin.ident w.h v.h) (pin.units w.h v.h) (data.units T _)
      (pin.cycle w.t v.t).val (pin.cycle w.t v.t).closed)
  unfold prodCore prodComponent
  rewrite [← Category.assoc]
  exact (compEq k h).trans ((Category.assoc _ _ _).trans
    (congrArg (HA.ezArrow (Stage.z w v) ≫ ·) A₀))

section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂


theorem leftCore (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Stage data X') (v : Stage data Y) :
    HEq (prodCore d' pin' w.h v.h ≫ faceVirtual data e' (Stage.p d' w v).h)
      (HA.tensorMap (faceVirtual data e w.h) (𝟙 _) ≫
        prodCore d pin (w.f e).h v.h) := by
  have L := compEq (Stage.pm_eq d' pin' w v) ((Stage.p d' w v).fm_eq e')
  have H := compEq (tensEq (w.fm_eq e) (totalId v.dg).symm)
    (Stage.pm_eq d pin (w.f e) v)
  refine (heq_of_eq L).trans (HEq.trans ?_ (heq_of_eq H.symm))
  exact mixedHEq (F₁:=w.dg) (G₁:=v.dg) (K₁:=(Stage.p d' w v).dg)
    (F₂:=(w.f e).dg) (G₂:=v.dg) (fun s : Stage data T => s.dg)
    (leftStage d e d' e' h₁ h₂ w v).symm
    (w.fi e) (w.fi_strict e) (fun x => x) strictMono_id
    ((Stage.p d' w v).fi e') ((Stage.p d' w v).fi_strict e')
    (Stage.pi d' pin' w v) (Stage.pi_strict d' pin' w v)
    (Stage.pi d pin (w.f e) v) (Stage.pi_strict d pin (w.f e) v)
    (w.fm e) (HA.DiagramHom.id v.dg) ((Stage.p d' w v).fm e')
    (Stage.pm d' pin' w v) (Stage.pm d pin (w.f e) v)
    (Stage.z w v) (Stage.z (w.f e) v)
    (fun x => (leftFin d e d' e' h₁ h₂ pin pin' w v x.1 x.2).symm)
    (fun x y h => leftCell d e d' e' h₁ h₂ pin pin' ⟨w,x.1,y.1,h.1⟩ ⟨v,x.2,y.2,h.2⟩)
end
section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂


theorem rightCore (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Stage data X) (v : Stage data Y') :
    HEq (prodCore d' pin' w.h v.h ≫ faceVirtual data e' (Stage.p d' w v).h)
      (HA.tensorMap (𝟙 _) (faceVirtual data e v.h) ≫
        prodCore d pin w.h (v.f e).h) := by
  have L := compEq (Stage.pm_eq d' pin' w v) ((Stage.p d' w v).fm_eq e')
  have H := compEq (tensEq (totalId w.dg).symm (v.fm_eq e))
    (Stage.pm_eq d pin w (v.f e))
  refine (heq_of_eq L).trans (HEq.trans ?_ (heq_of_eq H.symm))
  exact mixedHEq (F₁:=w.dg) (G₁:=v.dg) (K₁:=(Stage.p d' w v).dg)
    (F₂:=w.dg) (G₂:=(v.f e).dg) (fun s : Stage data T => s.dg)
    (rightStage d e d' e' h₁ h₂ w v).symm
    (fun x => x) strictMono_id (v.fi e) (v.fi_strict e)
    ((Stage.p d' w v).fi e') ((Stage.p d' w v).fi_strict e')
    (Stage.pi d' pin' w v) (Stage.pi_strict d' pin' w v)
    (Stage.pi d pin w (v.f e)) (Stage.pi_strict d pin w (v.f e))
    (HA.DiagramHom.id w.dg) (v.fm e) ((Stage.p d' w v).fm e')
    (Stage.pm d' pin' w v) (Stage.pm d pin w (v.f e))
    (Stage.z w v) (Stage.z w (v.f e))
    (fun x => (rightFin d e d' e' h₁ h₂ pin pin' w v x.1 x.2).symm)
    (fun x y h => rightCell d e d' e' h₁ h₂ pin pin' ⟨w,x.1,y.1,h.1⟩ ⟨v,x.2,y.2,h.2⟩)
end
section
variable {T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)

theorem tripleCore (p₁ : ProductInput data d₁) (p₂ : ProductInput data d₂)
    (p₃ : ProductInput data d₃) (p₄ : ProductInput data d₄)
    (w : Stage data A₁) (v : Stage data B) (u : Stage data C) :
    HEq ((assocIso w.cx v.cx u.cx).inv ≫ HA.tensorMap (prodCore d₁ p₁ w.h v.h) (𝟙 _) ≫
        prodCore d₂ p₂ (Stage.p d₁ w v).h u.h)
      (HA.tensorMap (𝟙 _) (prodCore d₃ p₃ v.h u.h) ≫
        prodCore d₄ p₄ w.h (Stage.p d₃ v u).h) := by
  have L := compEq (rfl : (assocIso w.cx v.cx u.cx).inv = _)
    (compEq (tensEq (Stage.pm_eq d₁ p₁ w v) (rfl : 𝟙 u.cx = _))
      (Stage.pm_eq d₂ p₂ (Stage.p d₁ w v) u))
  have H := compEq (tensEq (rfl : 𝟙 w.cx = _) (Stage.pm_eq d₃ p₃ v u))
    (Stage.pm_eq d₄ p₄ w (Stage.p d₃ v u))
  refine (heq_of_eq L).trans (HEq.trans ?_ (heq_of_eq H.symm))
  exact ezHEq (fun s : Stage data T => s.dg) (tripleStage d₁ d₂ d₃ d₄ w v u)
    w.dg v.dg u.dg (Stage.p d₁ w v).dg (Stage.p d₃ v u).dg
    (Stage.pi d₁ p₁ w v) (Stage.pi_strict d₁ p₁ w v)
    (Stage.pi d₂ p₂ (Stage.p d₁ w v) u) (Stage.pi_strict d₂ p₂ (Stage.p d₁ w v) u)
    (Stage.pi d₃ p₃ v u) (Stage.pi_strict d₃ p₃ v u)
    (Stage.pi d₄ p₄ w (Stage.p d₃ v u)) (Stage.pi_strict d₄ p₄ w (Stage.p d₃ v u))
    (Stage.pm d₁ p₁ w v) (Stage.pm d₂ p₂ (Stage.p d₁ w v) u)
    (Stage.pm d₃ p₃ v u) (Stage.pm d₄ p₄ w (Stage.p d₃ v u))
    (Stage.z w v) (Stage.z (Stage.p d₁ w v) u) (Stage.z v u) (Stage.z w (Stage.p d₃ v u))
    (tripleFin d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ w v u)
    (fun i i' j j' k k' a b c => tripleCell d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄
      ⟨w,i,i',a⟩ ⟨v,j,j',b⟩ ⟨u,k,k',c⟩)
end

theorem raw (data : AugmentationData A R)
    (p : ∀ {T X Y : FlowTriple P} (d : ProdDatum T X Y), ProductInput data d) : Raw data p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro T U V A₁ B C a b c d i i' j j' k k' l m n
    exact tripleCore a b c d (p a) (p b) (p c) (p d) ⟨i,i',l⟩ ⟨j,j',m⟩ ⟨k,k',n⟩
  · intro T X Y V a b c d h₁ h₂ h₃ s t u
    exact ffCore a b c d h₁ h₂ h₃ (data:=data) ⟨s,t,u⟩
  · intro T X Y V W d e d' e' h₁ h₂ x x' y y' u v
    exact leftCore d e d' e' h₁ h₂ (p d) (p d') ⟨x,x',u⟩ ⟨y,y',v⟩
  · intro T X Y V W d e d' e' h₁ h₂ x x' y y' u v
    exact rightCore d e d' e' h₁ h₂ (p d) (p d') ⟨x,x',u⟩ ⟨y,y',v⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
