import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VApp
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Degree
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Cells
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
set_option maxHeartbeats 415000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem compEq {A B C : HA.ComplexOf R} {f f' : A ⟶ B} {g g' : B ⟶ C}
    (e : f=f') (k : g=g') : f ≫ g=f' ≫ g' := by subst f' g'; rfl


def retag {K L K' L' : HA.ComplexOf R} (a : K=K') (b : L=L') (f : K ⟶ L) :
    K' ⟶ L' := eqToHom a.symm ≫ f ≫ eqToHom b

theorem retag_rfl {K L : HA.ComplexOf R} (f : K ⟶ L) : retag rfl rfl f=f := by
  simp [retag]

theorem Stage.objEq (w : Stage data T) : relV data T w.h = w.cx := by
  dsimp only [relV, virtualRel, Stage.cx, Stage.dg, Stage.atlas]
  rfl

theorem Stage.fObj (e : FaceDatum T X) (w : Stage data X) :
    relV data T (faceStratum_mono D.X e w.h) = (w.f e).cx := by
  dsimp only [relV, virtualRel, Stage.cx, Stage.dg, Stage.atlas, Stage.f]
  rfl

theorem Stage.pObj (d : ProdDatum T X Y) (w : Stage data X) (v : Stage data Y) :
    relV data T (prodStratum_mono D.X d w.h v.h) = (Stage.p d w v).cx := by
  dsimp only [relV, virtualRel, Stage.cx, Stage.dg, Stage.atlas, Stage.p]
  rfl

def Stage.vf (e : FaceDatum T X) (w : Stage data X) : w.cx ⟶ (w.f e).cx :=
  retag w.objEq (Stage.fObj e w) (faceVirtual data e w.h)

def Stage.vp (d : ProdDatum T X Y) (pin : ProductInput data d)
    (w : Stage data X) (v : Stage data Y) : HA.tensorCx w.cx v.cx ⟶ (Stage.p d w v).cx :=
  retag (congrArg₂ HA.tensorCx w.objEq v.objEq) (Stage.pObj d w v) (prodCore d pin w.h v.h)

theorem Stage.vf_eq (e : FaceDatum T X) (w : Stage data X) :
    w.vf e = HA.totalMap (w.fm e) ≫ reindexTotal (w.fi e) (w.fi_strict e) (w.f e).dg := by
  have h := w.fm_eq e
  dsimp only [Stage.vf, Stage.cx, Stage.dg, Stage.atlas, Stage.f, relV, virtualRel] at h ⊢
  rewrite [retag_rfl]
  exact h

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
