import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.GrowDiag
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Double
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.VertexEval
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.FullArrow
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FaceExtendGeom.Main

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

structure Stage (data : AugmentationData A R) (T : FlowTriple P) where
  s : D.X.Strata T
  t : D.X.Strata T
  h : s ≤ t

namespace Stage
variable (B : Stage data T)
abbrev idx := cornerIndex D A.index T B.t
abbrev lab := (A.atlas T B.t).atlas.lab
abbrev dim := (A.atlas T B.t).baseStrata.dim ⟨B.s,B.h⟩
abbrev seed := data.seedAt T B.t
abbrev atlas := closedA data T B.h
abbrev dg : HA.Diagram R (Finset B.idx) :=
  relDiagram B.atlas R (data.units T B.t) (fullSupport _)
abbrev cx := HA.totalDiagram B.dg
end Stage

structure Cell (data : AugmentationData A R) (T : FlowTriple P) where
  B : Stage data T
  I : Finset B.idx
  J : Finset B.idx
  le : I ⊆ J

namespace Cell
variable (w : Cell data T)
abbrev cx := partialCx R w.B.atlas w.I w.J
abbrev base := baseOf w.B.atlas w.I w.J
abbrev pair := based w.B.lab w.base
abbrev wt : ℤ := w.B.dim + (rank w.B.lab:ℤ)
abbrev pc (m : ℤ) (p : ℕ) (hp : w.wt-p=m) (x : w.cx.X m) :=
  pcv R w.B.atlas w.I w.J m p hp x

theorem ext' {w' : Cell data T} (eb : w.B=w'.B) (ei : HEq w.I w'.I) (ej : HEq w.J w'.J) :
    w=w' := by
  cases w; cases w'; cases eb; cases ei; cases ej; rfl

theorem liftEq {m : ℤ} {p : ℕ} (hp : w.wt-p=m) {x y : w.cx.X m}
    (e : w.pc m p hp x = w.pc m p hp y) : x=y :=
  eq_of_heq (heq_of_pcv R w.B.atlas w.I w.J rfl rfl m p hp x y (heq_of_eq e))
end Cell

def Stage.f (e : FaceDatum T X) (B : Stage data X) : Stage data T :=
  ⟨_,_,faceStratum_mono D.X e B.h⟩
def Stage.p (d : ProdDatum T X Y) (B : Stage data X) (C : Stage data Y) : Stage data T :=
  ⟨_,_,prodStratum_mono D.X d B.h C.h⟩

def Stage.fi (e : FaceDatum T X) (B : Stage data X) : Finset B.idx → Finset (B.f e).idx :=
  enlI (faceRestrMap data e B.h)

theorem Stage.fi_strict (e : FaceDatum T X) (B : Stage data X) : StrictMono (B.fi e) :=
  enlStrict (faceRestrMap data e B.h)

theorem Stage.fi_image (e : FaceDatum T X) (B : Stage data X) (I : Finset B.idx) :
    B.fi e I = I.image (faceIdx A.index e B.t) :=
  FaceExtendGeom.upSet_eq_image (faceRestrMap data e B.h) (faceIdx A.index e B.t)
    (fun _ => rfl) I _ ((faceRestrMap data e B.h).mem_intervalEmb I)

def Stage.fm (e : FaceDatum T X) (B : Stage data X) :
    HA.DiagramHom B.dg (comapDiagram (B.fi e) (B.fi_strict e) (B.f e).dg) :=
  growD (faceRestrMap data e B.h) (data.units X B.t) (data.units T _)
    (data.faceCycle e B.t).val (data.faceCycle e B.t).closed

theorem Stage.fm_eq (e : FaceDatum T X) (B : Stage data X) :
    faceVirtual data e B.h = HA.totalMap (B.fm e) ≫ reindexTotal (B.fi e) (B.fi_strict e) (B.f e).dg := by
  unfold faceVirtual
  rw [show (data.faceSign e B.s B.t : ℤ) = 1 from rfl,one_smul]
  exact growD_eq (faceRestrMap data e B.h) (data.units X B.t) (data.units T _)
    (data.faceCycle e B.t).val (data.faceCycle e B.t).closed

def Cell.f (e : FaceDatum T X) (w : Cell data X) : Cell data T :=
  ⟨w.B.f e, w.B.fi e w.I,w.B.fi e w.J, (w.B.fi_strict e).monotone w.le⟩

def Cell.fm (e : FaceDatum T X) (w : Cell data X) : w.cx ⟶ (w.f e).cx :=
  (w.B.fm e).app w.I w.J w.le
section
variable (d : ProdDatum T X Y) (pin : ProductInput data d) (B : Stage data X) (C : Stage data Y)

def Stage.pi (z : Finset B.idx × Finset C.idx) : Finset (B.p d C).idx :=
  joint data d pin B.h C.h z.1 z.2
theorem Stage.pi_strict : StrictMono (Stage.pi d pin B C) :=
  (enlStrict (pin.ident B.h C.h)).comp productIndex_strictMono

def Stage.pm : HA.DiagramHom (B.dg.tensor C.dg)
    (comapDiagram (Stage.pi d pin B C) (Stage.pi_strict d pin B C) (B.p d C).dg) :=
  (raw_induced (pin.exterior B.h C.h)).choose_spec.choose.comp
    (comapHom (fun z : Finset B.idx × Finset C.idx => productIndex z.1 z.2)
      productIndex_strictMono (growD (pin.ident B.h C.h) (pin.units B.h C.h)
        (data.units T _) (pin.cycle B.t C.t).val (pin.cycle B.t C.t).closed))

theorem Stage.z : HA.EZCommutes B.dg C.dg := XP.diagram_ez_commutes_proved R _ _ _ _

def Cell.p (w : Cell data X) (v : Cell data Y) : Cell data T :=
  ⟨w.B.p d v.B, Stage.pi d pin w.B v.B (w.I,v.I),Stage.pi d pin w.B v.B (w.J,v.J),
    (Stage.pi_strict d pin w.B v.B).monotone ⟨w.le,v.le⟩⟩

def Cell.pm (w : Cell data X) (v : Cell data Y) : HA.tensorCx w.cx v.cx ⟶ (Cell.p d pin w v).cx :=
  (Stage.pm d pin w.B v.B).app (w.I,v.I) (w.J,v.J) ⟨w.le,v.le⟩

theorem Cell.pm_apply (w : Cell data X) (v : Cell data Y) (i j n : ℤ) (h : i+j=n)
    (x : w.cx.X i) (y : v.cx.X j) :
    ((Cell.pm d pin w v).f n).hom (HA.tensorIn w.cx v.cx n i j h (x ⊗ₜ[R] y)) =
      vertex data d pin w.B.h v.B.h w.le v.le i j n h x y := by
  dsimp only [Cell.pm,Stage.pm,HA.DiagramHom.comp]
  rw [(raw_induced (pin.exterior w.B.h v.B.h)).choose_spec.choose_spec.1]
  rfl
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
