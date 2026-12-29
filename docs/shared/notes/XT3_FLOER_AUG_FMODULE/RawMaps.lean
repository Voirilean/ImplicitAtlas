import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.RawCast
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

theorem Stage.pm_eq (d : ProdDatum T X Y) (pin : ProductInput data d)
    (w : Stage data X) (v : Stage data Y) :
    Stage.vp d pin w v =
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
  dsimp only [Stage.vp,prodCore,prodComponent,Stage.cx,Stage.dg,Stage.atlas,Stage.p,relV,virtualRel]
  rewrite [retag_rfl,← Category.assoc]
  dsimp only [fullArrow, virtualRel] at k h
  have q := compEq k h
  have r := congrArg (HA.ezArrow (Stage.z w v) ≫ ·) A₀
  dsimp only [P₀, Stage.dg, Stage.atlas, Stage.p, Stage.idx, virtualRel, faceComponent] at q r ⊢
  exact q.trans ((Category.assoc _ _ _).trans r)

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
