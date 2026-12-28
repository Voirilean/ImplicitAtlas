import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_FLOER_AUG_ACT_PROD :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t)
    (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
    (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V))
    (_ : d'.k.val = d.k.val) (_ : HEq d'.q (F.gen.act _ g d.q))
    (pin : AugmentedFlow.ProductInput data d) (pin' : AugmentedFlow.ProductInput data d')
    (p : AugmentedFlow.ProductCoherent pin) (p' : AugmentedFlow.ProductCoherent pin')
    (z : HA.EZCommutes (AugmentedFlow.relDiag (coh U)) (AugmentedFlow.relDiag (coh V)))
    (z' : HA.EZCommutes (AugmentedFlow.relDiag (coh (F.gen.triple g U)))
      (AugmentedFlow.relDiag (coh (F.gen.triple g V))))
    (φT : ResolutionPinning.ChartActFamily data g T)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
    (φU : ResolutionPinning.ChartActFamily data g U)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
    (φV : ResolutionPinning.ChartActFamily data g V)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g V φV)
    (nT : ResolutionPinning.RelActNatural Atl data φT)
    (nU : ResolutionPinning.RelActNatural Atl data φU)
    (nV : ResolutionPinning.RelActNatural Atl data φV),
    AugmentedFlow.prodPush p (coh U) (coh V) (coh T) z ≫
        AugmentedFlow.shiftMap (ResolutionPinning.relActOf Atl data coh φT nT) (-1) =
      HA.tensorMap (ResolutionPinning.relActOf Atl data coh φU nU)
          (ResolutionPinning.relActOf Atl data coh φV nV) ≫
        AugmentedFlow.prodPush p' (coh (F.gen.triple g U)) (coh (F.gen.triple g V))
          (coh (F.gen.triple g T)) z' :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.actProd

end
