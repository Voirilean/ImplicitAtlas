import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FUND :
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
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
      ResolutionPinning.FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
      ResolutionPinning.ProdData data coh oc pc d)
    (obsF : FModule (SuperComplex R) P)
    (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
    (obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t))
    (r : FModule.CofibrantReplacement obsF)
    (act : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (F.gen.triple g t)),
    ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods →
    (∀ t, obsF.Supp t → F.X.Supp t) →
    (∀ t, Cofibrant R (obsF.obj t)) →
    (∀ g t, ∃ φ : ResolutionPinning.ChartActFamily data g t,
      ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ ∧
      ∃ nat : ResolutionPinning.ObsActNatural data φ,
        obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
          (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat) →
    (∀ t, HEq (act 1 t) (𝟙 (r.Q.obj t))) →
    (∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (F.gen.triple h t))) →
    (∀ g t, r.π.app t ≫ obsA g t = act g t ≫ r.π.app (F.gen.triple g t)) →
    (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      r.Q.toFModuleData.faceMap d ≫ act g T = act g U ≫ r.Q.toFModuleData.faceMap d') →
    (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      r.Q.toFModuleData.prodMap d ≫ act g T =
        (act g U ⊗ act g V) ≫ r.Q.toFModuleData.prodMap d') →
    ∃ (const : FModule (SuperComplex R) P) (constIso : ∀ t : FlowTriple P, R ≃ₗ[R] (const.obj t).X 0)
      (fc : ∀ t : FlowTriple P, (obsF.obj t).X 0) (fm : FModule.Hom r.Q const),
      (∀ (t : FlowTriple P) (i : ℤ), i ≠ 0 → Subsingleton ↥((const.obj t).X i)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (SemiBase.vertexAt _ t.σ k))
        (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
        (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
        ((const.prod t k q hl hr).f 0).hom
            (FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
              ((constIso (t.right k q hr)) b)) =
          (constIso t) (a * b)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
        ((const.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a) ∧
      (∀ t, ((obsF.obj t).d 0 1).hom (fc t) = 0) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
        ((obsIso t).hom.f 0).hom (fc t) =
          ((HA.vertexIncl (AugmentedFlow.obsDiag (oc t)) (FModule.Strata.top F.X t h)).f 0).hom
            (data.cycleOn t (FModule.Strata.top F.X t h) Finset.univ).val) ∧
      (∀ (t : FlowTriple P) (_ : F.X.Supp t) (w : ↥((r.Q.obj t).X 0)),
        ((r.Q.obj t).d 0 1).hom w = 0 → ((r.π.app t).f 0).hom w = fc t →
          ((fm.app t).f 0).hom w = (constIso t) 1) ∧
      (∀ (g : H) (t : FlowTriple P) (w : ↥((r.Q.obj t).X 0)),
        ((constIso (F.gen.triple g t)).symm)
            (((fm.app (F.gen.triple g t)).f 0).hom (((act g t).f 0).hom w)) =
          ((constIso t).symm) (((fm.app t).f 0).hom w)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.fundamental

end
