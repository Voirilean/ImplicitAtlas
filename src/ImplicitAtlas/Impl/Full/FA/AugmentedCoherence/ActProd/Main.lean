import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Rel
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActRel.Transport
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant

/-!
XT3_FLOER_AUG_ACT_PROD: the action of `H` on the augmented complexes commutes with the product
maps (7.3.6).

Pardon, arXiv:1309.2370v6, Definition 7.2.4, Definition 7.3.2 and Remark 7.5.4.

The product inputs at `d` and at `g · d` are chosen independently.  The exterior product of the
factors is nevertheless canonical (`ActProd.Rel`), so the two products differ only by the two
identifications with the atlas of the product stratum, and these agree on charts by the
equivariance `chartAct_prod` of the identifications (iii).
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas (translate_prodStratum)
open ImplicitAtlas.Full.VA.StratumTotal (flagShift flagShift_in flagSum_linearMap_ext)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Naturality of the shifts -/

section Shift

variable {R : Type} [CommRing R]

theorem shiftTensor_natural {C D C' D' : HA.ComplexOf R} (f : C ⟶ C') (g : D ⟶ D') (a b : ℤ) :
    HA.tensorMap (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b) ≫ shiftTensor a b C' D' =
      shiftTensor a b C D ≫ AugmentedFlow.shiftMap (HA.tensorMap f g) (a + b) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨⟨i, j⟩, h⟩ := ij
  change shiftTensorAux a b C' D' n
      (HA.tensorMapAux (AugmentedFlow.shiftMap f a) (AugmentedFlow.shiftMap g b) n
        (HA.tensorIn (AugmentedFlow.shiftCx a C) (AugmentedFlow.shiftCx b D) n i j h (x ⊗ₜ[R] y))) =
    HA.tensorMapAux f g (n - (a + b))
      (shiftTensorAux a b C D n (HA.tensorIn (AugmentedFlow.shiftCx a C) (AugmentedFlow.shiftCx b D) n i j h (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in, shiftTensorAux_in]
  erw [shiftTensorAux_in, map_smul, HA.tensorMapAux_in]
  rfl

theorem shiftCast_natural {C C' : HA.ComplexOf R} (f : C ⟶ C') (a b c : ℤ) (h : c = a + b) :
    AugmentedFlow.shiftMap f c ≫ shiftCast a b c h C' = shiftCast a b c h C ≫ AugmentedFlow.shiftMap (AugmentedFlow.shiftMap f b) a := by
  have key : ∀ (x y : ℤ) (e : x = y),
      f.f x ≫ (C'.XIsoOfEq e).hom = (C.XIsoOfEq e).hom ≫ f.f y := by
    intro x y e
    subst e
    simp [HomologicalComplex.XIsoOfEq]
  apply HomologicalComplex.Hom.ext
  funext q
  exact key _ _ (by omega)

/-- Naturality of a product map on terms: the Koszul sign and the shifts do not see the maps. -/
theorem prod_term_square {CA CB CT CA' CB' CT' : HA.ComplexOf R}
    (k l m k' l' m' : ℕ) (hk : k' = k) (hl : l' = l) (hm : m' = m)
    (fA : CA ⟶ CA') (fB : CB ⟶ CB') (fT : CT ⟶ CT')
    (q : HA.tensorCx CA CB ⟶ CT) (q' : HA.tensorCx CA' CB' ⟶ CT')
    (hq : HA.tensorMap fA fB ≫ q' = q ≫ fT)
    (e₁ : ((k : ℤ) + l) = -1 + (m : ℤ)) (e₂ : ((k' : ℤ) + l') = -1 + (m' : ℤ))
    (hA : AugmentedFlow.shiftCx (k : ℤ) CA' = AugmentedFlow.shiftCx (k' : ℤ) CA')
    (hB : AugmentedFlow.shiftCx (l : ℤ) CB' = AugmentedFlow.shiftCx (l' : ℤ) CB')
    (hT : AugmentedFlow.shiftCx (m : ℤ) CT' = AugmentedFlow.shiftCx (m' : ℤ) CT') :
    HEq ((shiftTensor (k : ℤ) (l : ℤ) CA CB ≫ AugmentedFlow.shiftMap q ((k : ℤ) + l) ≫
          shiftCast (-1) (m : ℤ) ((k : ℤ) + l) e₁ CT) ≫
        AugmentedFlow.shiftMap (AugmentedFlow.shiftMap fT (m : ℤ) ≫ eqToHom hT) (-1))
      (HA.tensorMap (AugmentedFlow.shiftMap fA (k : ℤ) ≫ eqToHom hA) (AugmentedFlow.shiftMap fB (l : ℤ) ≫ eqToHom hB) ≫
        shiftTensor (k' : ℤ) (l' : ℤ) CA' CB' ≫ AugmentedFlow.shiftMap q' ((k' : ℤ) + l') ≫
          shiftCast (-1) (m' : ℤ) ((k' : ℤ) + l') e₂ CT') := by
  subst hk hl hm
  simp only [eqToHom_refl, Category.comp_id]
  refine heq_of_eq ?_
  rw [← Category.assoc (HA.tensorMap _ _), shiftTensor_natural]
  simp only [Category.assoc]
  rw [← Category.assoc (AugmentedFlow.shiftMap (HA.tensorMap fA fB) _), ← AugmentedFlow.shiftMap_comp, hq, AugmentedFlow.shiftMap_comp,
    Category.assoc, shiftCast_natural]

/-! #### Shifted diagrams and total complexes -/

/-- A map of diagrams, shifted. -/
def shiftDiagramHom {S : Type} [PartialOrder S] [Fintype S] {G G' : HA.Diagram R S} (k : ℤ)
    (u : HA.DiagramHom G G') : HA.DiagramHom (shiftDiagram k G) (shiftDiagram k G') where
  app a b h := AugmentedFlow.shiftMap (u.app a b h) k
  naturality h i l r := by
    change AugmentedFlow.shiftMap (G.map h i l r ≫ u.app _ _ i) k = AugmentedFlow.shiftMap (u.app _ _ h ≫ G'.map h i l r) k
    rw [u.naturality]

private theorem shiftMap_f_hom_apply {A B : HA.ComplexOf R} (u : A ⟶ B) (k q : ℤ)
    (x : (AugmentedFlow.shiftCx k A).X q) : ((AugmentedFlow.shiftMap u k).f q).hom x = (u.f (q - k)).hom x := rfl

private theorem totalMap_f_hom_apply {S : Type} [PartialOrder S] [Fintype S]
    {F G : HA.Diagram R S} (u : HA.DiagramHom F G) (q : ℤ) (x : HA.flagSum F q) :
    ((HA.totalMap u).f q).hom x = HA.flagSumMap u q x := rfl

private theorem reindexTotal_f_hom_apply {S T : Type} [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T] (f : S → T) (hf : StrictMono f) (G : HA.Diagram R T) (q : ℤ)
    (x : HA.flagSum (comapDiagram f hf G) q) :
    ((reindexTotal f hf G).f q).hom x = reindexSum f hf G q x := rfl

private theorem totalShift_f_hom_apply {S : Type} [PartialOrder S] [Fintype S]
    (k : ℤ) (G : HA.Diagram R S) (q : ℤ) (x : HA.flagSum (shiftDiagram k G) q) :
    ((totalShift k G).f q).hom x =
      flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' _ => HA.castX (G.obj a b h) (show m - k = m' by omega))
        q (q - k) (by omega) x := rfl

theorem totalShift_totalMap {S : Type} [PartialOrder S] [Fintype S] {G G' : HA.Diagram R S}
    (k : ℤ) (u : HA.DiagramHom G G') :
    totalShift k G ≫ AugmentedFlow.shiftMap (HA.totalMap u) k =
      HA.totalMap (shiftDiagramHom k u) ≫ totalShift k G' := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply flagSum_linearMap_ext
  intro p σ x
  change HA.flagSumMap u (q - k)
      (flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' _ => HA.castX (G.obj a b h) (show m - k = m' by omega))
        q (q - k) (by omega)
        (HA.flagSumIn (shiftDiagram k G) p q
          (HA.flagIn (shiftDiagram k G) p (q + (p : ℤ)) σ x))) =
    flagShift (shiftDiagram k G') G' (-k)
      (fun a b h m m' _ => HA.castX (G'.obj a b h) (show m - k = m' by omega))
      q (q - k) (by omega)
      (HA.flagSumMap (shiftDiagramHom k u) q
        (HA.flagSumIn (shiftDiagram k G) p q
          (HA.flagIn (shiftDiagram k G) p (q + (p : ℤ)) σ x)))
  rw [flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in, HA.flagSumMap_in,
    HA.flagColumnMap_in, flagShift_in]
  refine congrArg (fun z => HA.flagSumIn G' p (q - k) (HA.flagIn G' p _ σ z)) ?_
  have key : ∀ {C D : HA.ComplexOf R} (f : C ⟶ D) (m m' : ℤ) (e : m = m') (y : C.X m),
      (f.f m').hom (HA.castX C e y) = HA.castX D e ((f.f m).hom y) := by
    intro C D f m m' e y
    subst e
    rfl
  exact key _ _ _ _ _

theorem totalShift_reindex {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
    [Fintype T] (f : S → T) (hf : StrictMono f) (G : HA.Diagram R T) (k : ℤ) :
    totalShift k (comapDiagram f hf G) ≫ AugmentedFlow.shiftMap (reindexTotal f hf G) k =
      reindexTotal f hf (shiftDiagram k G) ≫ totalShift k G := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply flagSum_linearMap_ext
  intro p σ x
  change reindexSum f hf G (q - k)
      (flagShift (shiftDiagram k (comapDiagram f hf G)) (comapDiagram f hf G) (-k)
        (fun a b h m m' _ => HA.castX ((comapDiagram f hf G).obj a b h)
          (show m - k = m' by omega)) q (q - k) (by omega)
        (HA.flagSumIn (shiftDiagram k (comapDiagram f hf G)) p q
          (HA.flagIn (shiftDiagram k (comapDiagram f hf G)) p (q + (p : ℤ)) σ x))) =
    flagShift (shiftDiagram k G) G (-k)
      (fun a b h m m' _ => HA.castX (G.obj a b h) (show m - k = m' by omega)) q (q - k) (by omega)
      (reindexSum f hf (shiftDiagram k G) q
        (HA.flagSumIn (comapDiagram f hf (shiftDiagram k G)) p q
          (HA.flagIn (comapDiagram f hf (shiftDiagram k G)) p (q + (p : ℤ)) σ x)))
  rw [flagShift_in, reindexSum_in, reindexColumn_in, reindexSum_in, reindexColumn_in,
    flagShift_in]
  rfl

end Shift

/-! ### The action on the closed stratum atlases -/

section Action

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
  {B : ∀ t : FlowTriple P, Set (Atl.index t)}
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  {e : ∀ t, subB.index t ≃ ↥(B t)}
  {hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
    (subB.atlas t s).atlas.charts.space I ≃ₜ
      (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s))}
  {R : Type} [CommRing R] {data : AugmentationData subB R}

theorem inc_prodIdx {T U V : FlowTriple P} (d : ProdDatum T U V) (su : F.X.Strata U)
    (sv : F.X.Strata V)
    (c : cornerIndex F.toFlowCategoryDiagram subB.index U su ⊕
      cornerIndex F.toFlowCategoryDiagram subB.index V sv) :
    Resolution.incIdx e T (prodStratum F.X d su sv) (prodIdx subB.index d su sv c) =
      prodIdx Atl.index d su sv
        (Sum.map (Resolution.incIdx e U su) (Resolution.incIdx e V sv) c) := by
  have key : ∀ {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (x : subB.index T₂),
      (e T₁ (cast (congrArg subB.index hT.symm) x)).val =
        cast (congrArg Atl.index hT.symm) (e T₂ x).val := by
    intro T₁ T₂ hT x
    subst hT
    rfl
  cases c with
  | inl a => exact Sigma.ext rfl (heq_of_eq (key (a.1.1.triple_ofLeft d) a.2))
  | inr b => exact Sigma.ext rfl (heq_of_eq (key (b.1.1.triple_ofRight d) b.2))

/-- The index map of the action of `g` on one term. -/
theorem img_chartAct {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ) (s u : F.X.Strata t) (h : s ≤ u)
    (c : cornerIndex F.toFlowCategoryDiagram subB.index t u) :
    ActObs.Img Atl e g c ((φ s u h).idx c) := by
  have h1 := hφ.idx s u h c
  have h2 := Atl.lift_spec g t u (Resolution.incIdx e t u c)
  rw [← h1] at h2
  exact ⟨h2.1, ActChart.triple_translate g c.1.1 _ h2.1, h2.2⟩

/-- The action of `g` on the atlas of one term, at any presentation of the translated data. -/
theorem exists_actR {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ) (s u : F.X.Strata t) (h : s ≤ u)
    {t' : FlowTriple P} (ht : F.gen.triple g t = t') (s' u' : F.X.Strata t') (h' : s' ≤ u')
    (hs : HEq (F.strataAct g s) s') (hu : HEq (F.strataAct g u) u') :
    ∃ ψ : AtlasMap (closedA data t h) (closedA data t' h'),
      (∀ c, ActObs.Img Atl e g c (ψ.idx c)) ∧ (∀ a x, HEq (ψ.gam a x) x) ∧
      (∀ a v, HEq (ψ.obs a v) v) ∧
      (∀ I K hK y, HEq (hc t' u' K (ψ.chart I K hK y).val)
        (Atl.chartAct g t u (I.image (Resolution.incIdx e t u)) (hc t u I y.val))) ∧
      HEq (relActApp Atl data φ s u h)
        (AugmentedFlow.shiftMap (virtualTransport ψ R (data.units t u) (data.units t' u')) (s.codim : ℤ)) := by
  subst ht
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hu
  refine ⟨φ s u h, img_chartAct hφ s u h, hφ.gam s u h, hφ.obs s u h, hφ.chart s u h, ?_⟩
  unfold relActApp
  exact comp_eqToHom_heq _ _

theorem relTerm_congr (t : FlowTriple P) {s s' u u' : F.X.Strata t} (hs : s = s') (hu : u = u')
    (h : s ≤ u) (h' : s' ≤ u') : relTerm data t h = relTerm data t h' := by
  subst hs hu
  rfl

theorem shiftMap_heq {C D D' : HA.ComplexOf R} (f : C ⟶ D) (f' : C ⟶ D') (hD : D = D')
    (h : HEq f f') (k : ℤ) : HEq (AugmentedFlow.shiftMap f k) (AugmentedFlow.shiftMap f' k) := by
  subst hD
  cases eq_of_heq h
  rfl

end Action

/-! ### The two identifications -/

section Ident

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
  {B : ∀ t : FlowTriple P, Set (Atl.index t)}
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  {e : ∀ t, subB.index t ≃ ↥(B t)}
  {hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
    (subB.atlas t s).atlas.charts.space I ≃ₜ
      (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s))}
  {R : Type} [CommRing R] {data : AugmentationData subB R}

theorem ident_comm
    (hpc : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    {g : H} {T U V : FlowTriple P} {d : ProdDatum T U V}
    {d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)}
    (hk : d'.k.val = d.k.val) (hq : HEq d'.q (F.gen.act _ g d.q))
    (pin : ProductInput data d) (pin' : ProductInput data d')
    {su uu : F.X.Strata U} {sv uv : F.X.Strata V} (h : su ≤ uu) (h' : sv ≤ uv)
    (φU : AtlasMap (closedA data U h) (closedA data (F.gen.triple g U) (F.strataAct_mono g h)))
    (φV : AtlasMap (closedA data V h') (closedA data (F.gen.triple g V) (F.strataAct_mono g h')))
    (hUg : ∀ a x, HEq (φU.gam a x) x) (hVg : ∀ a x, HEq (φV.gam a x) x)
    (hUo : ∀ a v, HEq (φU.obs a v) v) (hVo : ∀ a v, HEq (φV.obs a v) v)
    (hUc : ∀ I K hK y, HEq (hc (F.gen.triple g U) (F.strataAct g uu) K (φU.chart I K hK y).val)
        (Atl.chartAct g U uu (I.image (Resolution.incIdx e U uu)) (hc U uu I y.val)))
    (hVc : ∀ I K hK y, HEq (hc (F.gen.triple g V) (F.strataAct g uv) K (φV.chart I K hK y).val)
        (Atl.chartAct g V uv (I.image (Resolution.incIdx e V uv)) (hc V uv I y.val)))
    (hUi : ∀ a, Resolution.incIdx e (F.gen.triple g U) (F.strataAct g uu) (φU.idx a) =
      Atl.lift g U uu (Resolution.incIdx e U uu a))
    (hVi : ∀ a, Resolution.incIdx e (F.gen.triple g V) (F.strataAct g uv) (φV.idx a) =
      Atl.lift g V uv (Resolution.incIdx e V uv a))
    (hUl : ∀ c, ActObs.Img Atl e g c (φU.idx c)) (hVl : ∀ c, ActObs.Img Atl e g c (φV.idx c))
    (ψT : AtlasMap (closedA data T (prodStratum_mono F.X d h h'))
      (closedA data (F.gen.triple g T)
        (prodStratum_mono F.X d' (F.strataAct_mono g h) (F.strataAct_mono g h'))))
    (hTi : ∀ c, ActObs.Img Atl e g c (ψT.idx c))
    (hTg : ∀ a x, HEq (ψT.gam a x) x) (hTo : ∀ a v, HEq (ψT.obs a v) v)
    (hTc : ∀ I K hK y, HEq (hc (F.gen.triple g T)
        (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv)) K (ψT.chart I K hK y).val)
      (Atl.chartAct g T (prodStratum F.X d uu uv)
        (I.image (Resolution.incIdx e T (prodStratum F.X d uu uv)))
        (hc T (prodStratum F.X d uu uv) I y.val)))
    (χ : AtlasMap (pin.atlas h h') (pin'.atlas (F.strataAct_mono g h) (F.strataAct_mono g h')))
    (hidx : ∀ c₀, χ.idx c₀ = Sum.map φU.idx φV.idx c₀)
    (hgl : ∀ a (x : (pin.atlas h h').lab.Γ (Sum.inl a)) (x' : (closedA data U h).lab.Γ a),
      HEq x x' → HEq (χ.gam (Sum.inl a) x) (φU.gam a x'))
    (hgr : ∀ b (x : (pin.atlas h h').lab.Γ (Sum.inr b)) (x' : (closedA data V h').lab.Γ b),
      HEq x x' → HEq (χ.gam (Sum.inr b) x) (φV.gam b x'))
    (hol : ∀ a (v : (pin.atlas h h').lab.E (Sum.inl a)) (v' : (closedA data U h).lab.E a),
      HEq v v' → HEq (χ.obs (Sum.inl a) v) (φU.obs a v'))
    (hor : ∀ b (v : (pin.atlas h h').lab.E (Sum.inr b)) (v' : (closedA data V h').lab.E b),
      HEq v v' → HEq (χ.obs (Sum.inr b) v) (φV.obs b v'))
    (hχc : ∀ I₁ I₂ K₁ K₂ (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ productIndex K₁ K₂)
        (h₁ : ∀ a, a ∈ I₁ ↔ φU.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ φV.idx b ∈ K₂)
        (z : (pin.atlas h h').charts.space (productIndex I₁ I₂)),
      (pin'.exterior (F.strataAct_mono g h) (F.strataAct_mono g h')).chart K₁ K₂
          (χ.chart (productIndex I₁ I₂) (productIndex K₁ K₂) hK z) =
        (φU.chart I₁ K₁ h₁ ((pin.exterior h h').chart I₁ I₂ z).1,
          φV.chart I₂ K₂ h₂ ((pin.exterior h h').chart I₁ I₂ z).2)) :
    ∃ hSS' : ∀ a, a ∈ Set.range (prodIdx subB.index d uu uv) ↔
        ψT.idx a ∈ Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv)),
      ActRel.atlasMapComp (pin.ident h h')
          (ActRel.atlasMapRestrict ψT (Set.range (prodIdx subB.index d uu uv))
            (Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv)))
            (pin.valid h h') (pin'.valid (F.strataAct_mono g h) (F.strataAct_mono g h')) hSS') =
        ActRel.atlasMapComp χ (pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')) := by
  have hidx' : ∀ c₀, ψT.idx (prodIdx subB.index d uu uv c₀) =
      prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv) (χ.idx c₀) := by
    intro c₀
    refine ActObs.Img.unique Atl e (hTi _) ?_
    rw [hidx]
    cases c₀ with
    | inl a => exact ActObs.Img.left Atl e d d' (hUl a)
    | inr b => exact ActObs.Img.right Atl e d d' hk (hVl b)
  have hSS' : ∀ a, a ∈ Set.range (prodIdx subB.index d uu uv) ↔
      ψT.idx a ∈ Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv)) := by
    intro a
    constructor
    · rintro ⟨c₀, rfl⟩
      exact ⟨χ.idx c₀, (hidx' c₀).symm⟩
    · rintro ⟨c₁, hc₁⟩
      obtain ⟨c₀, rfl⟩ := χ.idx.surjective c₁
      exact ⟨c₀, ψT.idx.injective ((hidx' c₀).trans hc₁)⟩
  refine ⟨hSS', ActRel.atlasMap_ext (fun c₀ => Subtype.ext ?_) (fun c₀ x => ?_)
    (fun c₀ v => ?_) (fun I K hK hK' y => Subtype.ext ?_)⟩
  · change ψT.idx ((pin.ident h h').idx c₀).val =
      ((pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')).idx (χ.idx c₀)).val
    rw [pin.ident_idx, pin'.ident_idx]
    exact hidx' c₀
  · change HEq (ψT.gam ((pin.ident h h').idx c₀).val ((pin.ident h h').gam c₀ x))
      ((pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')).gam (χ.idx c₀) (χ.gam c₀ x))
    refine (hTg _ _).trans ((pin.ident_gam h h' c₀ x).trans
      (HEq.trans ?_ (pin'.ident_gam _ _ _ _).symm))
    have key : ∀ {κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂] (L₁ : GA.Labels.{0, 0} κ₁)
        (L₂ : GA.Labels.{0, 0} κ₂) (L : GA.Labels.{0, 0} (κ₁ ⊕ κ₂))
        (_ : L = productLabels L₁ L₂),
        (∀ a (y : L.Γ (Sum.inl a)), ∃ y' : L₁.Γ a, HEq y y') ∧
          (∀ b (y : L.Γ (Sum.inr b)), ∃ y' : L₂.Γ b, HEq y y') := by
      intro κ₁ κ₂ _ _ L₁ L₂ L hL
      subst hL
      exact ⟨fun a y => ⟨y, HEq.rfl⟩, fun b y => ⟨y, HEq.rfl⟩⟩
    have K := key _ _ _ (pin.isProduct h h').1
    cases c₀ with
    | inl a =>
      obtain ⟨x', hx⟩ := K.1 a x
      exact hx.trans ((hUg a x').symm.trans (hgl a x x' hx).symm)
    | inr b =>
      obtain ⟨x', hx⟩ := K.2 b x
      exact hx.trans ((hVg b x').symm.trans (hgr b x x' hx).symm)
  · change HEq (ψT.obs ((pin.ident h h').idx c₀).val ((pin.ident h h').obs c₀ v))
      ((pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')).obs (χ.idx c₀) (χ.obs c₀ v))
    refine (hTo _ _).trans ((pin.ident_obs h h' c₀ v).trans
      (HEq.trans ?_ (pin'.ident_obs _ _ _ _).symm))
    have key : ∀ {κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂] (L₁ : GA.Labels.{0, 0} κ₁)
        (L₂ : GA.Labels.{0, 0} κ₂) (L : GA.Labels.{0, 0} (κ₁ ⊕ κ₂))
        (_ : L = productLabels L₁ L₂),
        (∀ a (y : L.E (Sum.inl a)), ∃ y' : L₁.E a, HEq y y') ∧
          (∀ b (y : L.E (Sum.inr b)), ∃ y' : L₂.E b, HEq y y') := by
      intro κ₁ κ₂ _ _ L₁ L₂ L hL
      subst hL
      exact ⟨fun a y => ⟨y, HEq.rfl⟩, fun b y => ⟨y, HEq.rfl⟩⟩
    have K := key _ _ _ (pin.isProduct h h').1
    cases c₀ with
    | inl a =>
      obtain ⟨v', hv⟩ := K.1 a v
      exact hv.trans ((hUo a v').symm.trans (hol a v v' hv).symm)
    | inr b =>
      obtain ⟨v', hv⟩ := K.2 b v
      exact hv.trans ((hVo b v').symm.trans (hor b v v' hv).symm)
  · obtain ⟨I₁, I₂, rfl⟩ : ∃ I₁ I₂, I = productIndex I₁ I₂ :=
      ⟨_, _, (ProdInput.productIndex_toLeft_toRight I).symm⟩
    apply (hc (F.gen.triple g T)
      (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv))
      (GA.upSet (Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv)))
        K)).injective
    apply eq_of_heq
    have hcT : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index T
          (prodStratum F.X d uu uv))} (_ : J₁ = J₂)
        (w₁ : (subB.atlas T (prodStratum F.X d uu uv)).atlas.charts.space J₁)
        (w₂ : (subB.atlas T (prodStratum F.X d uu uv)).atlas.charts.space J₂),
        HEq w₁ w₂ → HEq (hc _ _ J₁ w₁) (hc _ _ J₂ w₂) := by
      intro J₁ J₂ hJ w₁ w₂ hw
      subst hJ; cases eq_of_heq hw; rfl
    have hcG : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram subB.index
          (F.gen.triple g T) (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv)))}
        (_ : J₁ = J₂)
        (w₁ : (subB.atlas (F.gen.triple g T)
          (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv))).atlas.charts.space J₁)
        (w₂ : (subB.atlas (F.gen.triple g T)
          (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv))).atlas.charts.space J₂),
        HEq w₁ w₂ → HEq (hc _ _ J₁ w₁) (hc _ _ J₂ w₂) := by
      intro J₁ J₂ hJ w₁ w₂ hw
      subst hJ; cases eq_of_heq hw; rfl
    have hact : ∀ {J₁ J₂ : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index T
          (prodStratum F.X d uu uv))} (_ : J₁ = J₂)
        (w₁ : (Atl.atlas T (prodStratum F.X d uu uv)).atlas.charts.space J₁)
        (w₂ : (Atl.atlas T (prodStratum F.X d uu uv)).atlas.charts.space J₂),
        HEq w₁ w₂ → HEq (Atl.chartAct g T (prodStratum F.X d uu uv) J₁ w₁)
          (Atl.chartAct g T (prodStratum F.X d uu uv) J₂ w₂) := by
      intro J₁ J₂ hJ w₁ w₂ hw
      subst hJ; cases eq_of_heq hw; rfl
    have hid : ∀ {J₁ J₁' : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index
          (F.gen.triple g U) (F.strataAct g uu))}
        {J₂ J₂' : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index
          (F.gen.triple g V) (F.strataAct g uv))} (_ : J₁ = J₁') (_ : J₂ = J₂')
        (a : (Atl.atlas _ _).atlas.charts.space J₁) (a' : (Atl.atlas _ _).atlas.charts.space J₁')
        (b : (Atl.atlas _ _).atlas.charts.space J₂) (b' : (Atl.atlas _ _).atlas.charts.space J₂'),
        HEq a a' → HEq b b' →
          HEq (Atl.identification.prod d' (F.strataAct g uu) (F.strataAct g uv) J₁ J₂ (a, b))
            (Atl.identification.prod d' (F.strataAct g uu) (F.strataAct g uv) J₁' J₂'
              (a', b')) := by
      intro J₁ J₁' J₂ J₂' h₁ h₂ a a' b b' ha hb
      subst h₁ h₂; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    -- the left side: the identification at `d` followed by the action on the product stratum
    have hup : GA.upSet (Set.range (prodIdx subB.index d uu uv))
          ((productIndex I₁ I₂).map (pin.ident h h').idx.toEmbedding) =
        (I₁.disjSum I₂).image (prodIdx subB.index d uu uv) := by
      ext x
      rw [GA.mem_upSet, Finset.mem_image, ProdInput.disjSum_eq_productIndex]
      constructor
      · rintro ⟨hx, hm⟩
        obtain ⟨c, hc1, hc2⟩ := Finset.mem_map.1 hm
        refine ⟨c, hc1, ?_⟩
        rw [← pin.ident_idx h h' c]
        exact congrArg Subtype.val hc2
      · rintro ⟨c, hc1, rfl⟩
        exact ⟨⟨c, rfl⟩, Finset.mem_map.2 ⟨c, hc1, Subtype.ext (pin.ident_idx h h' c)⟩⟩
    have hJA : (GA.upSet (Set.range (prodIdx subB.index d uu uv))
          ((productIndex I₁ I₂).map (pin.ident h h').idx.toEmbedding)).image
          (Resolution.incIdx e T (prodStratum F.X d uu uv)) =
        ((I₁.image (Resolution.incIdx e U uu)).disjSum
          (I₂.image (Resolution.incIdx e V uv))).image (prodIdx Atl.index d uu uv) := by
      have hsum : (I₁.image (Resolution.incIdx e U uu)).disjSum
            (I₂.image (Resolution.incIdx e V uv)) =
          (I₁.disjSum I₂).image
            (Sum.map (Resolution.incIdx e U uu) (Resolution.incIdx e V uv)) := by
        ext c
        cases c <;> simp [Finset.mem_disjSum]
      rw [hup, hsum, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun c _ => inc_prodIdx d uu uv c
    have L1 := hTc (GA.upSet (Set.range (prodIdx subB.index d uu uv))
      ((productIndex I₁ I₂).map (pin.ident h h').idx.toEmbedding))
    have L2 := pin.ident_chart h h' I₁ I₂
      ((productIndex I₁ I₂).map (pin.ident h h').idx.toEmbedding)
      ((pin.ident h h').mem_image _) y
    have L3 := (hcT hup _ _ L2).trans (hpc d uu uv I₁ I₂
      ((((pin.exterior h h').chart I₁ I₂ y).1).val, (((pin.exterior h h').chart I₁ I₂ y).2).val))
    have L4 := Atl.chartAct_prod g T U V d d' hk hq uu uv
      (I₁.image (Resolution.incIdx e U uu)) (I₂.image (Resolution.incIdx e V uv))
      (hc U uu I₁ (((pin.exterior h h').chart I₁ I₂ y).1).val,
        hc V uv I₂ (((pin.exterior h h').chart I₁ I₂ y).2).val)
    -- the right side: the sum of the actions followed by the identification at `g · d`
    have hM : (productIndex I₁ I₂).map χ.idx.toEmbedding =
        productIndex (I₁.map φU.idx.toEmbedding) (I₂.map φV.idx.toEmbedding) := by
      rw [← ProdInput.disjSum_eq_productIndex, ← ProdInput.disjSum_eq_productIndex]
      ext c
      obtain ⟨c₀, rfl⟩ := χ.idx.surjective c
      rw [← χ.mem_image]
      rw [hidx]
      cases c₀ with
      | inl a => simp [Finset.mem_disjSum]
      | inr b => simp [Finset.mem_disjSum]
    have R0 : ∀ (M : Finset _)
        (_ : M = productIndex (I₁.map φU.idx.toEmbedding) (I₂.map φV.idx.toEmbedding))
        (m₁ : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ M)
        (m₂ : ∀ b, b ∈ M ↔
          (pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')).idx b ∈ K),
        HEq (hc (F.gen.triple g T)
            (prodStratum F.X d' (F.strataAct g uu) (F.strataAct g uv))
            (GA.upSet (Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv))) K)
            ((pin'.ident (F.strataAct_mono g h) (F.strataAct_mono g h')).chart M K m₂
              (χ.chart (productIndex I₁ I₂) M m₁ y)).val)
          (Atl.identification.prod d' (F.strataAct g uu) (F.strataAct g uv) _ _
            (Atl.chartAct g U uu (I₁.image (Resolution.incIdx e U uu))
                (hc U uu I₁ (((pin.exterior h h').chart I₁ I₂ y).1).val),
              Atl.chartAct g V uv (I₂.image (Resolution.incIdx e V uv))
                (hc V uv I₂ (((pin.exterior h h').chart I₁ I₂ y).2).val))) := by
      rintro M rfl m₁ m₂
      have R1 := pin'.ident_chart (F.strataAct_mono g h) (F.strataAct_mono g h')
        (I₁.map φU.idx.toEmbedding) (I₂.map φV.idx.toEmbedding) K m₂
        (χ.chart (productIndex I₁ I₂) _ m₁ y)
      rw [hχc I₁ I₂ _ _ m₁ (φU.mem_image I₁) (φV.mem_image I₂) y] at R1
      have hup' : GA.upSet
            (Set.range (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv))) K =
          ((I₁.map φU.idx.toEmbedding).disjSum (I₂.map φV.idx.toEmbedding)).image
            (prodIdx subB.index d' (F.strataAct g uu) (F.strataAct g uv)) := by
        ext x
        rw [GA.mem_upSet, Finset.mem_image, ProdInput.disjSum_eq_productIndex]
        constructor
        · rintro ⟨⟨c, rfl⟩, hm⟩
          refine ⟨c, (m₂ c).2 ?_, rfl⟩
          convert hm using 1
          exact Subtype.ext (pin'.ident_idx _ _ c)
        · rintro ⟨c, hc1, rfl⟩
          refine ⟨⟨c, rfl⟩, ?_⟩
          convert (m₂ c).1 hc1 using 1
          exact Subtype.ext (pin'.ident_idx _ _ c).symm
      have R2 := (hcG hup' _ _ R1).trans (hpc d' (F.strataAct g uu) (F.strataAct g uv)
        (I₁.map φU.idx.toEmbedding) (I₂.map φV.idx.toEmbedding)
        ((φU.chart I₁ _ (φU.mem_image I₁) ((pin.exterior h h').chart I₁ I₂ y).1).val,
          (φV.chart I₂ _ (φV.mem_image I₂) ((pin.exterior h h').chart I₁ I₂ y).2).val))
      refine R2.trans (hid ?_ ?_ _ _ _ _ (hUc _ _ (φU.mem_image I₁) _)
        (hVc _ _ (φV.mem_image I₂) _))
      · rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun a _ => hUi a
      · rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun a _ => hVi a
    refine (L1 _ _ _).trans ((hact hJA _ _ L3).trans (L4.trans ?_))
    exact (R0 _ hM ((χ.mem_image _)) _).symm

end Ident

/-! ### The product maps -/

section Product

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R} {T X Y : FlowTriple P} {d : ProdDatum T X Y}
  {pin : ProductInput data d} (hp : ProductCoherent pin) (cohX : Coherent data X)
  (cohY : Coherent data Y) (cohT : Coherent data T)

/-- The product map of diagrams, into the relative diagram of `T`. -/
def prodRelHom : HA.DiagramHom ((relDiag cohX).tensor (relDiag cohY))
    (comapDiagram (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
      (prodStratum_strictMono d) (shiftDiagram (-1) (relDiag cohT))) :=
  tensorDiagramHom _ _ _ (fun _ _ h => prodComp pin h.1 h.2)
    (fun _ _ _ _ h i l r => hp.natural h.1 i.1 l.1 r.1 h.2 i.2 l.2 r.2)

theorem prodPush_eq (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY)) :
    prodPush hp cohX cohY cohT hez =
      (HA.ezArrow hez ≫ HA.totalMap (prodRelHom hp cohX cohY cohT) ≫
        reindexTotal (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
          (prodStratum_strictMono d) (shiftDiagram (-1) (relDiag cohT))) ≫
        totalShift (-1) (relDiag cohT) := by
  have hm : (prodHom hp cohX cohY cohT).comp
      (comapHom (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
        (prodStratum_strictMono d) (shiftDiagramHom (-1) (bdArrow cohT))) =
      prodRelHom hp cohX cohY cohT := by
    refine HA.DiagramHom.ext _ _ fun a b h => ?_
    change prodApp pin h.1 h.2 ≫ AugmentedFlow.shiftMap (bdArrowApp data T
      (prodStratum_mono D.X d h.1 h.2)) (-1) = prodComp pin h.1 h.2
    unfold prodApp bdArrowApp
    rw [dif_neg (not_isTopPair_prod a.1 b.1 a.2 b.2), shiftMap_eqToHom]
    simp
  unfold prodPush prodMap augArrow
  simp only [Category.assoc]
  rw [totalShift_totalMap (-1) (bdArrow cohT), ← Category.assoc (reindexTotal _ _ _),
    ← reindexTotal_natural, Category.assoc, ← Category.assoc (HA.totalMap (prodHom _ _ _ _)),
    ← HA.totalMap_comp, hm]

end Product

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPinning

/-- XT3_FLOER_AUG_ACT_PROD: the maps of augmented complexes given by the action of `H` commute
with the product maps (7.3.6). -/
theorem actProd :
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
          (coh (F.gen.triple g T)) z' := by
  intro Z P H _ F Atl B _ subB _ e hc _ _ R _ data _ _ hpc hbase coh g T U V d d' hk hq pin pin'
    p p' z z' φT hφT φU hφU φV hφV nT nU nV
  have hσ : ∀ (a : F.X.Strata U) (b : F.X.Strata V),
      F.strataAct g (prodStratum F.X d a b) =
        prodStratum F.X d' (F.strataAct g a) (F.strataAct g b) := fun a b =>
    ResolutionPullback.Atlas.translate_prodStratum (W := F.X) (act := fun z p => F.gen.act z g p)
      d d' hk (fun s => F.strataAct g s) (fun s => F.strataAct g s) (fun s => F.strataAct g s)
      (fun s => Atl.strataAct_translate g _ s) (fun s => Atl.strataAct_translate g _ s)
      (fun s => Atl.strataAct_translate g _ s) a b
  -- the maps of diagrams given by the action
  let αT : HA.DiagramHom (AugmentedFlow.relDiag (coh T))
      (AugmentedFlow.comapDiagram (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g T)
        (AugmentedFlow.relDiag (coh (F.gen.triple g T)))) :=
    { app := fun a b h => ResolutionPinning.relActApp Atl data φT a b h
      naturality := fun h i l r => nT _ _ _ _ h i l r }
  let αU : HA.DiagramHom (AugmentedFlow.relDiag (coh U))
      (AugmentedFlow.comapDiagram (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g U)
        (AugmentedFlow.relDiag (coh (F.gen.triple g U)))) :=
    { app := fun a b h => ResolutionPinning.relActApp Atl data φU a b h
      naturality := fun h i l r => nU _ _ _ _ h i l r }
  let αV : HA.DiagramHom (AugmentedFlow.relDiag (coh V))
      (AugmentedFlow.comapDiagram (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g V)
        (AugmentedFlow.relDiag (coh (F.gen.triple g V)))) :=
    { app := fun a b h => ResolutionPinning.relActApp Atl data φV a b h
      naturality := fun h i l r => nV _ _ _ _ h i l r }
  have eT : ResolutionPinning.relActOf Atl data coh φT nT =
      HA.totalMap αT ≫ AugmentedFlow.reindexTotal (F.strataAct g)
        (ResolutionPinning.strataAct_strictMono Atl g T)
        (AugmentedFlow.relDiag (coh (F.gen.triple g T))) := rfl
  have eU : ResolutionPinning.relActOf Atl data coh φU nU =
      HA.totalMap αU ≫ AugmentedFlow.reindexTotal (F.strataAct g)
        (ResolutionPinning.strataAct_strictMono Atl g U)
        (AugmentedFlow.relDiag (coh (F.gen.triple g U))) := rfl
  have eV : ResolutionPinning.relActOf Atl data coh φV nV =
      HA.totalMap αV ≫ AugmentedFlow.reindexTotal (F.strataAct g)
        (ResolutionPinning.strataAct_strictMono Atl g V)
        (AugmentedFlow.relDiag (coh (F.gen.triple g V))) := rfl
  have key := ActObs.prod_square (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g U)
    (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g V)
    (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g T)
    (fun x => prodStratum F.X d x.1 x.2) (AugmentedFlow.prodStratum_strictMono d)
    (fun x => prodStratum F.X d' x.1 x.2) (AugmentedFlow.prodStratum_strictMono d')
    αU αV (ActProd.shiftDiagramHom (-1) αT)
    (ActProd.prodRelHom p (coh U) (coh V) (coh T))
    (ActProd.prodRelHom p' (coh (F.gen.triple g U)) (coh (F.gen.triple g V))
      (coh (F.gen.triple g T)))
    z z' (fun x => hσ x.1 x.2) (fun a b h => by
      change HEq (AugmentedFlow.prodComp pin h.1 h.2 ≫
          AugmentedFlow.shiftMap (ResolutionPinning.relActApp Atl data φT
            (prodStratum F.X d a.1 a.2) (prodStratum F.X d b.1 b.2)
            ((AugmentedFlow.prodStratum_strictMono d).monotone h)) (-1))
        (HA.tensorMap (ResolutionPinning.relActApp Atl data φU a.1 b.1 h.1)
            (ResolutionPinning.relActApp Atl data φV a.2 b.2 h.2) ≫
          AugmentedFlow.prodComp pin' (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
      obtain ⟨ψT, hTl, hTg, hTo, hTc, eT'⟩ := ActProd.exists_actR hφT
        (prodStratum F.X d a.1 a.2) (prodStratum F.X d b.1 b.2)
        ((AugmentedFlow.prodStratum_strictMono d).monotone h) rfl
        (prodStratum F.X d' (F.strataAct g a.1) (F.strataAct g a.2))
        (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2))
        (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
          (F.strataAct_mono g h.2))
        (heq_of_eq (hσ _ _)) (heq_of_eq (hσ _ _))
      obtain ⟨χ, hidx, hgl, hgr, hol, hor, hχc⟩ := ActProd.exists_sumMap
        (pin.exterior h.1 h.2).isProduct
        (pin'.exterior (F.strataAct_mono g h.1) (F.strataAct_mono g h.2)).isProduct
        (φU a.1 b.1 h.1) (φV a.2 b.2 h.2)
      obtain ⟨hSS', hcomm⟩ := ActProd.ident_comm hpc hk hq pin pin' h.1 h.2
        (φU a.1 b.1 h.1) (φV a.2 b.2 h.2) (hφU.gam _ _ _) (hφV.gam _ _ _) (hφU.obs _ _ _)
        (hφV.obs _ _ _) (hφU.chart _ _ _) (hφV.chart _ _ _) (hφU.idx _ _ _) (hφV.idx _ _ _)
        (ActProd.img_chartAct hφU _ _ _) (ActProd.img_chartAct hφV _ _ _)
        ψT hTl hTg hTo hTc χ hidx hgl hgr hol hor hχc
      have hcyc : ((vectorTransport (ActRel.atlasMapComplFinIso ψT
            (Set.range (prodIdx subB.index d b.1 b.2))
            (Set.range (prodIdx subB.index d' (F.strataAct g b.1) (F.strataAct g b.2)))
            hSS') R).f 0).hom (pin.cycle b.1 b.2).val =
          (pin'.cycle (F.strataAct g b.1) (F.strataAct g b.2)).val :=
        CycleProduct.cycleProd_vt R
          (subB.atlas T (prodStratum F.X d b.1 b.2)).atlas.lab
          (data.seedAt T (prodStratum F.X d b.1 b.2))
          (subB.atlas (F.gen.triple g T)
            (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2))).atlas.lab
          (data.seedAt (F.gen.triple g T)
            (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2)))
          (Finset.univ \ GA.upSet (Set.range (prodIdx subB.index d b.1 b.2)) Finset.univ)
          (Finset.univ \ GA.upSet
            (Set.range (prodIdx subB.index d' (F.strataAct g b.1) (F.strataAct g b.2)))
            Finset.univ)
          (ActRel.atlasMapComplFinIso ψT _ _ hSS')
          (fun x => (ActObs.img_label Atl e data hbase (hTl x.1)).1)
          (fun x v => hTo x.1 v)
          (fun x => (ActObs.img_label Atl e data hbase (hTl x.1)).2)
      have hsign : pin'.sign (F.strataAct_mono g h.1) (F.strataAct_mono g h.2) =
          pin.sign h.1 h.2 := by
        unfold AugmentedFlow.ProductInput.sign
        rw [ResolutionPinning.vdim_act, ResolutionPinning.codim_strataAct Atl]
      have hvirt : HA.tensorMap
            (AugmentedFlow.virtualTransport (φU a.1 b.1 h.1) R (data.units U b.1)
              (data.units (F.gen.triple g U) (F.strataAct g b.1)))
            (AugmentedFlow.virtualTransport (φV a.2 b.2 h.2) R (data.units V b.2)
              (data.units (F.gen.triple g V) (F.strataAct g b.2))) ≫
            AugmentedFlow.prodVirtual pin' (F.strataAct_mono g h.1) (F.strataAct_mono g h.2) =
          AugmentedFlow.prodVirtual pin h.1 h.2 ≫
            AugmentedFlow.virtualTransport ψT R (data.units T (prodStratum F.X d b.1 b.2))
              (data.units (F.gen.triple g T)
                (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2))) := by
        have hrel := ActProd.rel_nat R (pin.exterior h.1 h.2)
          (pin'.exterior (F.strataAct_mono g h.1) (F.strataAct_mono g h.2)) χ
          (φU a.1 b.1 h.1) (φV a.2 b.2 h.2) hidx hol hor hχc
        have hface := ActRel.virtualTransport_faceComponent (R := R)
          (P := pin.atlas h.1 h.2)
          (Q := AugmentedFlow.closedA data T (prodStratum_mono F.X d h.1 h.2))
          (P' := pin'.atlas (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
          (Q' := AugmentedFlow.closedA data (F.gen.triple g T)
            (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
              (F.strataAct_mono g h.2)))
          (pin.units h.1 h.2) (data.units T (prodStratum F.X d b.1 b.2))
          (pin'.units (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
          (data.units (F.gen.triple g T)
            (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2)))
          (Set.range (prodIdx subB.index d b.1 b.2))
          (Set.range (prodIdx subB.index d' (F.strataAct g b.1) (F.strataAct g b.2)))
          (pin.valid h.1 h.2)
          (pin'.valid (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
          (fun x => data.units T (prodStratum F.X d b.1 b.2) x.val)
          (fun x => data.units (F.gen.triple g T)
            (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2)) x.val)
          (pin.ident h.1 h.2) (pin'.ident (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
          χ ψT hSS' hcomm
          (pin.cycle b.1 b.2).val (pin.cycle b.1 b.2).closed
          (pin'.cycle (F.strataAct g b.1) (F.strataAct g b.2)).val
          (pin'.cycle (F.strataAct g b.1) (F.strataAct g b.2)).closed hcyc
        unfold AugmentedFlow.prodVirtual AugmentedFlow.prodComponent
        rw [hsign, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
        congr 1
        simp only [Category.assoc]
        rw [hface, reassoc_of% hrel]
      have hTeq : AugmentedFlow.shiftCx ((prodStratum F.X d a.1 a.2).codim : ℤ)
            (AugmentedFlow.relV data (F.gen.triple g T)
              (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
                (F.strataAct_mono g h.2))) =
          AugmentedFlow.shiftCx ((prodStratum F.X d' (F.strataAct g a.1) (F.strataAct g a.2)).codim : ℤ)
            (AugmentedFlow.relV data (F.gen.triple g T)
              (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
                (F.strataAct_mono g h.2))) := by
        have hcod : ((prodStratum F.X d a.1 a.2).codim : ℤ) =
            ((prodStratum F.X d' (F.strataAct g a.1) (F.strataAct g a.2)).codim : ℤ) := by
          rw [← hσ, ResolutionPinning.codim_strataAct Atl]
        exact congrArg (fun k => AugmentedFlow.shiftCx k
          (AugmentedFlow.relV data (F.gen.triple g T)
            (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
              (F.strataAct_mono g h.2)))) hcod
      have eT'' : HEq (ResolutionPinning.relActApp Atl data φT (prodStratum F.X d a.1 a.2)
            (prodStratum F.X d b.1 b.2) ((AugmentedFlow.prodStratum_strictMono d).monotone h))
          (AugmentedFlow.shiftMap (AugmentedFlow.virtualTransport ψT R
              (data.units T (prodStratum F.X d b.1 b.2))
              (data.units (F.gen.triple g T)
                (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2))))
              ((prodStratum F.X d a.1 a.2).codim : ℤ) ≫ eqToHom hTeq) :=
        eT'.trans (comp_eqToHom_heq _ _).symm
      have hD := (ActProd.relTerm_congr (data := data) (F.gen.triple g T) (hσ a.1 a.2)
        (hσ b.1 b.2)
        (F.strataAct_mono g ((AugmentedFlow.prodStratum_strictMono d).monotone h))
        (prodStratum_mono F.X d' (F.strataAct_mono g h.1)
          (F.strataAct_mono g h.2)))
      refine (ActProd.comp_heq_right _ _ _ (congrArg (AugmentedFlow.shiftCx (-1)) hD)
        (ActProd.shiftMap_heq _ _ hD eT'' (-1))).trans ?_
      unfold AugmentedFlow.prodComp ResolutionPinning.relActApp
      exact ActProd.prod_term_square a.1.codim a.2.codim (prodStratum F.X d a.1 a.2).codim
        (F.strataAct g a.1).codim (F.strataAct g a.2).codim
        (prodStratum F.X d' (F.strataAct g a.1) (F.strataAct g a.2)).codim
        (ResolutionPinning.codim_strataAct Atl g U a.1)
        (ResolutionPinning.codim_strataAct Atl g V a.2)
        (by rw [← hσ, ResolutionPinning.codim_strataAct Atl])
        _ _ _ (AugmentedFlow.prodVirtual pin h.1 h.2)
        (AugmentedFlow.prodVirtual pin' (F.strataAct_mono g h.1) (F.strataAct_mono g h.2))
        hvirt _ _ _ _ _)
  have hT : AugmentedFlow.totalShift (-1) (AugmentedFlow.relDiag (coh T)) ≫
        AugmentedFlow.shiftMap (ResolutionPinning.relActOf Atl data coh φT nT) (-1) =
      (HA.totalMap (ActProd.shiftDiagramHom (-1) αT) ≫
          AugmentedFlow.reindexTotal (F.strataAct g)
            (ResolutionPinning.strataAct_strictMono Atl g T)
            (AugmentedFlow.shiftDiagram (-1) (AugmentedFlow.relDiag (coh (F.gen.triple g T))))) ≫
        AugmentedFlow.totalShift (-1) (AugmentedFlow.relDiag (coh (F.gen.triple g T))) := by
    rw [eT, AugmentedFlow.shiftMap_comp, ← Category.assoc, ActProd.totalShift_totalMap,
      Category.assoc, ActProd.totalShift_reindex, ← Category.assoc]
  rw [ActProd.prodPush_eq, ActProd.prodPush_eq, eU, eV]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hT).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) key).trans ?_
  exact Category.assoc _ _ _

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
