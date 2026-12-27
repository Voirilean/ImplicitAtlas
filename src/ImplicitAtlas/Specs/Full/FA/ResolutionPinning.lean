import ImplicitAtlas.Specs.Full.FA.AugmentedFlow
import ImplicitAtlas.Specs.Full.FA.FreeResolutionModule
import ImplicitAtlas.Specs.Full.FA.ResolutionAtlasData
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.3,
Definitions 7.3.2–7.3.3 and (7.3.6), (7.3.7), (7.3.10): the `F`-module structures of the augmented
complexes.  The resolution data of Definition 7.5.3 take their `F`-modules to be *these* ones:
`relFModule`, `bdFModule` and `obstruction` are identified with `augRel`, `augBd` and `augObs`, and
the predicates below require the product and face maps to be the ones of §7.3 in these
identifications.

The product and face maps of §7.3 have degree one on `augRel`; in the degrees of
`FreeResolution.cochainDegree t = -t.vdim` they are maps of degree zero (`shiftedProd`,
`shiftedFace`), with the Koszul sign of `AugmentedFlow.shiftTensor`.  The orientation signs
(`ProductInput.sign`, `ProductInput.obsSign`, `AugmentationData.faceSign`,
`AugmentationData.obsFaceSign`) are fixed values (`AugmentedFlow.Signs`), and the cycles of the
added obstruction spaces are the exterior products of the fixed cycles of the base indices
(`AugmentationData.cycleOn`); see `notes/FIX_FA_RESOLUTION_PINNING.tex`.

The action of `H` on the augmented complexes is pinned (`IsPinnedAct`, `IsChartAct`) to the one
induced by the action `EquivariantCornerAtlas.lift` / `chartAct` of `H` on the atlases.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPinning

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {R : Type} [CommRing R]

/-- A degree-one face map `φ`, in the shifted degrees. -/
def shiftedFace (a c : ℤ) (h : c = a + -1) {C E : HA.ComplexOf R}
    (φ : C ⟶ AugmentedFlow.shiftCx (-1) E) :
    AugmentedFlow.shiftCx a C ⟶ AugmentedFlow.shiftCx c E :=
  AugmentedFlow.shiftMap φ a ≫ AugmentedFlow.unshiftCast a (-1) c h E

/-- A degree-one product map `μ`, in the shifted degrees. -/
def shiftedProd (a b c : ℤ) (h : c = a + b + -1) {C D E : HA.ComplexOf R}
    (μ : HA.tensorCx C D ⟶ AugmentedFlow.shiftCx (-1) E) :
    HA.tensorCx (AugmentedFlow.shiftCx a C) (AugmentedFlow.shiftCx b D) ⟶
      AugmentedFlow.shiftCx c E :=
  AugmentedFlow.shiftTensor a b C D ≫ AugmentedFlow.shiftMap μ (a + b) ≫
    AugmentedFlow.unshiftCast (a + b) (-1) c h E

section Pinned

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} (W : FModule (SuperComplex R) Q)
  {K : FlowTriple Q → HA.ComplexOf R} (e : ∀ t, W.obj t ≅ K t)

/-- The face map of `W` for the face `d` is `f`, read through the identifications `e`. -/
def IsPinnedFace {T X : FlowTriple Q} (d : FaceDatum T X) (f : K X ⟶ K T) : Prop :=
  W.toFModuleData.faceMap d ≫ (e T).hom = (e X).hom ≫ f

/-- The product map of `W` for the decomposition `d` is `μ`, read through the identifications `e`;
tested on the generators `x ⊗ y`. -/
def IsPinnedProd {T A B : FlowTriple Q} (d : ProdDatum T A B)
    (μ : HA.tensorCx (K A) (K B) ⟶ K T) : Prop :=
  ∀ (i j n : ℤ) (h : i + j = n) (x : (W.obj A).X i) (y : (W.obj B).X j),
    ((e T).hom.f n).hom (((W.toFModuleData.prodMap d).f n).hom
        (FreeResolution.tensorElem _ _ i j n h x y)) =
      (μ.f n).hom (HA.tensorIn (K A) (K B) n i j h
        (((e A).hom.f i).hom x ⊗ₜ[R] ((e B).hom.f j).hom y))

end Pinned

section Data

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
  (data : AugmentedFlow.AugmentationData subB R)
  (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
  (pc : ∀ t, AugmentedFlow.PushCoherent data t)

/-- The coherence of the face maps of §7.3 for the face `X` of `T`, and the compatibility of
`s_*` with them. -/
structure FaceData {T X : FlowTriple Q} (d : FaceDatum T X) : Prop where
  face : AugmentedFlow.FaceCoherent data d
  obsFace : AugmentedFlow.ObsFaceCoherent data d
  sStar : AugmentedFlow.SStarFace obsFace (oc X) (oc T) (cohX := coh X) (cohT := coh T) face
    (pc X) (pc T)

/-- The product input of §7.3 for the decomposition `d` (product atlases, exterior products,
cycles and signs), its coherence, and the compatibility of `s_*` with the products. -/
structure ProdData {T A B : FlowTriple Q} (d : ProdDatum T A B) where
  input : AugmentedFlow.ProductInput data d
  prod : AugmentedFlow.ProductCoherent input
  obs : AugmentedFlow.ObsProdCoherent data input
  ez : HA.EZCommutes (AugmentedFlow.relDiag (coh A)) (AugmentedFlow.relDiag (coh B))
  ezObs : HA.EZCommutes (AugmentedFlow.obsDiag (oc A)) (AugmentedFlow.obsDiag (oc B))
  sStar : AugmentedFlow.SStarProd obs (oc A) (oc B) (oc T) (cohX := coh A) (cohY := coh B)
    (cohT := coh T) prod (pc A) (pc B) (pc T) ez ezObs

/-- The structure maps of `C_•vir(X rel ∂)⁺` and `C_•vir(∂X)⁺` are those of (7.3.6) and
(7.3.7): the boundary ones factor through `augArrow`. -/
structure VirtualPinned (relF : FModule (SuperComplex R) Q)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) Q)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (faces : ∀ {T X : FlowTriple Q} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T A B : FlowTriple Q} (d : ProdDatum T A B), ProdData data coh oc pc d) :
    Prop where
  rel_face : ∀ {T X : FlowTriple Q} (d : FaceDatum T X),
    IsPinnedFace relF relIso d
      (shiftedFace (-X.vdim) (-T.vdim) (by rw [AugmentedFlow.vdim_face d]; ring)
        (AugmentedFlow.facePush (faces d).face (coh X) (coh T)))
  rel_prod : ∀ {T A B : FlowTriple Q} (d : ProdDatum T A B),
    IsPinnedProd relF relIso d
      (shiftedProd (-A.vdim) (-B.vdim) (-T.vdim) (by rw [AugmentedFlow.vdim_prod d]; ring)
        (AugmentedFlow.prodPush (prods d).prod (coh A) (coh B) (coh T) (prods d).ez))
  bd_face : ∀ {T X : FlowTriple Q} (d : FaceDatum T X),
    IsPinnedFace bdF bdIso d
      (AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh X)) (-X.vdim) ≫
        shiftedFace (-X.vdim) (-T.vdim) (by rw [AugmentedFlow.vdim_face d]; ring)
          (AugmentedFlow.faceMap (faces d).face (coh X) (coh T)))
  bd_prod : ∀ {T A B : FlowTriple Q} (d : ProdDatum T A B),
    IsPinnedProd bdF bdIso d
      (HA.tensorMap (AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh A)) (-A.vdim))
          (AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh B)) (-B.vdim)) ≫
        shiftedProd (-A.vdim) (-B.vdim) (-T.vdim) (by rw [AugmentedFlow.vdim_prod d]; ring)
          (AugmentedFlow.prodMap (prods d).prod (coh A) (coh B) (coh T) (prods d).ez))

/-- The structure maps of `C_•(E)⁺` are those of Definition 7.3.3. -/
structure ObstructionPinned (obsF : FModule (SuperComplex R) Q)
    (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
    (faces : ∀ {T X : FlowTriple Q} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T A B : FlowTriple Q} (d : ProdDatum T A B), ProdData data coh oc pc d) :
    Prop where
  face : ∀ {T X : FlowTriple Q} (d : FaceDatum T X),
    IsPinnedFace obsF obsIso d (AugmentedFlow.obsFace (faces d).obsFace (oc X) (oc T))
  prod : ∀ {T A B : FlowTriple Q} (d : ProdDatum T A B),
    IsPinnedProd obsF obsIso d
      (AugmentedFlow.obsProd (prods d).obs (oc A) (oc B) (oc T) (prods d).ezObs)

end Data

/-! ### The identification of the homology of the cone with `R ⊗ 𝔬` -/

section Cone

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
  (data : AugmentationData subB R) {t : FlowTriple Q} (s : D.X.Strata t)
  {κ : Type} [DecidableEq κ] {d' : ℤ} (pA : GA.Atlas (CornerSpace D t s) κ d')
  (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
  (e : GA.OrientationIdentification pA ℤ O)
  (f : cornerIndex D subB.index t s → κ)
  (m : ∀ I : Finset (cornerIndex D subB.index t s),
    C((closedA data t (le_refl s)).charts.space I, pA.charts.space (I.image f)))
  (x : ↥(VA.closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩))
  (sx : R ⊗[ℤ] ↥(O.fiber x.val))

/-- The value of the functional `η(w)` of (4.3.1) at an interior regular point `y` of the top
closed stratum atlas, for a section with value `sx` at `x`: write `sx = r ⊗ g`, identify the
integral functional of `g` with that of the atlas `pA = f*A` along `m`, and change coefficients. -/
def IntValue (I : Finset (cornerIndex D subB.index t s))
    (y : (closedA data t (le_refl s)).Regular I)
    (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I)
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.interiorLine (closedA data t (le_refl s)) I y R) : Prop :=
  ∃ (g : O.fiber x.val) (r : R), sx = r ⊗ₜ[ℤ] g ∧
  ∃ (y' : pA.Regular (I.image f)) (_ : y'.val = m I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (hy' : y'.val ∉ pA.charts.bd (I.image f))
    (φ : C(GA.E (closedA data t (le_refl s)).lab I, GA.E pA.lab (I.image f)))
    (_ : ∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE (closedA data t (le_refl s)).lab I = GA.dimE pA.lab (I.image f))
    (χ : C((closedA data t (le_refl s)).Regular I, pA.Regular (I.image f)))
    (_ : ∀ z, (χ z).val = m I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim (closedA data t (le_refl s)) I = GA.regDim pA (I.image f))
    (wz : GA.ObsLine (closedA data t (le_refl s)).lab I ℤ)
    (cz : GA.chartLine (closedA data t (le_refl s)) I y ℤ)
    (cR : GA.interiorLine (closedA data t (le_refl s)) I y R),
    (interiorLineMap _ _ χ hχ hy hy' hn).hom cz =
        e (I.image f) x.val y' hf' g ((obsLineMap φ hφ hd).hom wz) ∧
      GA.IsCoeffClass R {0}ᶜ (GA.dimE (closedA data t (le_refl s)).lab I) wz w ∧
      GA.IsCoeffClass R {y}ᶜ (GA.regDim (closedA data t (le_refl s)) I)
        ((eqToHom (GA.chartLine_of_not_bd _ I y hy ℤ)).hom cz) cR ∧
      c = r • cR

/-- The boundary analogue of `IntValue`: the line of a boundary regular point is the local
homology of the boundary of the regular locus. -/
def BdValue (I : Finset (cornerIndex D subB.index t s))
    (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R) : Prop :=
  ∃ (g : O.fiber x.val) (r : R), sx = r ⊗ₜ[ℤ] g ∧
  ∃ (y' : pA.Regular (I.image f)) (_ : y'.val = m I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (hy' : y'.val ∈ pA.charts.bd (I.image f))
    (φ : C(GA.E (closedA data t (le_refl s)).lab I, GA.E pA.lab (I.image f)))
    (_ : ∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE (closedA data t (le_refl s)).lab I = GA.dimE pA.lab (I.image f))
    (χ : C(GA.BoundaryRegular (closedA data t (le_refl s)) I,
      GA.BoundaryRegular pA (I.image f)))
    (_ : ∀ z, (χ z).val.val = m I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y.val, y.property⟩ :
        GA.BoundaryRegular (closedA data t (le_refl s)) I)}ᶜ
      {(⟨y', hy'⟩ : GA.BoundaryRegular pA (I.image f))}ᶜ)
    (hn : GA.regDim (closedA data t (le_refl s)) I = GA.regDim pA (I.image f))
    (wz : GA.ObsLine (closedA data t (le_refl s)).lab I ℤ)
    (cz : GA.chartLine (closedA data t (le_refl s)) I y.val ℤ)
    (cR : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R),
    (boundaryLineMap _ _ χ y.property hy' hχ hn).hom cz =
        e (I.image f) x.val y' hf' g ((obsLineMap φ hφ hd).hom wz) ∧
      GA.IsCoeffClass R {0}ᶜ (GA.dimE (closedA data t (le_refl s)).lab I) wz w ∧
      GA.IsCoeffClass R {(⟨y.val, y.property⟩ :
          GA.BoundaryRegular (closedA data t (le_refl s)) I)}ᶜ
        (GA.regDim (closedA data t (le_refl s)) I - 1)
        ((eqToHom (GA.chartLine_of_bd _ I y.val y.property ℤ)).hom cz) cR ∧
      c = r • cR

/-- **Definition 7.5.3 (iv), the identification (4.3.1).**  `val` is the identification of the
homology of the cone of `a : C_•vir(∂X)⁺ → C_•vir(X rel ∂)⁺` with `R ⊗ 𝔬`, and `ebd`, `erel` are
the embeddings (7.3.5) of the virtual cochains of the top closed stratum atlas.  Every global
degree zero cycle `W` of the top cone maps to a cycle `z` of the cone of `a`, and the value of
`val [z]` at every point `x` satisfies the local description `IsConeValueAt`, at interior and at
boundary regular points. -/
def ConePinned {bdF relF : HA.ComplexOf R} (a : bdF ⟶ relF) (deg : ℤ)
    (ebd : ((VA.virtualBd (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X (0 + 1) →ₗ[R] bdF.X (deg + 1))
    (erel : ((VA.virtualRel (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X 0 →ₗ[R] relF.X deg)
    (val : (CochainComplex.mappingCone a).homology deg →ₗ[R]
      R ⊗[ℤ] ↥((HA.sheafifyOpen O.openModule).obj ⊤)) : Prop :=
  ∃ u : GA.NormalProductLaws (closedA data t (le_refl s)) R,
  ∀ (W : (HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
        (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0),
    ∃ z : (CochainComplex.mappingCone a).cycles deg,
    ((CochainComplex.mappingCone a).iCycles deg).hom z =
      ((CochainComplex.mappingCone.inl a).v (deg + 1) deg (by omega)).hom
          (ebd (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
            (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1) +
        ((CochainComplex.mappingCone.inr a).f deg).hom
          (erel (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
            (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2) ∧
    ∀ x : ↥(VA.closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩),
      VA.IsConeValueAt (closedA data t (le_refl s)) R (data.units t s) u W x
        (fun I y _ hy w c => IntValue data s pA O e f m x
          (GA.sectionValue O R x.val
            (val (((CochainComplex.mappingCone a).homologyπ deg).hom z))) I y hy w c)
        (fun I y _ w c => BdValue data s pA O e f m x
          (GA.sectionValue O R x.val
            (val (((CochainComplex.mappingCone a).homologyπ deg).hom z))) I y w c)

end Cone

/-! ### The embeddings (7.3.5) of the top stratum into the augmented complexes -/

section Embedding

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
  {data : AugmentationData subB R} {t : FlowTriple Q} (coh : Coherent data t)
  (s : D.X.Strata t) (hs : s.codim = 0)

/-- The boundary half of (7.3.5), followed by `bdIso`. -/
def augBdEmbed {bdF : HA.ComplexOf R} (bdI : bdF ≅ shiftCx (-t.vdim) (augBd coh)) (deg : ℤ)
    (hdeg : deg = -t.vdim) :
    ((VA.virtualBd (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X (0 + 1) →ₗ[R] bdF.X (deg + 1) :=
  (bdI.inv.f (deg + 1)).hom.comp
    ((((augBd coh).XIsoOfEq (show (1 : ℤ) = deg + 1 - -t.vdim by omega)).hom.hom).comp
      (((bdTop coh s hs).f 1).hom))

/-- The relative half of (7.3.5), followed by `relIso`. -/
def augRelEmbed {relF : HA.ComplexOf R} (relI : relF ≅ shiftCx (-t.vdim) (augRel coh))
    (deg : ℤ) (hdeg : deg = -t.vdim) :
    ((VA.virtualRel (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X 0 →ₗ[R] relF.X deg :=
  (relI.inv.f deg).hom.comp
    ((((augRel coh).XIsoOfEq (show (0 : ℤ) = deg - -t.vdim by omega)).hom.hom).comp
      (((relTop coh s hs).f 0).hom))

end Embedding

/-! ### The action of `H` (Definition 7.5.3 (iv), Remark 7.5.4) -/

section Action

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Y Q H}

/-- The action preserves the codimension of the strata. -/
theorem codim_strataAct (Atl : EquivariantCornerAtlas F) (g : H) (t : FlowTriple Q)
    (s : F.X.Strata t) : (F.strataAct g s).codim = s.codim := by
  obtain ⟨hm, hl, -⟩ := Atl.strataAct_translate g t s
  change (F.strataAct g s).1.codim = s.1.codim
  unfold FlowFactors.codim
  rw [hm, hl]
  rfl

theorem strataAct_strictMono (Atl : EquivariantCornerAtlas F) (g : H) (t : FlowTriple Q) :
    StrictMono (F.strataAct g : F.X.Strata t → F.X.Strata (F.gen.triple g t)) := by
  intro s s' h
  refine lt_of_le_of_ne (F.strataAct_mono g h.le) fun e => ?_
  have e' := congrArg (fun u : F.X.Strata (F.gen.triple g t) => u.codim) e
  simp only [codim_strataAct Atl] at e'
  have := FModule.Strata.codim_strictAnti h
  omega

/-- The action preserves the virtual dimension. -/
theorem vdim_act (g : H) (t : FlowTriple Q) : (F.gen.triple g t).vdim = t.vdim := by
  have h1 := F.gen.grade_act _ g t.p
  have h2 := F.gen.grade_act _ g t.q
  change Q.grade _ (F.gen.act _ g t.q) - Q.grade _ (F.gen.act _ g t.p) + (t.n : ℤ) - 1 =
    Q.grade _ t.q - Q.grade _ t.p + (t.n : ℤ) - 1
  rw [h1, h2]
  ring

variable (Atl : EquivariantCornerAtlas F)
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  (inc : ∀ (t : FlowTriple Q) (u : F.X.Strata t),
    cornerIndex F.toFlowCategoryDiagram subB.index t u →
      cornerIndex F.toFlowCategoryDiagram Atl.index t u)
  (hc : ∀ (t : FlowTriple Q) (u : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)),
    (subB.atlas t u).atlas.charts.space I ≃ₜ
      (Atl.atlas t u).atlas.charts.space (I.image (inc t u)))
  (data : AugmentationData subB R)

/-- Maps of the closed stratum atlases of the subatlas from `t` to `g t`, one for each term
`(s,u)`. -/
abbrev ChartActFamily (g : H) (t : FlowTriple Q) : Type :=
  ∀ (s u : F.X.Strata t) (h : s ≤ u),
    AtlasMap (closedA data t h) (closedA data (F.gen.triple g t) (F.strataAct_mono g h))

/-- `φ` is the action of `g`: it is `lift` on the index sets, the identity on the covering groups
and on the obstruction spaces, and `chartAct` on the charts. -/
structure IsChartAct (g : H) (t : FlowTriple Q) (φ : ChartActFamily data g t) : Prop where
  idx : ∀ (s u : F.X.Strata t) (h : s ≤ u)
      (a : cornerIndex F.toFlowCategoryDiagram subB.index t u),
    inc (F.gen.triple g t) (F.strataAct g u) ((φ s u h).idx a) = Atl.lift g t u (inc t u a)
  gam : ∀ (s u : F.X.Strata t) (h : s ≤ u) a (x : (closedA data t h).lab.Γ a),
    HEq ((φ s u h).gam a x) x
  obs : ∀ (s u : F.X.Strata t) (h : s ≤ u) a (v : (closedA data t h).lab.E a),
    HEq ((φ s u h).obs a v) v
  chart : ∀ (s u : F.X.Strata t) (h : s ≤ u)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
      (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
        (F.strataAct g u)))
      (hK : ∀ a, a ∈ I ↔ (φ s u h).idx a ∈ K) (y : (closedA data t h).charts.space I),
    HEq (hc (F.gen.triple g t) (F.strataAct g u) K ((φ s u h).chart I K hK y).val)
      (Atl.chartAct g t u (I.image (inc t u)) (hc t u I y.val))

variable {Atl inc hc data}

/-- The pinned conditions determine the maps of atlases. -/
theorem IsChartAct.unique (hinj : ∀ t u, Function.Injective (inc t u)) {g : H}
    {t : FlowTriple Q} {φ φ' : ChartActFamily data g t} (hφ : IsChartAct Atl inc hc data g t φ)
    (hφ' : IsChartAct Atl inc hc data g t φ') : φ = φ' := by
  funext s u h
  have h1 := hφ.idx s u h
  have h2 := hφ'.idx s u h
  have h3 := hφ.gam s u h
  have h4 := hφ'.gam s u h
  have h5 := hφ.obs s u h
  have h6 := hφ'.obs s u h
  have h7 := hφ.chart s u h
  have h8 := hφ'.chart s u h
  revert h1 h2 h3 h4 h5 h6 h7 h8
  generalize φ s u h = a
  generalize φ' s u h = b
  intro h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨⟨idx, gam, obs, oa⟩, de, chart, c1, c2, c3, c4⟩ := a
  obtain ⟨⟨idx', gam', obs', oa'⟩, de', chart', c1', c2', c3', c4'⟩ := b
  have ei : idx = idx' := Equiv.ext fun a => hinj _ _ ((h1 a).trans (h2 a).symm)
  subst ei
  have eg : gam = gam' := funext fun a => MulEquiv.ext fun x =>
    eq_of_heq ((h3 a x).trans (h4 a x).symm)
  subst eg
  have eo : obs = obs' := funext fun a => ContinuousLinearEquiv.ext <| funext fun v =>
    eq_of_heq ((h5 a v).trans (h6 a v).symm)
  subst eo
  have ec : chart = chart' := by
    funext I K hK
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    exact (hc _ _ K).injective (eq_of_heq ((h7 I K hK y).trans (h8 I K hK y).symm))
  subst ec
  rfl

variable (Atl data)

/-- The map induced on the term `(s,u)` of (7.3.3). -/
def relActApp {g : H} {t : FlowTriple Q} (φ : ChartActFamily data g t) (s u : F.X.Strata t)
    (h : s ≤ u) :
    relTerm data t h ⟶ relTerm data (F.gen.triple g t) (F.strataAct_mono g h) :=
  shiftMap (virtualTransport (φ s u h) R (data.units t u)
      (data.units (F.gen.triple g t) (F.strataAct g u))) (s.codim : ℤ) ≫
    eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
        (relV data (F.gen.triple g t) (F.strataAct_mono g h)))
      (codim_strataAct Atl g t s).symm)

/-- The maps on terms commute with the structure maps of (7.3.3). -/
def RelActNatural {g : H} {t : FlowTriple Q} (φ : ChartActFamily data g t) : Prop :=
  ∀ (a b c e : F.X.Strata t) (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
    relMap data t h i l r ≫ relActApp Atl data φ c e i =
      relActApp Atl data φ a b h ≫ relMap data (F.gen.triple g t) (F.strataAct_mono g h)
        (F.strataAct_mono g i) (F.strataAct_mono g l) (F.strataAct_mono g r)

/-- The map `augRel t → augRel (g t)` induced by `φ`. -/
def relActOf (coh : ∀ t, Coherent data t) {g : H} {t : FlowTriple Q}
    (φ : ChartActFamily data g t) (nat : RelActNatural Atl data φ) :
    augRel (coh t) ⟶ augRel (coh (F.gen.triple g t)) :=
  HA.totalMap (F := relDiag (coh t))
      (G := comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
        (relDiag (coh (F.gen.triple g t))))
      { app := fun a b h => relActApp Atl data φ a b h
        naturality := fun h i l r => nat _ _ _ _ h i l r } ≫
    reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
      (relDiag (coh (F.gen.triple g t)))

/-- The map induced on the term `u` of the obstruction diagrams of Definition 7.3.3. -/
def obsActApp {g : H} {t : FlowTriple Q} (φ : ChartActFamily data g t) (u : F.X.Strata t) :
    vectorMinus R (subB.atlas t u).atlas.lab Finset.univ ⟶
      vectorMinus R (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.lab Finset.univ :=
  vectorTransport ((φ u u le_rfl).toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R

/-- The maps on terms commute with the structure maps of the obstruction diagrams. -/
def ObsActNatural {g : H} {t : FlowTriple Q} (φ : ChartActFamily data g t) : Prop :=
  ∀ (u' u : F.X.Strata t) (h : u' ≤ u),
    obsMap data t h ≫ obsActApp data φ u' =
      obsActApp data φ u ≫ obsMap data (F.gen.triple g t) (F.strataAct_mono g h)

/-- The map `augObs t → augObs (g t)` induced by `φ`. -/
def obsActOf (oc : ∀ t, ObsCoherent data t) {g : H}
    {t : FlowTriple Q} (φ : ChartActFamily data g t) (nat : ObsActNatural data φ) :
    augObs (oc t) ⟶ augObs (oc (F.gen.triple g t)) :=
  HA.totalMap (F := obsDiag (oc t))
      (G := comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
        (obsDiag (oc (F.gen.triple g t))))
      { app := fun _ b _ => obsActApp data φ b
        naturality := fun _ _ _ r => nat _ _ r } ≫
    reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
      (obsDiag (oc (F.gen.triple g t)))

variable (inc hc)

/-- `f` is the action of `g` on `C_•vir(X rel ∂)⁺`, read through the identifications with the
augmented complexes of §7.3. -/
def IsPinnedAct (coh : ∀ t, Coherent data t) (g : H) (t : FlowTriple Q) {W W' : HA.ComplexOf R}
    (e : W ≅ shiftCx (-t.vdim) (augRel (coh t)))
    (e' : W' ≅ shiftCx (-(F.gen.triple g t).vdim) (augRel (coh (F.gen.triple g t))))
    (f : W ⟶ W') : Prop :=
  ∃ φ : ChartActFamily data g t, IsChartAct Atl inc hc data g t φ ∧
    ∃ nat : RelActNatural Atl data φ,
      f ≫ e'.hom = e.hom ≫ shiftMap (relActOf Atl data coh φ nat) (-t.vdim) ≫
        eqToHom (congrArg (fun k : ℤ => shiftCx (-k) (augRel (coh (F.gen.triple g t))))
          (vdim_act g t).symm)

variable {Atl inc hc data}

/-- The pinned action is unique. -/
theorem IsPinnedAct.unique (hinj : ∀ t u, Function.Injective (inc t u))
    {coh : ∀ t, Coherent data t} {g : H} {t : FlowTriple Q} {W W' : HA.ComplexOf R}
    {e : W ≅ shiftCx (-t.vdim) (augRel (coh t))}
    {e' : W' ≅ shiftCx (-(F.gen.triple g t).vdim) (augRel (coh (F.gen.triple g t)))}
    {f f' : W ⟶ W'} (hf : IsPinnedAct Atl inc hc data coh g t e e' f)
    (hf' : IsPinnedAct Atl inc hc data coh g t e e' f') : f = f' := by
  obtain ⟨φ, hφ, nat, h⟩ := hf
  obtain ⟨φ', hφ', nat', h'⟩ := hf'
  obtain rfl := hφ.unique hinj hφ'
  exact (cancel_mono e'.hom).1 (h.trans h'.symm)

end Action

end ImplicitAtlas.Full.FA.ResolutionPinning

end
