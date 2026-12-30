import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-! Pardon, arXiv:1309.2370v6, (7.3.6)--(7.3.8), §8.7.4: the choices of an augmented resolution
cell, before the face/product structure of its F-modules.  The fields of `MFCellPreData` are those
of `MFAugmentedResolutionCell` from `Y` to `obsProdHom_pinned`, without `saturated` and
`saturatedCircle`. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Full.EQ
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
open scoped TensorProduct
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

section PreData
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
variable (E : FA.EquivariantFlowCategoryDiagram Z P H)
  (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
  (R : Type) [CommRing R]

/-- The data of an augmented resolution cell needed to build the F-modules `relative`,
`boundary`, `obstruction`: `MFAugmentedResolutionCell` without `saturated`,
`saturatedCircle` and without the fields after `obsProdHom_pinned`. -/
structure MFCellPreData (n : ℕ) extends FA.ResolutionAtlasData E A ω n where
  Y : MFFModule (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  Ycirc : CircleMFFModule (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  toOrd : FA.FModule.Hom Ycirc.toFModule Y.toFModule
  /-- over every `(σ,p,q)` the map `Y^{S¹} → Y` is a morphism of MF-sets (forgetting `S¹`) -/
  toOrdMem : ∀ t, ∃ ψ : (Ycirc.mf t).M.toFaceIndex.Hom (Y.mf t).toFaceIndex, ψ.Valid ∧
    ∀ j x, Y.point t (toOrd.app t ((Ycirc.point t).symm ⟨j, x⟩)) = ⟨ψ.toFun j, ψ.cellMap j x⟩
  support : ∀ t, Nonempty (Y.Idx t) ↔ (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  supportCircle : ∀ t, Nonempty (Ycirc.Idx t) ↔ (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  monoOrd : ∀ (t : FA.FlowTriple _) (h : Y.toFModule.Supp t)
    [Limits.HasColimit (Y.toFModule.boundaryDiagram t h)],
    Function.Injective ⇑(Y.toFModule.boundaryMap t h)
  monoCircle : ∀ (t : FA.FlowTriple _) (h : Ycirc.toFModule.Supp t) (hb : Ycirc.bundle.Supp t)
    [Limits.HasColimit (Ycirc.toFModule.boundaryDiagram t h)]
    [Limits.HasColimit (Ycirc.bundle.boundaryDiagram t hb)],
    principalMono ⇑(Ycirc.toFModule.boundaryMap t h) ⇑(Ycirc.bundle.boundaryMap t hb)
  subAtlas : FA.CornerAtlas (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  subIndex : ∀ t, subAtlas.index t ≃ ↥(B t)
  [subFinite : ∀ t, Finite (subAtlas.index t)]
  subChart : ∀ t s (J : Finset (FA.cornerIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t s)),
    (subAtlas.atlas t s).atlas.charts.space J ≃ₜ
      ((FA.ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.charts.space
        (J.image (fun a => ⟨a.1, (subIndex a.1.1.triple a.2).val⟩))
  subRestr : ∀ t s,
    FA.IsRestriction (subAtlas.atlas t s).atlas.toPre ((FA.ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.toPre
      (fun a => ⟨a.1, (subIndex a.1.1.triple a.2).val⟩)
      (fun x y => x = y) (subChart t s)
  -- (7.3.3)--(7.3.9): the fixed simplicial obstruction cycles are those of `geom`.
  -- Geometric corner identifications and fixed singular simplicial obstruction cycles.
  geom : FA.AugmentedFlow.AugmentationData subAtlas R
  localModel : ∀ (t : FA.FlowTriple _) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t) (h : s ≤ u),
    MFAtlasAssembly (FA.AugmentedFlow.closedA geom t h) (Y.mf t)
      (implicitAtlasIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t) R (geom.units t u)
  obsModel : ∀ (t : FA.FlowTriple _) (u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t),
    MFObstructionModel (Y.mf t)
      (implicitAtlasIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t) R
      (subAtlas.atlas t u).atlas.lab Finset.univ
  localPush : ∀ t s u (h : s ≤ u), MFLocalPush (localModel t s u h) (obsModel t u)
  /-- (7.3.3) The transition datum for `relDiag` (and for `bdDiag` away from the top pair):
  increasing the stratum is the pushforward along the deformation-space inclusion (6.2.5);
  enlarging the atlas is transport followed by `×[E_{A_{≥u'}\setminus A_{≥u}}]`
  ((4.2.14) and the per-index Eilenberg--Zilber product of §8.7.3); the shift is
  `codim s - codim s'`. -/
  relStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    MFAtlasStep (A := FA.AugmentedFlow.closedA geom t h)
      (A' := FA.AugmentedFlow.closedA geom t i)
      (units := geom.units t u) (units' := geom.units t u')
      (src := localModel t s u h) (tgt := localModel t s' u' i)
      (j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a)
      (hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r)
      ((s.codim : ℤ) - (s'.codim : ℤ))
      (step := fun U V hUV => CellSteps.transStep geom h i l r (Y.mf t) U V hUV _
        (restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) (Abar := subAtlas.index)
          (t := t) (s := u') (s' := u) r) (fun _ => rfl))
  /-- (7.3.9) The transition datum for `obsDiag`: the obstruction transition map is
  multiplication by the fixed cycle `×[E_{A(t')\setminus A(t)}]` on the new obstruction
  space; the term is not shifted. -/
  obsStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    FixedStepFormula (δ := 0)
      (L := (subAtlas.atlas t u).atlas.lab) (L' := (subAtlas.atlas t u').atlas.lab)
      (step := CellSteps.transObsStep geom h i l r (Y.mf t))
      (M := (obsModel t u).raw) (N := (obsModel t u').raw)
      (act := (obsModel t u).act) (act' := (obsModel t u').act)
      ((GA.dimE (subAtlas.atlas t u).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas t u').atlas.lab Finset.univ : ℤ))
  /-- (7.3.4) The transition datum into the top boundary term `(s',u')` with
  `codim s' = codim u' = 0`: the map from the relative terms is the pushforward into the
  boundary, with shift `codim s`. -/
  bdTopStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    ∀ (hnts : ¬ (s.codim = 0 ∧ u.codim = 0)) (hs' : s'.codim = 0), u'.codim = 0 →
    MFAtlasBdStep (A := FA.AugmentedFlow.closedA geom t h)
      (A' := FA.AugmentedFlow.closedA geom t i)
      (units := geom.units t u) (units' := geom.units t u')
      (src := localModel t s u h) (tgt := localModel t s' u' i)
      (j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a)
      (hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r)
      (s.codim : ℤ)
      (step := fun U V hUV => CellSteps.topStep geom h i (CellSteps.lt_of_top h l hnts hs') r
        (Y.mf t) U V hUV _
        (restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) (Abar := subAtlas.index)
          (t := t) (s := u') (s' := u) r) (fun _ => rfl))
  -- Second homotopy colimit over the actual stratum poset (7.3.3--5).
  relDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  bdDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  obsDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  relTermIso : ∀ t s u (h : s ≤ u), (relDiag t).obj s u h ≅
    FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel
  bdTermIso : ∀ t s u (h : s ≤ u), (bdDiag t).obj s u h ≅
    (if s.codim = 0 ∧ u.codim = 0 then (localModel t s u h).virtualBd
     else FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel)
  obsTermIso : ∀ t s u (h : s ≤ u), (obsDiag t).obj s u h ≅ (obsModel t u).cx
  pushNat : ∀ t, HA.DiagramHom (FA.AugmentedFlow.shiftDiagram (-t.vdim) (relDiag t)) (obsDiag t)
  pushNat_eq : ∀ t s u (h : s ≤ u), (pushNat t).app s u h =
    FA.AugmentedFlow.shiftMap (relTermIso t s u h).hom (-t.vdim) ≫
      FA.AugmentedFlow.translateShift (localModel t s u h).virtualRel t.vdim (s.codim : ℤ)
        ((subAtlas.atlas t u).baseStrata.dim ⟨s,h⟩)
          (by rw [subAtlas.baseStrata_eq]; exact (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.stratification_dim t s) ≫
      (localPush t s u h).push ≫ (obsTermIso t s u h).inv
  bdNatural : ∀ t, HA.DiagramHom (bdDiag t) (relDiag t)
  -- (7.3.3)--(7.3.9): pinning of the transition maps through `relTermIso`, `bdTermIso`,
  -- `obsTermIso` to the canonical term maps.
  /-- (7.3.3) The transition map of `relDiag` is the canonical step: stratum enlargement is
  the pushforward along the deformation-space inclusion (6.2.5), atlas enlargement is
  transport followed by `×[E_{A_{≥u'}\setminus A_{≥u}}]` ((4.2.14) and the per-index
  Eilenberg--Zilber product of §8.7.3), in the chain model (8.7.24); the term is shifted by
  `codim s`. -/
  relPinned : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    (relTermIso t s u h).inv ≫ (relDiag t).map h i l r ≫ (relTermIso t s' u' i).hom =
      totalAt (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := localModel t s u h) (tgt := localModel t s' u' i)
        (j := j) (hj := hj) (δ := (s.codim : ℤ) - (s'.codim : ℤ))
        (relStep h i l r) (s.codim : ℤ) (s'.codim : ℤ) (by ring)
  /-- (7.3.4) Away from the top pair, the `bdDiag` transition is the same canonical step as
  `relDiag`. -/
  bdPinned_nonTop : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (hnt : ¬ (s'.codim = 0 ∧ u'.codim = 0)),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    let hnts := not_topPair_of_not_topPair h i l r hnt
    let e_s : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnts))
    let e_t : (bdDiag t).obj s' u' i ≅
        FA.AugmentedFlow.shiftCx (s'.codim : ℤ) (localModel t s' u' i).virtualRel :=
      (bdTermIso t s' u' i).trans (eqToIso (if_neg hnt))
    e_s.inv ≫ (bdDiag t).map h i l r ≫ e_t.hom =
      totalAt (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := localModel t s u h) (tgt := localModel t s' u' i)
        (j := j) (hj := hj) (δ := (s.codim : ℤ) - (s'.codim : ℤ))
        (relStep h i l r) (s.codim : ℤ) (s'.codim : ℤ) (by ring)
  /-- (7.3.4) Entering the top boundary pair is the canonical pushforward into the boundary;
  the source pair is non-top and the shift is `codim s`. -/
  bdPinned_top : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (hnts : ¬ (s.codim = 0 ∧ u.codim = 0)) (htop : s'.codim = 0 ∧ u'.codim = 0),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    let e_s : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnts))
    let e_t : (bdDiag t).obj s' u' i ≅ (localModel t s' u' i).virtualBd :=
      (bdTermIso t s' u' i).trans (eqToIso (if_pos htop))
    e_s.inv ≫ (bdDiag t).map h i l r ≫ e_t.hom =
      MFAtlasBdStep.totalAt (A := FA.AugmentedFlow.closedA geom t h)
          (A' := FA.AugmentedFlow.closedA geom t i)
          (units := geom.units t u) (units' := geom.units t u')
          (src := localModel t s u h) (tgt := localModel t s' u' i)
          (j := j) (hj := hj) (δ := (s.codim : ℤ))
          (bdTopStep h i l r hnts htop.1 htop.2) (s.codim : ℤ) 0 (by ring) ≫
        (shiftCxZeroIso (localModel t s' u' i).virtualBd).hom
  /-- (7.3.9) The transition map of `obsDiag` is multiplication by the fixed cycle
  `×[E_{A(t')\setminus A(t)}]` on the new obstruction space. -/
  obsPinned : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    (obsTermIso t s u h).inv ≫ (obsDiag t).map h i l r ≫ (obsTermIso t s' u' i).hom =
      (obsStep h i l r).comp ≫ (shiftCxZeroIso (obsModel t u').cx).hom
  /-- (7.3.5) Away from the top pair, `bdNatural` is the identity between the common
  relative term. -/
  bdNatural_pinned_nonTop : ∀ {t : FA.FlowTriple _} {s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (hnt : ¬ (s.codim = 0 ∧ u.codim = 0)),
    let e_b : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnt))
    e_b.inv ≫ (bdNatural t).app s u h ≫ (relTermIso t s u h).hom = 𝟙 _
  /-- (7.3.5) On the top pair, `bdNatural` is the inclusion of the boundary complex. -/
  bdNatural_pinned_top : ∀ {t : FA.FlowTriple _} {s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (htop : s.codim = 0 ∧ u.codim = 0),
    let e_b : (bdDiag t).obj s u h ≅ (localModel t s u h).virtualBd :=
      (bdTermIso t s u h).trans (eqToIso (if_pos htop))
    let e_r : (relDiag t).obj s u h ≅ (localModel t s u h).virtualRel :=
      (relTermIso t s u h).trans
        (eqToIso (congrArg (fun k : ℤ => FA.AugmentedFlow.shiftCx k (localModel t s u h).virtualRel)
          (by omega : (s.codim : ℤ) = 0))) |>.trans (shiftCxZeroIso _)
    e_b.inv ≫ (bdNatural t).app s u h ≫ e_r.hom =
      HA.totalMap (localModel t s u h).bdArrow
  /-- The product atlas of Definition 6.3.2 for every product decomposition. -/
  productInput : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), FA.AugmentedFlow.ProductInput geom d
  /-- The Eilenberg--Zilber compatibility of the relative diagrams (Appendix A.7). -/
  relEZ : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), HA.EZCommutes (relDiag X) (relDiag Y)
  /-- The Eilenberg--Zilber compatibility of the obstruction diagrams. -/
  obsEZ : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), HA.EZCommutes (obsDiag X) (obsDiag Y)
  /-- (7.3.7), (8.7.14) The face map of the relative diagrams into the shifted boundary
  diagram, with component formula: atlas face transport, `×[E_{new indices}]`, and the
  MF-set face morphism; degree `+1` (term shift `-1`), sign `geom.faceSign d s u`. -/
  faceHom : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    HA.DiagramHom (relDiag X)
      (FA.AugmentedFlow.comapDiagram
        (FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (FA.AugmentedFlow.shiftDiagram (-1) (bdDiag T)))
  /-- (7.3.6), (8.7.15) The product map of the relative diagrams into the shifted boundary
  diagram, with component formula: exterior product on disjoint indices, product atlas
  (Def. 6.3.2), MF-set product morphism; degree `+1`, Koszul sign of `shiftedProd`,
  orientation sign from the product input. -/
  prodHom : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    HA.DiagramHom ((relDiag X).tensor (relDiag Y))
      (FA.AugmentedFlow.comapDiagram
        (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (FA.AugmentedFlow.shiftDiagram (-1) (bdDiag T)))
  /-- (7.3.7) The face map of the obstruction diagrams; sign `geom.obsFaceSign`. -/
  obsFaceHom : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    HA.DiagramHom (obsDiag X)
      (FA.AugmentedFlow.comapDiagram
        (FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsDiag T))
  /-- (7.3.8) The product map of the obstruction diagrams; sign `ProductInput.obsSign`. -/
  obsProdHom : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    HA.DiagramHom ((obsDiag X).tensor (obsDiag Y))
      (FA.AugmentedFlow.comapDiagram
        (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsDiag T))
  -- (7.3.6)--(7.3.8): the face and product maps are pinned to the canonical steps.
  /-- (8.7.14): one MF-set morphism for every face, shared by all the face data. -/
  faceMor : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n),
    (Y.mf (t.omit k h0 hn)).toFaceIndex.Hom (Y.mf t).toFaceIndex
  faceMor_spec : ∀ t k h0 hn, (faceMor t k h0 hn).Valid ∧ ∀ j x,
    Y.point t (Y.toFModuleData.face t k h0 hn ((Y.point (t.omit k h0 hn)).symm ⟨j, x⟩)) =
      ⟨(faceMor t k h0 hn).toFun j, (faceMor t k h0 hn).cellMap j x⟩
  /-- (8.7.15): one MF-set morphism for every product, shared by all the product data. -/
  prodMor : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (q : (FA.Generators.pullback toSemiMap.toHom P).gen (FA.SemiBase.vertexAt _ t.σ k))
    (hl : 0 < k.val ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ t.p <
      (FA.Generators.pullback toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ q <
      (FA.Generators.pullback toSemiMap.toHom P).action _ t.q),
    ((Y.mf (t.left k q hl)).toFaceIndex.prod (Y.mf (t.right k q hr)).toFaceIndex).Hom
      (Y.mf t).toFaceIndex
  prodMor_spec : ∀ t k q hl hr, (prodMor t k q hl hr).Valid ∧ ∀ i j x y,
    Y.point t (Y.toFModuleData.prod t k q hl hr ((ImplicitAtlas.Full.FA.TopCat.tensorHomeo
        (Y.toFModuleData.obj (t.left k q hl)) (Y.toFModuleData.obj (t.right k q hr))).symm
        ⟨(Y.point (t.left k q hl)).symm ⟨i, x⟩, (Y.point (t.right k q hr)).symm ⟨j, y⟩⟩)) =
      ⟨(prodMor t k q hl hr).toFun (i, j), (prodMor t k q hl hr).cellMap (i, j) (x, y)⟩
  /-- (7.3.7) The canonical relative face step: transport along the face of the atlas, `×[E_α]`
  for the new indices, and the MF-set face morphism; no shift of the term. -/
  relFaceStep : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    MFAtlasStep (A := FA.AugmentedFlow.closedA geom X h)
      (A' := FA.AugmentedFlow.closedA geom T (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
      (units := geom.units X u) (units' := geom.units T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u))
      (src := localModel X s u h)
      (tgt := localModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
        (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
      (j := FA.faceIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d u)
      (hj := faceIdx_injective geom d u) 0
      (step := fun U V hUV => CellSteps.faceStep geom d h (Y.mf X) (Y.mf T)
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).1
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).2
        U V hUV _ (faceIdx_injective geom d u) (fun _ => rfl))
  /-- (7.3.7) `faceHom` is the canonical face step into the boundary of `T`. -/
  faceHom_pinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    (faceHom d).app s u h =
      (relTermIso X s u h).hom ≫
        totalAt (A := FA.AugmentedFlow.closedA geom X h)
          (A' := FA.AugmentedFlow.closedA geom T (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
          (units := geom.units X u) (units' := geom.units T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u))
          (src := localModel X s u h)
          (tgt := localModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
            (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
          (j := FA.faceIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d u)
          (hj := faceIdx_injective geom d u) (δ := 0) (relFaceStep d s u h)
          (s.codim : ℤ) (s.codim : ℤ) (by ring) ≫
        FA.AugmentedFlow.shiftCast (-1) ((FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s).codim : ℤ) (s.codim : ℤ)
          (by rw [FA.AugmentedFlow.codim_faceStratum]; push_cast; ring) _ ≫
        FA.AugmentedFlow.shiftMap
          ((bdTermIso T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
              (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h)).trans
            (eqToIso (if_neg (not_topPair_faceStratum d s u)))).inv (-1)
  /-- (7.3.6) The canonical relative product step: exterior product, product atlas
  (Def. 6.3.2), `×[E_α]` for the new indices, and the MF-set product morphism. -/
  relProdStep : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (sX uX : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (hX : sX ≤ uX)
    (sY uY : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (hY : sY ≤ uY),
    MFAtlasProdStep (localModel X sX uX hX) (localModel X' sY uY hY)
      (localModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d sX sY) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)
        (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d hX hY))
      (FA.prodIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d uX uY)
      (CellSteps.prodIdx_injective (productInput d) hX hY)
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).1
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).2
      (step := fun U₁ V₁ h₁ U₂ V₂ h₂ => CellSteps.prodStep (productInput d) hX hY (Y.mf T)
        U₁ V₁ U₂ V₂ h₁ h₂ _ (CellSteps.prodIdx_injective (productInput d) hX hY) (fun _ => rfl))
      (fun q => ImplicitAtlas.Full.EQ.MFChainOps.Canonical.relProdSign R
        ((subAtlas.atlas X uX).baseStrata.dim ⟨sX, hX⟩)
        ((subAtlas.atlas X' uY).baseStrata.dim ⟨sY, hY⟩)
        (GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ)
        (GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ) q X.vdim (sY.codim : ℤ))
  /-- (7.3.6) `prodHom` is the canonical product step into the boundary of `T`, with the Koszul
  sign of the shifts. -/
  prodHom_pinned : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (a b : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (h : a ≤ b),
    (prodHom d).app a b h =
      HA.tensorMap (relTermIso X a.1 b.1 h.1).hom (relTermIso X' a.2 b.2 h.2).hom ≫
        FA.AugmentedFlow.shiftTensor (a.1.codim : ℤ) (a.2.codim : ℤ) _ _ ≫
        FA.AugmentedFlow.shiftMap (relProdStep d a.1 b.1 h.1 a.2 b.2 h.2).total
          ((a.1.codim : ℤ) + (a.2.codim : ℤ)) ≫
        FA.AugmentedFlow.shiftCast (-1) ((FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2).codim : ℤ)
          ((a.1.codim : ℤ) + (a.2.codim : ℤ))
          (by rw [FA.AugmentedFlow.codim_prodStratum]; push_cast; ring) _ ≫
        FA.AugmentedFlow.shiftMap
          ((bdTermIso T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d b.1 b.2)
              (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h.1 h.2)).trans
            (eqToIso (if_neg (not_topPair_prodStratum d a.1 b.1 a.2 b.2)))).inv (-1)
  /-- (7.3.7) The canonical obstruction face step. -/
  obsFaceStep : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X),
    FixedStepFormula (δ := 0)
      (L := (subAtlas.atlas X u).atlas.lab)
      (L' := (subAtlas.atlas T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).atlas.lab)
      (step := CellSteps.faceObsStep geom d u (Y.mf X) (Y.mf T)
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).1
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).2)
      (M := (obsModel X u).raw) (N := (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).raw)
      (act := (obsModel X u).act) (act' := (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).act)
      ((GA.dimE (subAtlas.atlas X u).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).atlas.lab Finset.univ : ℤ))
  obsFaceHom_pinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    (obsFaceHom d).app s u h =
      (obsTermIso X s u h).hom ≫ (obsFaceStep d u).comp ≫
        (shiftCxZeroIso (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).cx).hom ≫
        (obsTermIso T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
          (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h)).inv
  /-- (7.3.8) The canonical obstruction product step. -/
  obsProdStep : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (uX : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (uY : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X'),
    ProdStepFormula (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).1
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).2
      (subAtlas.atlas X uX).atlas.lab (subAtlas.atlas X' uY).atlas.lab
      (subAtlas.atlas T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).atlas.lab
      (CellSteps.prodObsStep (productInput d) uX uY (Y.mf T))
      (obsModel X uX).raw (obsModel X' uY).raw (obsModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).raw
      (obsModel X uX).act (obsModel X' uY).act (obsModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).act
      ((GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).atlas.lab Finset.univ : ℤ))
      (fun q => ImplicitAtlas.Full.EQ.MFChainOps.Canonical.obsProdSign R
        (GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ)
        (GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ) q)
  obsProdHom_pinned : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (a b : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (h : a ≤ b),
    (obsProdHom d).app a b h =
      HA.tensorMap (obsTermIso X a.1 b.1 h.1).hom (obsTermIso X' a.2 b.2 h.2).hom ≫
        (obsProdStep d b.1 b.2).comp ≫
        (obsTermIso T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d b.1 b.2)
          (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h.1 h.2)).inv

attribute [instance] MFCellPreData.subFinite

variable {E A ω R}

/-- Forget the saturation fields and the F-module data of a resolution cell. -/
def MFAugmentedResolutionCell.toPreData {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) :
    MFCellPreData E A ω R n :=
  { ρ with }

variable {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)

@[simp] theorem MFAugmentedResolutionCell.toPreData_toResolutionAtlasData :
    ρ.toPreData.toResolutionAtlasData = ρ.toResolutionAtlasData := rfl

@[simp] theorem MFAugmentedResolutionCell.toPreData_Y : ρ.toPreData.Y = ρ.Y := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_Ycirc : ρ.toPreData.Ycirc = ρ.Ycirc := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_toOrd : ρ.toPreData.toOrd = ρ.toOrd := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_subAtlas : ρ.toPreData.subAtlas = ρ.subAtlas := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_subIndex : ρ.toPreData.subIndex = ρ.subIndex := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_subChart : ρ.toPreData.subChart = ρ.subChart := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_geom : ρ.toPreData.geom = ρ.geom := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_localModel : ρ.toPreData.localModel = ρ.localModel := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_obsModel : ρ.toPreData.obsModel = ρ.obsModel := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_localPush : ρ.toPreData.localPush = ρ.localPush := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_relDiag : ρ.toPreData.relDiag = ρ.relDiag := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_bdDiag : ρ.toPreData.bdDiag = ρ.bdDiag := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_obsDiag : ρ.toPreData.obsDiag = ρ.obsDiag := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_relTermIso : ρ.toPreData.relTermIso = ρ.relTermIso := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_bdTermIso : ρ.toPreData.bdTermIso = ρ.bdTermIso := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_obsTermIso : ρ.toPreData.obsTermIso = ρ.obsTermIso := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_pushNat : ρ.toPreData.pushNat = ρ.pushNat := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_bdNatural : ρ.toPreData.bdNatural = ρ.bdNatural := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_faceMor : ρ.toPreData.faceMor = ρ.faceMor := rfl
@[simp] theorem MFAugmentedResolutionCell.toPreData_prodMor : ρ.toPreData.prodMor = ρ.prodMor := rfl

end PreData

/-! ### Small lemma: a morphism of MF-sets is determined by its maps of points -/

/-- Every stratum of a PL manifold with cells is attained: the closed face is a nonempty PL
manifold, and its manifold-interior points lie exactly in the stratum. -/
theorem PLCellsData.IsPLCells.strat_surjective {M : PLCellsData} (h : M.IsPLCells) :
    Function.Surjective M.strat := by
  intro s
  obtain ⟨-, -, -, -, hface⟩ := h
  obtain ⟨hconn, -, hman, hint⟩ := hface s
  obtain ⟨p, hp⟩ := hconn.nonempty
  obtain ⟨B, hBP, hB, hball⟩ := hman.2 p hp
  obtain ⟨-, ⟨E⟩⟩ := id hball
  obtain ⟨U, hU, hpU, hUB⟩ := mem_nhdsWithin.1 hB
  have hpB : p ∈ B := hUB ⟨hpU, hp⟩
  have hcont : Continuous (fun y : cube (M.dim s) => (E.toEquiv.symm y).1) :=
    MFChainOps.IsPLMap.continuous_induced E.pl_symm
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hU.preimage hcont)
  have hcube : cube (M.dim s) = Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) :=
    (Set.pi_univ_Icc (0 : Euc (M.dim s)) 1).symm
  have hcl : closure (Set.pi Set.univ (fun _ : Fin (M.dim s) => Set.Ioo (0:ℝ) 1)) =
      cube (M.dim s) := by
    rw [hcube, closure_pi_set]
    exact congrArg _ (funext fun _ => closure_Ioo zero_ne_one)
  have hEO : (E.toEquiv ⟨p, hpB⟩).1 ∈ O := by
    have h : E.toEquiv ⟨p, hpB⟩ ∈ Subtype.val ⁻¹' O := by
      rw [hOeq, Set.mem_preimage, E.toEquiv.symm_apply_apply]
      exact hpU
    exact h
  have hEcl : (E.toEquiv ⟨p, hpB⟩).1 ∈
      closure (Set.pi Set.univ (fun _ : Fin (M.dim s) => Set.Ioo (0:ℝ) 1)) := by
    rw [hcl]; exact (E.toEquiv ⟨p, hpB⟩).2
  obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hEcl O hO hEO
  have hzc : z ∈ cube (M.dim s) := by rw [← hcl]; exact subset_closure hz
  have hyU : (E.toEquiv.symm ⟨z, hzc⟩).1 ∈ U := by
    have h : (⟨z, hzc⟩ : cube (M.dim s)) ∈ Subtype.val ⁻¹' O := hzO
    rw [hOeq] at h
    exact h
  have hyP : (E.toEquiv.symm ⟨z, hzc⟩).1 ∈ M.emb '' M.closedFace s :=
    hBP (E.toEquiv.symm ⟨z, hzc⟩).2
  have hy : IsPLInteriorPoint (M.dim s) (M.emb '' M.closedFace s)
      (E.toEquiv.symm ⟨z, hzc⟩).1 := by
    refine ⟨B, hBP, mem_nhdsWithin.2 ⟨U, hU, hyU, hUB⟩, hball,
      (E.toEquiv.symm ⟨z, hzc⟩).2, E, fun i => ?_⟩
    rw [show (⟨(E.toEquiv.symm ⟨z, hzc⟩).1, (E.toEquiv.symm ⟨z, hzc⟩).2⟩ : B) =
      E.toEquiv.symm ⟨z, hzc⟩ from rfl, E.toEquiv.apply_symm_apply]
    exact hz i (Set.mem_univ i)
  obtain ⟨x, hx, hxy⟩ := hyP
  exact ⟨x, (hint x).1 ⟨hx, hxy ▸ hy⟩⟩

/-- Two valid morphisms of MF-sets with the same index map and the same maps of points are
equal; the maps of strata are determined because every stratum is attained. -/
theorem FaceIndex.Hom.ext_of_cellMap {I I' : Type} {Y : FaceIndex I} {Y' : FaceIndex I'}
    (hY : Y.Valid) {φ ψ : Y.Hom Y'} (hφ : φ.Valid) (hψ : ψ.Valid)
    (hfun : φ.toFun = ψ.toFun)
    (hcell : ∀ i x, HEq (φ.cellMap i x) (ψ.cellMap i x)) : φ = ψ := by
  obtain ⟨f, g, k⟩ := φ
  obtain ⟨f', g', k'⟩ := ψ
  change f = f' at hfun
  subst hfun
  have hg : g = g' := funext fun i => Equiv.ext fun x => eq_of_heq (hcell i x)
  subst hg
  have hk : k = k' := funext fun i => RelIso.ext fun s => by
    obtain ⟨x, hx⟩ := (hY.1 i).strat_surjective s
    subst hx
    exact ((hφ.1 i).2.2.1 x).symm.trans ((hψ.1 i).2.2.1 x)
  subst hk
  rfl

end ImplicitAtlas.Full.EQ
