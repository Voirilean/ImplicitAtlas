import ImplicitAtlas.Impl.Full.FA.ResolutionKan.FaceRestrict.ChartIso
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Terms.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Mono
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Act
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic

/-!
# Augmented complex isomorphisms (`faceRelIso`, `faceBdIso`, `faceObsIso`) for face restriction

Given `ρ : ResolutionChainData E A ω m R` and `g : Fin (k + 1) → Fin (m + 1)` (`hg : StrictMono g`),
constructs the canonical isomorphisms:
* `faceRelIso ρ g hg t : augRel (coherent bdl.augData t) ≅ augRel (ρ.augCoh (t.along δ))`
* `faceBdIso ρ g hg t : augBd (coherent bdl.augData t) ≅ augBd (ρ.augCoh (t.along δ))`
* `faceObsIso ρ g hg t : augObs (obsCoherent bdl.augData t) ≅ augObs (ρ.augObsCoh (t.along δ))`

proves their compatibility with `augArrow` and `topVectorCycle`, and proves their strict
composition laws under `g ∘ h`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActRel
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapDiagram comapHom reindexTotal reindexTotal_natural totalMap_isIso reindexTotal_isIso)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
  (reindexTotal_comp)
open scoped Classical

section RelBdObsIsos

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]

/-- Helper: `virtualTransport` for `AugAction.Iso` is an isomorphism (via `AugAction.phiZ_isIso`). -/
theorem virtualTransport_isIso_of_iso
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (Φ : AugAction.Iso P Q)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    IsIso (virtualTransport Φ.toAtlasMap R hP hQ) :=
  AugAction.phiZ_isIso Φ R hP hQ (fullSupport X) (fullSupport Y) (fun _ => Iff.rfl)

/-- Helper: `shiftMap` preserves `IsIso`. -/
theorem shiftMap_isIso {C D : HA.ComplexOf R} (f : C ⟶ D) (a : ℤ) [IsIso f] :
    IsIso (shiftMap f a) := by
  refine ⟨⟨shiftMap (inv f) a, ?_, ?_⟩⟩
  · rw [← shiftMap_comp, IsIso.hom_inv_id, shiftMap_id]
  · rw [← shiftMap_comp, IsIso.inv_hom_id, shiftMap_id]

/-- Termwise map on `relDiag` induced by `bundleClosedIso`. -/
def faceRelApp (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : s ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    relTerm (faceSubAtlasBundle ρ g hg).augData t h ⟶
      relTerm ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h) :=
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  shiftMap (virtualTransport (bundleClosedIso ρ g hg t h).toAtlasMap R
      ((faceSubAtlasBundle ρ g hg).augData.units t u)
      (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))) (s.codim : ℤ) ≫
    eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ)
      (relV ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)))
      (bundleKappa_codim ρ g hg t s).symm)

theorem faceRelApp_isIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : s ≤ u) :
    IsIso (faceRelApp ρ g hg t s u h) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  unfold faceRelApp
  haveI := virtualTransport_isIso_of_iso (R := R) (bundleClosedIso ρ g hg t h)
    ((faceSubAtlasBundle ρ g hg).augData.units t u)
    (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
  haveI := shiftMap_isIso (virtualTransport (bundleClosedIso ρ g hg t h).toAtlasMap R
    ((faceSubAtlasBundle ρ g hg).augData.units t u)
    (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))) (s.codim : ℤ)
  infer_instance

/-- `bundleClosedIso` respects the base labels and seeds of `faceSubAtlasBundle` and `ρ.augData`. -/
theorem bundleClosedIso_label_seed (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ u)
    (a : cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
      (faceSubAtlasBundle ρ g hg).subEq.index t u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    labelAt (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).atlas.lab
        ((bundleClosedIso ρ g hg t h).idx a) =
      labelAt ((faceSubAtlasBundle ρ g hg).subEq.atlas t u).atlas.lab a ∧
    HEq (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t u)
          ((bundleClosedIso ρ g hg t h).idx a))
        ((faceSubAtlasBundle ρ g hg).augData.seedAt t u a) := by
  letI : ∀ w, Finite ((rawSub ρ g hg).index w) :=
    Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hS : HEq (rawSub ρ g hg).toCornerAtlas (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas := by
    have h1 := (faceSubAtlasBundle_subEq_heq ρ g hg).symm
    have eD := diagram_comp E ρ.toSemiMap.toHom g hg
    revert h1
    generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD
    subst eD; intro h1; obtain rfl := eq_of_heq h1; exact HEq.rfl
  have key : ∀ {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
        (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
      (eD : rawDiag ρ g hg = D₂)
      {S₂ : CornerAtlas D₂.toFlowCategoryDiagram} [hF₂ : ∀ w, Finite (S₂.index w)]
      (eS : HEq (rawSub ρ g hg).toCornerAtlas S₂)
      {aug₂ : AugmentationData S₂ R} (eaug : HEq (rawAugData ρ g hg) aug₂)
      (s u : D₂.X.Strata t) (h : s ≤ u)
      (φ : AugAction.Iso (closedA aug₂ t h)
        (closedA ρ.augData (t.along (δHom g hg))
          ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)).monotone h)))
      (_ : HEq φ (faceClosedIso ρ g hg t ((strataOrderIsoOfEq eD t).monotone h)))
      (a : cornerIndex D₂.toFlowCategoryDiagram S₂.index t u),
      labelAt (ρ.subAtlasB.atlas (t.along (δHom g hg))
          ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)) u)).atlas.lab
          (φ.idx a) =
        labelAt (S₂.atlas t u).atlas.lab a ∧
      HEq (ρ.augData.seedAt (t.along (δHom g hg))
            ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)) u) (φ.idx a))
          (aug₂.seedAt t u a) := by
    intro D₂ eD S₂ hF₂ eS aug₂ eaug s u h φ hφ a
    subst eD
    obtain rfl := eq_of_heq eS
    obtain rfl := Subsingleton.elim (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)) hF₂
    obtain rfl := eq_of_heq eaug
    obtain rfl := eq_of_heq hφ
    refine ⟨(chartSpace_isRestriction (subEqAtlas ρ) (δHom g hg) t u).2.1 a, ?_⟩
    -- Both `seedAt` evaluate `ρ.augData.seed` at the same triple and index
    unfold AugmentationData.seedAt
    have htr : (idxEquiv (subEqAtlas ρ) (δHom g hg) t u a).1.1.triple = a.1.1.triple.along (δHom g hg) := by
      exact toSlot_triple (δHom g hg) a.1.1
    have h2 := idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t u a
    have aux : ∀ {T₁ T₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (eT : T₁ = T₂)
        (x : ρ.subAtlasB.index T₁) (y : ρ.subAtlasB.index T₂) (hxy : HEq x y)
        (hl₁ : labelAt (ρ.subAtlasB.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t u)).atlas.lab
            (idxEquiv (subEqAtlas ρ) (δHom g hg) t u a) = ρ.augData.baseLabel T₁ x)
        (hl₂ : labelAt ((rawSub ρ g hg).atlas t u).atlas.lab a = ρ.augData.baseLabel T₂ y),
        HEq (cast (congrArg (fun l => (vectorMinus R (Resolution.unitLabels l) Finset.univ).X 0) hl₁.symm)
              (ρ.augData.seed T₁ x).val)
            (cast (congrArg (fun l => (vectorMinus R (Resolution.unitLabels l) Finset.univ).X 0) hl₂.symm)
              (ρ.augData.seed T₂ y).val) := by
      intro T₁ T₂ eT x y hxy hl₁ hl₂
      subst eT; obtain rfl := eq_of_heq hxy
      exact (cast_heq _ _).trans (cast_heq _ _).symm
    exact aux htr _ _ h2 _ _
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) hS
    (faceSubAtlasBundle_augData_heq ρ g hg).symm s u h
    (bundleClosedIso ρ g hg t h) (bundleClosedIso_heq_raw ρ g hg t h) a

/-- Naturality of `virtualTransport (bundleClosedIso ...)` with `extendMap`. -/
theorem faceRel_extend_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u' u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (hs : s ≤ u') (h : u' ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    extendMap (faceSubAtlasBundle ρ g hg).augData t hs h ≫
        virtualTransport (bundleClosedIso ρ g hg t hs).toAtlasMap R
          ((faceSubAtlasBundle ρ g hg).augData.units t u')
          (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u')) =
      virtualTransport (bundleClosedIso ρ g hg t (hs.trans h)).toAtlasMap R
          ((faceSubAtlasBundle ρ g hg).augData.units t u)
          (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u)) ≫
        extendMap ρ.augData (t.along (δHom g hg))
          ((bundleKappa ρ g hg t).monotone hs) ((bundleKappa ρ g hg t).monotone h) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let bdl := faceSubAtlasBundle ρ g hg
  let φP := (bundleClosedIso ρ g hg t (hs.trans h)).toAtlasMap
  let φQ := (bundleClosedIso ρ g hg t hs).toAtlasMap
  have hP := bundleClosedIso_props ρ g hg t (hs.trans h)
  have hQ := bundleClosedIso_props ρ g hg t hs
  have hidx_comm : ∀ a, φQ.idx (restrIdx bdl.subEq.index h a) =
      restrIdx ρ.subAtlasB.index ((bundleKappa ρ g hg t).monotone h) (φP.idx a) := fun a => by
    apply cornerIndex_ext
    · exact (hQ.1 (restrIdx bdl.subEq.index h a)).trans (hP.1 a).symm
    · exact (hQ.2.1 (restrIdx bdl.subEq.index h a)).trans (hP.2.1 a).symm
  have hSS' : ∀ b, b ∈ Set.range (restrIdx bdl.subEq.index h) ↔
      φQ.idx b ∈ Set.range (restrIdx ρ.subAtlasB.index ((bundleKappa ρ g hg t).monotone h)) := by
    intro b
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨φP.idx a, (hidx_comm a).symm⟩
    · rintro ⟨a', ha'⟩
      refine ⟨φP.idx.symm a', φQ.idx.injective ?_⟩
      rw [hidx_comm, Equiv.apply_symm_apply, ha']
  have hcomm : ActRel.atlasMapComp (restrMap bdl.augData t hs h)
        (ActRel.atlasMapRestrict φQ _ _ (bdl.augData.restrValid t s u u' hs h)
          (ρ.augData.restrValid _ _ _ _ ((bundleKappa ρ g hg t).monotone hs)
            ((bundleKappa ρ g hg t).monotone h)) hSS') =
      ActRel.atlasMapComp φP
        (restrMap ρ.augData (t.along (δHom g hg))
          ((bundleKappa ρ g hg t).monotone hs) ((bundleKappa ρ g hg t).monotone h)) := by
    refine ActRel.atlasMap_ext (fun a => ?_) (fun a x => ?_) (fun a v => ?_) (fun I K hK hK' y => ?_)
    · exact Subtype.ext (hidx_comm a)
    · have h1 := hQ.2.2.1 (restrIdx bdl.subEq.index h a) ((restrMap bdl.augData t hs h).gam a x)
      have h2 := hP.2.2.1 a x
      have hr1 : HEq ((restrMap bdl.augData t hs h).gam a x) x := ActChart.gamOf_heq _ x
      have hr2 : HEq ((restrMap ρ.augData _ _ _).gam (φP.idx a) (φP.gam a x)) (φP.gam a x) :=
        ActChart.gamOf_heq _ _
      exact h1.trans (hr1.trans (h2.symm.trans hr2.symm))
    · have h1 := hQ.2.2.2.1 (restrIdx bdl.subEq.index h a) ((restrMap bdl.augData t hs h).obs a v)
      have h2 := hP.2.2.2.1 a v
      have hr1 : HEq ((restrMap bdl.augData t hs h).obs a v) v := ActChart.obsOf_heq _ v
      have hr2 : HEq ((restrMap ρ.augData _ _ _).obs (φP.idx a) (φP.obs a v)) (φP.obs a v) :=
        ActChart.obsOf_heq _ _
      exact h1.trans (hr1.trans (h2.symm.trans hr2.symm))
    · -- chart comparison: both sides are HEq to `restrChart` via `bundleClosedIso_props`
      refine Subtype.ext (Subtype.ext ?_)
      have h1 := hQ.2.2.2.2 _ _ _ _
      have h2 := hP.2.2.2.2 I _ _ y
      -- Both `restrMap` charts come from `ident.restr`, which commutes with `rawSub` by `restrChart_heq`
      have hr_bdl : HEq (((restrMap bdl.augData t hs h).chart I _ _ y).val)
          (bdl.subEq.identification.restr t u' u h I ⟨y.1, le_trans y.2 hs⟩) := by
        -- `restrMap` applies `castSpace ∘ bdl.augData.ident.restr`
        have hi : bdl.augData.ident = bdl.subEq.identification := bdl.augData_ident
        exact (ActChart.castSpace_heq _ _ _).trans (by rw [hi])
      have hr_rho : HEq (((restrMap ρ.augData (t.along (δHom g hg))
            ((bundleKappa ρ g hg t).monotone hs) ((bundleKappa ρ g hg t).monotone h)).chart _ _ _
            (φP.chart I _ _ y)).val)
          (ρ.augData.ident.restr (t.along (δHom g hg)) (bundleKappa ρ g hg t u')
            (bundleKappa ρ g hg t u) ((bundleKappa ρ g hg t).monotone h) _
            ⟨(φP.chart I _ _ y).1, le_trans (φP.chart I _ _ y).2 ((bundleKappa ρ g hg t).monotone hs)⟩) :=
        ActChart.castSpace_heq _ _ _
      have hrestr_comm : HEq (bdl.subEq.identification.restr t u' u h I ⟨y.1, le_trans y.2 hs⟩)
          (ρ.augData.ident.restr (t.along (δHom g hg)) (bundleKappa ρ g hg t u')
            (bundleKappa ρ g hg t u) ((bundleKappa ρ g hg t).monotone h) _
            ⟨(φP.chart I _ _ y).1, le_trans (φP.chart I _ _ y).2 ((bundleKappa ρ g hg t).monotone hs)⟩) := by
        -- Transport back to `rawSub` where `restrChart_heq (subEqAtlas ρ) (δHom g hg)` applies!
        have key : ∀ {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
              (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
            (eD : rawDiag ρ g hg = D₂)
            (S₂ : EquivariantCornerAtlas D₂) (eS : HEq (rawSub ρ g hg) S₂)
            (s u' u : D₂.X.Strata t) (hs : s ≤ u') (h : u' ≤ u)
            (I : Finset (cornerIndex D₂.toFlowCategoryDiagram S₂.index t u))
            (J : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
              (t.along (δHom g hg)) ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)) u)))
            (y : (S₂.atlas t u).atlas.charts.space I)
            (hy : (S₂.atlas t u).chartLevel I y ≤ ⟨u', h⟩)
            (z : (ρ.subAtlasB.atlas (t.along (δHom g hg)) _).atlas.charts.space J)
            (hz : (ρ.subAtlasB.atlas (t.along (δHom g hg)) _).chartLevel J z ≤ _),
            HEq z y →
            (∀ a, a ∈ I ↔ idxEquiv (subEqAtlas ρ) (δHom g hg) t _ (cast (by subst eD; obtain rfl := eq_of_heq eS; rfl) a) ∈ J) →
            HEq (S₂.identification.restr t u' u h I ⟨y, hy⟩)
              (ρ.augData.ident.restr (t.along (δHom g hg)) _ _
                ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)).monotone h)
                J ⟨z, hz⟩) := by
          intro D₂ eD S₂ eS s u' u hs h I J y hy z hz hzy hIJ
          subst eD; obtain rfl := eq_of_heq eS
          have eJ : I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t u) = J := by
            ext b
            obtain ⟨a, rfl⟩ := (idxEquiv (subEqAtlas ρ) (δHom g hg) t u).surjective b
            rw [(idxEquiv (subEqAtlas ρ) (δHom g hg) t u).injective.mem_finset_image, hIJ a]
          have hrc := restrChart_heq (subEqAtlas ρ) (δHom g hg) t u' u h I ⟨y, hy⟩
          have hz_eq : HEq (chartSpace (subEqAtlas ρ) (δHom g hg) t u I y) z :=
            (chartSpace_heq (subEqAtlas ρ) (δHom g hg) t u I y).trans hzy.symm
          have hcongr : ∀ {J₁ J₂ : Finset _} (hJ : J₁ = J₂)
              (p₁ : {p : (ρ.subAtlasB.atlas _ _).atlas.charts.space J₁ // _})
              (p₂ : {p : (ρ.subAtlasB.atlas _ _).atlas.charts.space J₂ // _}),
              HEq p₁.1 p₂.1 →
              HEq (ρ.augData.ident.restr (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t u')
                    (kappa ρ.pullbackDiagram (δHom g hg) t u) ((kappa ρ.pullbackDiagram (δHom g hg) t).monotone h) J₁ p₁)
                  (ρ.augData.ident.restr (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t u')
                    (kappa ρ.pullbackDiagram (δHom g hg) t u) ((kappa ρ.pullbackDiagram (δHom g hg) t).monotone h) J₂ p₂) := by
            intro J₁ J₂ hJ p₁ p₂ hp; subst hJ; obtain rfl : p₁ = p₂ := Subtype.ext (eq_of_heq hp); exact HEq.rfl
          exact (chartSpace_heq (subEqAtlas ρ) (δHom g hg) t u' _ _).symm.trans
            (hrc.trans (hcongr eJ _ _ hz_eq))
        refine key (diagram_comp E ρ.toSemiMap.toHom g hg) bdl.subEq (faceSubAtlasBundle_subEq_heq ρ g hg).symm
          s u' u hs h I _ y.1 (le_trans y.2 hs) (φP.chart I _ _ y).1
          (le_trans (φP.chart I _ _ y).2 ((bundleKappa ρ g hg t).monotone hs)) h2 (fun a => ?_)
        have hmem := φP.mem_image I a
        have heq_idx : φP.idx a = idxEquiv (subEqAtlas ρ) (δHom g hg) t _
            (cast (by
              have eD := diagram_comp E ρ.toSemiMap.toHom g hg
              have eS := (faceSubAtlasBundle_subEq_heq ρ g hg).symm
              revert eS
              generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD
              subst eD; intro eS; obtain rfl := eq_of_heq eS; rfl) a) := by
          apply cornerIndex_ext
          · exact (hP.1 a).trans (by
              have eD := diagram_comp E ρ.toSemiMap.toHom g hg
              have eS := (faceSubAtlasBundle_subEq_heq ρ g hg).symm
              revert eS
              generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD u a
              subst eD; intro eS; obtain rfl := eq_of_heq eS; rfl)
          · exact (hP.2.1 a).trans (by
              have h1 := (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t _ _).symm
              refine HEq.trans ?_ h1
              have eD := diagram_comp E ρ.toSemiMap.toHom g hg
              have eS := (faceSubAtlasBundle_subEq_heq ρ g hg).symm
              revert eS
              generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD u a
              subst eD; intro eS; obtain rfl := eq_of_heq eS; exact HEq.rfl)
        rw [← heq_idx]
        exact hmem
      exact eq_of_heq (h1.trans (hr_bdl.trans (hrestr_comm.trans hr_rho.symm)))
  have hcyc : ((vectorTransport (ActRel.atlasMapComplFinIso φQ _ _ hSS') R).f 0).hom
        (bdl.augData.restrCycle t u' u h).val =
      (ρ.augData.restrCycle (t.along (δHom g hg)) (bundleKappa ρ g hg t u')
        (bundleKappa ρ g hg t u) ((bundleKappa ρ g hg t).monotone h)).val :=
    CycleProduct.cycleProd_vt R
      (bdl.subEq.atlas t u').atlas.lab (bdl.augData.seedAt t u')
      (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u')).atlas.lab
      (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t u'))
      _ _ (ActRel.atlasMapComplFinIso φQ _ _ hSS')
      (fun x => (bundleClosedIso_label_seed ρ g hg t hs x.1).1)
      (fun x v => hQ.2.2.2.1 x.1 v)
      (fun x => (bundleClosedIso_label_seed ρ g hg t hs x.1).2)
  exact ActRel.virtualTransport_faceComponent
    (bdl.augData.units t u) (bdl.augData.units t u')
    (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
    (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u'))
    (Set.range (restrIdx bdl.subEq.index h))
    (Set.range (restrIdx ρ.subAtlasB.index ((bundleKappa ρ g hg t).monotone h)))
    (bdl.augData.restrValid t s u u' hs h)
    (ρ.augData.restrValid _ _ _ _ ((bundleKappa ρ g hg t).monotone hs)
      ((bundleKappa ρ g hg t).monotone h))
    (fun a => bdl.augData.units t u' a.val)
    (fun a => ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u') a.val)
    (restrMap bdl.augData t hs h)
    (restrMap ρ.augData (t.along (δHom g hg))
      ((bundleKappa ρ g hg t).monotone hs) ((bundleKappa ρ g hg t).monotone h))
    φP φQ hSS' hcomm
    (bdl.augData.restrCycle t u' u h).val (bdl.augData.restrCycle t u' u h).closed
    (ρ.augData.restrCycle _ _ _ _).val (ρ.augData.restrCycle _ _ _ _).closed
    hcyc

/-- Naturality of `faceRelApp` with `pushMap`. -/
theorem faceRel_push_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s s' u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ s') (h' : s' ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    pushMap (faceSubAtlasBundle ρ g hg).augData t h h' ≫ faceRelApp ρ g hg t s' u h' =
      faceRelApp ρ g hg t s u (h.trans h') ≫
        pushMap ρ.augData (t.along (δHom g hg))
          ((bundleKappa ρ g hg t).monotone h) ((bundleKappa ρ g hg t).monotone h') := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  by_cases he : s = s'
  · subst he
    rw [pushMap_self, pushMap_self, Category.id_comp, Category.comp_id]
  · have he' : bundleKappa ρ g hg t s ≠ bundleKappa ρ g hg t s' := fun hEq =>
      he ((bundleKappa ρ g hg t).injective hEq)
    rw [pushMap_of_ne _ t h h' he, pushMap_of_ne _ (t.along (δHom g hg)) _ _ he']
    let bdl := faceSubAtlasBundle ρ g hg
    have hPs := bundleClosedIso_props ρ g hg t (h.trans h')
    have hPs' := bundleClosedIso_props ρ g hg t h'
    have hlab : (bundleClosedIso ρ g hg t h').toAtlasMap.toLabelIso =
        (bundleClosedIso ρ g hg t (h.trans h')).toAtlasMap.toLabelIso := by
      have hi : (bundleClosedIso ρ g hg t h').idx = (bundleClosedIso ρ g hg t (h.trans h')).idx :=
        Equiv.ext fun a => cornerIndex_ext _ _ ((hPs'.1 a).trans (hPs.1 a).symm)
          ((hPs'.2.1 a).trans (hPs.2.1 a).symm)
      cases h1 : (bundleClosedIso ρ g hg t h').toAtlasMap.toLabelIso with
      | mk idx1 gam1 obs1 oa1 =>
        cases h2 : (bundleClosedIso ρ g hg t (h.trans h')).toAtlasMap.toLabelIso with
        | mk idx2 gam2 obs2 oa2 =>
          have eidx : idx1 = idx2 := by
            have := congrArg LabelIso.idx h1
            have := congrArg LabelIso.idx h2
            exact hi
          subst eidx
          have egam : gam1 = gam2 := funext fun a => MulEquiv.ext fun x => eq_of_heq (by
            have g1 := hPs'.2.2.1 a x
            have g2 := hPs.2.2.1 a x
            rw [show (bundleClosedIso ρ g hg t h').gam a x = gam1 a x from by
              exact congrArg (fun l => l.gam a x) h1] at g1
            rw [show (bundleClosedIso ρ g hg t (h.trans h')).gam a x = gam2 a x from by
              exact congrArg (fun l => l.gam a x) h2] at g2
            exact g1.trans g2.symm)
          have eobs : obs1 = obs2 := funext fun a => ContinuousLinearEquiv.ext <| funext fun v => eq_of_heq (by
            have o1 := hPs'.2.2.2.1 a v
            have o2 := hPs.2.2.2.1 a v
            rw [show (bundleClosedIso ρ g hg t h').obs a v = obs1 a v from by
              exact congrArg (fun l => l.obs a v) h1] at o1
            rw [show (bundleClosedIso ρ g hg t (h.trans h')).obs a v = obs2 a v from by
              exact congrArg (fun l => l.obs a v) h2] at o2
            exact o1.trans o2.symm)
          subst egam eobs
          rfl
    have hchart : ∀ I K hK hK' (y : (closedA bdl.augData t (h.trans h')).charts.space I),
        ((bundleClosedIso ρ g hg t h').chart I K hK' ⟨y.val, le_trans y.property h⟩).val =
          ((bundleClosedIso ρ g hg t (h.trans h')).chart I K hK y).val := fun I K hK hK' y =>
      eq_of_heq ((hPs'.2.2.2.2 I K hK' ⟨y.val, le_trans y.property h⟩).trans
        (hPs.2.2.2.2 I K hK y).symm)
    -- Apply `ActRel.virtualTransport_pushOp` degreewise
    have hc1 := bundleKappa_codim ρ g hg t s
    have hc2 := bundleKappa_codim ρ g hg t s'
    ext q : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have key := ActRel.virtualTransport_pushOp
      (bdl.subEq.atlas t u) (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
      (bdl.augData.valid t u) (ρ.augData.valid (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
      (bdl.augData.units t u) (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
      (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
      (s' := ⟨bundleKappa ρ g hg t s, (bundleKappa ρ g hg t).monotone (h.trans h')⟩)
      (t' := ⟨bundleKappa ρ g hg t s', (bundleKappa ρ g hg t).monotone h'⟩)
      ((bundleKappa ρ g hg t).monotone h)
      ((s.codim : ℤ) - s'.codim)
      (codim_dim t h h')
      (by
        have hd := codim_dim (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)
          ((bundleKappa ρ g hg t).monotone h')
        rw [hc1, hc2] at hd
        exact hd)
      (bundleClosedIso ρ g hg t (h.trans h')).toAtlasMap
      (bundleClosedIso ρ g hg t h').toAtlasMap
      hlab hchart
      (q - s.codim) (q - s'.codim) (by omega) x
    -- Unpack `eqToHom` on codimensions (which are equal by `hc1, hc2`)
    have hpack : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ea : a₁ = a₂) (eb : b₁ = b₂)
        (hdimB : (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).baseStrata.dim
            ⟨bundleKappa ρ g hg t s', (bundleKappa ρ g hg t).monotone h'⟩ =
          (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).baseStrata.dim
            ⟨bundleKappa ρ g hg t s, (bundleKappa ρ g hg t).monotone (h.trans h')⟩ +
            ((a₁ : ℤ) - (b₁ : ℤ)))
        (hdimB' : (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).baseStrata.dim
            ⟨bundleKappa ρ g hg t s', (bundleKappa ρ g hg t).monotone h'⟩ =
          (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).baseStrata.dim
            ⟨bundleKappa ρ g hg t s, (bundleKappa ρ g hg t).monotone (h.trans h')⟩ +
            ((a₂ : ℤ) - (b₂ : ℤ)))
        (hkeq : pushOp (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
            (ρ.augData.valid _ _) R (ρ.augData.units _ _) (fullSupport _)
            ((bundleKappa ρ g hg t).monotone h) ((a₂ : ℤ) - (b₂ : ℤ)) hdimB'
            (q - (a₂ : ℤ)) (q - (b₂ : ℤ)) (by omega)
            (((virtualTransport (bundleClosedIso ρ g hg t (h.trans h')).toAtlasMap R
              (bdl.augData.units t u) (ρ.augData.units _ _)).f (q - (a₂ : ℤ))).hom x) =
          ((virtualTransport (bundleClosedIso ρ g hg t h').toAtlasMap R
              (bdl.augData.units t u) (ρ.augData.units _ _)).f (q - (b₂ : ℤ))).hom
            (pushOp (bdl.subEq.atlas t u) (bdl.augData.valid t u) R (bdl.augData.units t u)
              (fullSupport _) h ((a₂ : ℤ) - (b₂ : ℤ)) (codim_dim t h h')
              (q - (a₂ : ℤ)) (q - (b₂ : ℤ)) (by omega) x)),
        ((eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ)
            (relV ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h'))) eb.symm)).f q).hom
          (((virtualTransport (bundleClosedIso ρ g hg t h').toAtlasMap R
            (bdl.augData.units t u) (ρ.augData.units _ _)).f (q - (b₂ : ℤ))).hom
            (pushOp (bdl.subEq.atlas t u) (bdl.augData.valid t u) R (bdl.augData.units t u)
              (fullSupport _) h ((a₂ : ℤ) - (b₂ : ℤ)) (codim_dim t h h')
              (q - (a₂ : ℤ)) (q - (b₂ : ℤ)) (by omega) x)) =
        pushOp (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
          (ρ.augData.valid _ _) R (ρ.augData.units _ _) (fullSupport _)
          ((bundleKappa ρ g hg t).monotone h) ((a₁ : ℤ) - (b₁ : ℤ)) hdimB
          (q - (a₁ : ℤ)) (q - (b₁ : ℤ)) (by omega)
          (((eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ)
            (relV ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone (h.trans h')))) ea.symm)).f q).hom
            (((virtualTransport (bundleClosedIso ρ g hg t (h.trans h')).toAtlasMap R
              (bdl.augData.units t u) (ρ.augData.units _ _)).f (q - (a₂ : ℤ))).hom x)) := by
      intro a₁ a₂ b₁ b₂ ea eb hdimB hdimB' hkeq
      subst ea eb
      simpa only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] using hkeq.symm
    exact hpack _ _ _ _ hc1 hc2 (codim_dim (t.along (δHom g hg))
      ((bundleKappa ρ g hg t).monotone h) ((bundleKappa ρ g hg t).monotone h')) _ key

/-- Naturality of `faceRelApp` on `relDiag`. -/
theorem faceRelApp_natural (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (a b c d : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    relMap (faceSubAtlasBundle ρ g hg).augData t h i l r ≫ faceRelApp ρ g hg t c d i =
      faceRelApp ρ g hg t a b h ≫
        relMap ρ.augData (t.along (δHom g hg))
          ((bundleKappa ρ g hg t).monotone h) ((bundleKappa ρ g hg t).monotone i)
          ((bundleKappa ρ g hg t).monotone l) ((bundleKappa ρ g hg t).monotone r) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  unfold relMap
  rw [Category.assoc, faceRel_push_comm ρ g hg t l i, ← Category.assoc, ← Category.assoc]
  congr 1
  unfold faceRelApp
  rw [← Category.assoc, ← shiftMap_comp, faceRel_extend_comm ρ g hg t (l.trans i) r,
    shiftMap_comp, Category.assoc]
  congr 1
  have hc := bundleKappa_codim ρ g hg t a
  have key : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) {C₁ C₂ : HA.ComplexOf R} (f : C₁ ⟶ C₂),
      shiftMap f (n₂ : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) C₂) hn.symm) =
        eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) C₁) hn.symm) ≫ shiftMap f (n₁ : ℤ) := by
    intro n₁ n₂ hn C₁ C₂ f; subst hn; simp
  exact key _ _ hc _

/-- Canonical isomorphism `augRel (coherent bdl.augData t) ≅ augRel (ρ.augCoh (t.along δ))`. -/
def faceRelIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    augRel (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t) ≅
      augRel (ρ.augCoh (t.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let u : HA.DiagramHom
      (relDiag (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t))
      (comapDiagram (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
        (relDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    { app := fun a b h => faceRelApp ρ g hg t a b h
      naturality := fun h i l r => faceRelApp_natural ρ g hg t _ _ _ _ h i l r }
  haveI : IsIso (HA.totalMap u) := totalMap_isIso u fun a b h => faceRelApp_isIso ρ g hg t a b h
  haveI : IsIso (reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
      (relDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    reindexTotal_isIso (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono _
  exact asIso (HA.totalMap u ≫ reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
    (relDiag (ρ.augCoh (t.along (δHom g hg)))))

/-! ### Boundary complex isomorphism `faceBdIso` -/

private theorem face_top_iff (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t} :
    IsTopPair (bundleKappa ρ g hg t a) (bundleKappa ρ g hg t b) ↔ IsTopPair a b := by
  unfold IsTopPair
  rw [bundleKappa_codim, bundleKappa_codim]

/-- Termwise map on `bdDiag` induced by `bundleClosedIso`. -/
def faceBdApp (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : a ≤ b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    bdTerm (faceSubAtlasBundle ρ g hg).augData t h ⟶
      bdTerm ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h) :=
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  if hab : IsTopPair a b then
    eqToHom (bdTerm_top (faceSubAtlasBundle ρ g hg).augData t h hab) ≫
      AugAction.bdPhiZ (bundleClosedIso ρ g hg t h) R
        ((faceSubAtlasBundle ρ g hg).augData.units t b)
        (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t b))
        (fullSupport _) (fullSupport _) (fun _ => Iff.rfl) ≫
      eqToHom (bdTerm_top ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)
        ((face_top_iff ρ g hg t).2 hab)).symm
  else
    eqToHom (bdTerm_of_not (faceSubAtlasBundle ρ g hg).augData t h hab) ≫
      faceRelApp ρ g hg t a b h ≫
      eqToHom (bdTerm_of_not ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)
        (fun h' => hab ((face_top_iff ρ g hg t).1 h'))).symm

theorem faceBdApp_isIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : a ≤ b) :
    IsIso (faceBdApp ρ g hg t a b h) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  unfold faceBdApp
  split_ifs
  · haveI := AugAction.bdPhiZ_isIso (bundleClosedIso ρ g hg t h) R
      ((faceSubAtlasBundle ρ g hg).augData.units t b)
      (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t b))
      (fullSupport _) (fullSupport _) (fun _ => Iff.rfl)
    infer_instance
  · haveI := faceRelApp_isIso ρ g hg t a b h
    infer_instance

theorem faceBdApp_square (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : a ≤ b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    faceBdApp ρ g hg t a b h ≫
        bdArrowApp ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h) =
      bdArrowApp (faceSubAtlasBundle ρ g hg).augData t h ≫ faceRelApp ρ g hg t a b h := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  by_cases hab : IsTopPair a b
  · have hab' := (face_top_iff ρ g hg t).2 hab
    rw [faceBdApp, dif_pos hab, bdArrowApp, bdArrowApp, dif_pos hab, dif_pos hab']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (fun m => eqToHom (bdTerm_top _ t h hab) ≫ m) ?_
    have hn := AugAction.virtualArrow_natural (bundleClosedIso ρ g hg t h) R
      ((faceSubAtlasBundle ρ g hg).augData.units t b)
      (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t b))
      (fullSupport _) (fullSupport _) (fun _ => Iff.rfl)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ toShift _ _ _) hn.symm).trans
      ((Category.assoc _ _ _).trans ?_))
    exact congrArg (fun m => (virtualBoundaryArrow _ R _).app (fullSupport _) ≫ m)
      (AugAction.toShift_natural _ (a.codim : ℤ) ((bundleKappa ρ g hg t a).codim : ℤ)
        (by exact_mod_cast hab.1) (by exact_mod_cast hab'.1) _)
  · have hab' : ¬ IsTopPair (bundleKappa ρ g hg t a) (bundleKappa ρ g hg t b) :=
      fun h' => hab ((face_top_iff ρ g hg t).1 h')
    rw [faceBdApp, dif_neg hab, bdArrowApp, bdArrowApp, dif_neg hab, dif_neg hab']
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem faceBdApp_natural (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (a b c d : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t)
    (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    bdMap (faceSubAtlasBundle ρ g hg).augData t h i l r ≫ faceBdApp ρ g hg t c d i =
      faceBdApp ρ g hg t a b h ≫
        bdMap ρ.augData (t.along (δHom g hg))
          ((bundleKappa ρ g hg t).monotone h) ((bundleKappa ρ g hg t).monotone i)
          ((bundleKappa ρ g hg t).monotone l) ((bundleKappa ρ g hg t).monotone r) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  haveI := AugAction.bdArrowApp_mono ρ.augData (t.along (δHom g hg))
    ((bundleKappa ρ g hg t).monotone i)
  rw [← cancel_mono (bdArrowApp ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone i))]
  have n1 := (bdArrow (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t)).naturality h i l r
  have n2 := (bdArrow (ρ.augCoh (t.along (δHom g hg)))).naturality
    ((bundleKappa ρ g hg t).monotone h) ((bundleKappa ρ g hg t).monotone i)
    ((bundleKappa ρ g hg t).monotone l) ((bundleKappa ρ g hg t).monotone r)
  rw [Category.assoc, Category.assoc, faceBdApp_square, n2, ← Category.assoc, n1, Category.assoc,
    faceRelApp_natural, ← Category.assoc, ← faceBdApp_square, Category.assoc]

/-- Canonical isomorphism `augBd (coherent bdl.augData t) ≅ augBd (ρ.augCoh (t.along δ))`. -/
def faceBdIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    augBd (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t) ≅
      augBd (ρ.augCoh (t.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let u : HA.DiagramHom
      (bdDiag (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t))
      (comapDiagram (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
        (bdDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    { app := fun a b h => faceBdApp ρ g hg t a b h
      naturality := fun h i l r => faceBdApp_natural ρ g hg t _ _ _ _ h i l r }
  haveI : IsIso (HA.totalMap u) := totalMap_isIso u fun a b h => faceBdApp_isIso ρ g hg t a b h
  haveI : IsIso (reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
      (bdDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    reindexTotal_isIso (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono _
  exact asIso (HA.totalMap u ≫ reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
    (bdDiag (ρ.augCoh (t.along (δHom g hg)))))

theorem faceBdIso_square (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    (faceBdIso ρ g hg t).hom ≫ augArrow (ρ.augCoh (t.along (δHom g hg))) =
      augArrow (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t) ≫
        (faceRelIso ρ g hg t).hom := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let B : HA.DiagramHom
      (bdDiag (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t))
      (comapDiagram (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
        (bdDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    { app := fun a b h => faceBdApp ρ g hg t a b h
      naturality := fun h i l r => faceBdApp_natural ρ g hg t _ _ _ _ h i l r }
  let A' : HA.DiagramHom
      (relDiag (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t))
      (comapDiagram (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
        (relDiag (ρ.augCoh (t.along (δHom g hg))))) :=
    { app := fun a b h => faceRelApp ρ g hg t a b h
      naturality := fun h i l r => faceRelApp_natural ρ g hg t _ _ _ _ h i l r }
  have key : HA.DiagramHom.comp B
        (comapHom (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
          (bdArrow (ρ.augCoh (t.along (δHom g hg))))) =
      HA.DiagramHom.comp (bdArrow (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t)) A' :=
    HA.DiagramHom.ext _ _ fun a b h => faceBdApp_square ρ g hg t a b h
  change (HA.totalMap B ≫ reindexTotal _ _ _) ≫ HA.totalMap (bdArrow _) =
    HA.totalMap (bdArrow _) ≫ HA.totalMap A' ≫ reindexTotal _ _ _
  rw [Category.assoc, ← reindexTotal_natural, ← Category.assoc, ← HA.totalMap_comp, key,
    HA.totalMap_comp, Category.assoc]

/-! ### Obstruction complex isomorphism `faceObsIso` -/

/-- Termwise map on `obsDiag` induced by `bundleClosedIso`. -/
def faceObsApp (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    vectorMinus R ((faceSubAtlasBundle ρ g hg).subEq.atlas t u).atlas.lab Finset.univ ⟶
      vectorMinus R (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).atlas.lab
        Finset.univ :=
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  vectorTransport ((bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso.fin
    Finset.univ Finset.univ (fun _ => by simp)) R

theorem faceObsApp_isAdded (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    FaceObs.IsAdded R
      ((faceSubAtlasBundle ρ g hg).subEq.atlas t u).atlas.lab
      (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).atlas.lab
      (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
      (bundleClosedIso ρ g hg t (le_refl u)).idx
      (faceObsApp ρ g hg t u) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  exact ActObs.isAdded_vt R (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
    (bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso
    (bundleClosedIso_props ρ g hg t (le_refl u)).2.2.2.1

theorem faceObsApp_isIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t) :
    IsIso (faceObsApp ρ g hg t u) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let ψ := (bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso
  let ψinv : LabelIso (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t u)).atlas.lab
      ((faceSubAtlasBundle ρ g hg).subEq.atlas t u).atlas.lab :=
    { idx := ψ.idx.symm
      gam := fun b => (ψ.gam (ψ.idx.symm b)).symm
      obs := fun b => (ψ.obs (ψ.idx.symm b)).symm
      obs_act := fun b x v => by
        apply (ψ.obs (ψ.idx.symm b)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        have h1 := ψ.obs_act (ψ.idx.symm b) ((ψ.gam (ψ.idx.symm b)).symm x)
          ((ψ.obs (ψ.idx.symm b)).symm v)
        rw [MulEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          Equiv.apply_symm_apply] at h1
        exact h1.symm }
  let ginv := vectorTransport (ψinv.fin Finset.univ Finset.univ (fun _ => by simp)) R
  have hobs_inv : ∀ b v, HEq (ψinv.obs b v) v := fun b v => by
    have h1 := (bundleClosedIso_props ρ g hg t (le_refl u)).2.2.2.1 (ψ.idx.symm b) (ψinv.obs b v)
    have h2 : ψ.obs (ψ.idx.symm b) (ψinv.obs b v) = v :=
      (ψ.obs (ψ.idx.symm b)).apply_symm_apply v
    rw [h2] at h1
    exact h1.symm
  have hinv_add : FaceObs.IsAdded R _ _ ((faceSubAtlasBundle ρ g hg).augData.seedAt t u) ψ.idx.symm ginv :=
    ActObs.isAdded_vt R _ ψinv hobs_inv
  have hfwd_add := faceObsApp_isAdded ρ g hg t u
  have hls := bundleClosedIso_label_seed ρ g hg t (le_refl u)
  have hid1 : FaceObs.IsAdded R _ _ ((faceSubAtlasBundle ρ g hg).augData.seedAt t u) id (𝟙 _) := by
    have h := ActObs.isAdded_vt R ((faceSubAtlasBundle ρ g hg).augData.seedAt t u)
      (LabelIso.mk (Equiv.refl _) (fun _ => MulEquiv.refl _)
        (fun _ => ContinuousLinearEquiv.refl ℝ _) (fun _ _ _ => rfl))
      (fun _ _ => HEq.rfl)
    -- Use `obsMap` at `le_refl` = `𝟙` instead of `vectorTransport refl`!
    have hobs_id := FaceObs.isAdded_restr (faceSubAtlasBundle ρ g hg).augData t (le_refl u)
    rw [(AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t).obs_self u] at hobs_id
    exact hobs_id
  have hid2 : FaceObs.IsAdded R _ _ (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t u)) id (𝟙 _) := by
    have hobs_id := FaceObs.isAdded_restr ρ.augData (t.along (δHom g hg)) (le_refl (bundleKappa ρ g hg t u))
    rw [(ρ.augObsCoh (t.along (δHom g hg))).obs_self _] at hobs_id
    exact hobs_id
  refine ⟨⟨ginv, ?_, ?_⟩⟩
  · have hcomp := FaceObs.IsAdded.comp R ψ.idx.symm.injective
      (fun b => by
        have h1 := (hls (ψ.idx.symm b)).1
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm)
      (fun b => by
        have h1 := (hls (ψ.idx.symm b)).2
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm)
      hfwd_add hinv_add
    exact ActObs.isAdded_unique_eq R (by ext a; exact Equiv.symm_apply_apply _ a) hcomp hid1
  · have hcomp := FaceObs.IsAdded.comp R ψ.idx.injective
      (fun a => (hls a).1) (fun a => (hls a).2) hinv_add hfwd_add
    exact ActObs.isAdded_unique_eq R (by ext b; exact Equiv.apply_symm_apply _ b) hcomp hid2

theorem faceObsApp_natural (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {u' u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : u' ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    obsMap (faceSubAtlasBundle ρ g hg).augData t h ≫ faceObsApp ρ g hg t u' =
      faceObsApp ρ g hg t u ≫
        obsMap ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have h1 := FaceObs.IsAdded.comp R
    (bundleClosedIso ρ g hg t (le_refl u')).idx.injective
    (fun a => (bundleClosedIso_label_seed ρ g hg t (le_refl u') a).1)
    (fun a => (bundleClosedIso_label_seed ρ g hg t (le_refl u') a).2)
    (FaceObs.isAdded_restr (faceSubAtlasBundle ρ g hg).augData t h)
    (faceObsApp_isAdded ρ g hg t u')
  have h2 := FaceObs.IsAdded.comp R
    (ρ.augData.ident.restr_isRestriction (t.along (δHom g hg)) (bundleKappa ρ g hg t u')
      (bundleKappa ρ g hg t u) ((bundleKappa ρ g hg t).monotone h)).1
    (FaceObs.restr_label ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h))
    (FaceObs.restr_seed ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h))
    (faceObsApp_isAdded ρ g hg t u)
    (FaceObs.isAdded_restr ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h))
  refine ActObs.isAdded_unique_eq R ?_ h1 h2
  funext a
  have hp1 := bundleClosedIso_props ρ g hg t (le_refl u')
  have hp2 := bundleClosedIso_props ρ g hg t (le_refl u)
  exact cornerIndex_ext _ _ ((hp1.1 _).trans (hp2.1 a).symm) ((hp1.2.1 _).trans (hp2.2.1 a).symm)

/-- Canonical isomorphism `augObs (obsCoherent bdl.augData t) ≅ augObs (ρ.augObsCoh (t.along δ))`. -/
def faceObsIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    augObs (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t) ≅
      augObs (ρ.augObsCoh (t.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let u : HA.DiagramHom
      (obsDiag (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t))
      (comapDiagram (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
        (obsDiag (ρ.augObsCoh (t.along (δHom g hg))))) :=
    { app := fun _ b _ => faceObsApp ρ g hg t b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg t r }
  haveI : IsIso (HA.totalMap u) := totalMap_isIso u fun _ b _ => faceObsApp_isIso ρ g hg t b
  haveI : IsIso (reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
      (obsDiag (ρ.augObsCoh (t.along (δHom g hg))))) :=
    reindexTotal_isIso (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono _
  exact asIso (HA.totalMap u ≫ reindexTotal (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono
    (obsDiag (ρ.augObsCoh (t.along (δHom g hg)))))

/-- `faceObsIso` sends the top-stratum vertex inclusion of `cycleOn` to that of `ρ`. -/
theorem faceObsIso_topVectorCycle (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (h : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Supp t) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    let sTop := FModule.Strata.top (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X t h
    let h' : ρ.pullbackDiagram.X.Supp (t.along (δHom g hg)) :=
      (supp_along (δHom g hg) ρ.pullbackDiagram.X t).1
        (by rwa [← diagram_comp E ρ.toSemiMap.toHom g hg] at h)
    let sTop' := FModule.Strata.top ρ.pullbackDiagram.X (t.along (δHom g hg)) h'
    ((faceObsIso ρ g hg t).hom.f 0).hom
        (((HA.vertexIncl (obsDiag (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t)) sTop).f 0).hom
          ((faceSubAtlasBundle ρ g hg).augData.cycleOn t sTop Finset.univ).val) =
      ((HA.vertexIncl (obsDiag (ρ.augObsCoh (t.along (δHom g hg)))) sTop').f 0).hom
        (ρ.augData.cycleOn (t.along (δHom g hg)) sTop' Finset.univ).val := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  intro sTop h' sTop'
  have htop : bundleKappa ρ g hg t sTop = sTop' := by
    apply le_antisymm (FModule.Strata.le_top _ _ _ _)
    have h1 := (bundleKappa ρ g hg t).monotone (FModule.Strata.le_top _ t h ((bundleKappa ρ g hg t).symm sTop'))
    rwa [OrderIso.apply_symm_apply] at h1
  have hvn : HA.vertexIncl (obsDiag (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t)) sTop ≫
        (faceObsIso ρ g hg t).hom =
      faceObsApp ρ g hg t sTop ≫
        HA.vertexIncl (obsDiag (ρ.augObsCoh (t.along (δHom g hg)))) (bundleKappa ρ g hg t sTop) := by
    dsimp only [faceObsIso, asIso_hom]
    rw [← Category.assoc, HA.vertexIncl_naturality, Category.assoc]
    congr 1
    exact ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.vertex_reindex
      (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono _ sTop
  have hstep := congrArg (fun f => (f.f 0).hom ((faceSubAtlasBundle ρ g hg).augData.cycleOn t sTop Finset.univ).val) hvn
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hstep
  rw [hstep]
  have hcyc : ((faceObsApp ρ g hg t sTop).f 0).hom
        ((faceSubAtlasBundle ρ g hg).augData.cycleOn t sTop Finset.univ).val =
      (ρ.augData.cycleOn (t.along (δHom g hg)) (bundleKappa ρ g hg t sTop) Finset.univ).val :=
    CycleProduct.cycleProd_vt R
      ((faceSubAtlasBundle ρ g hg).subEq.atlas t sTop).atlas.lab
      ((faceSubAtlasBundle ρ g hg).augData.seedAt t sTop)
      (ρ.subAtlasB.atlas (t.along (δHom g hg)) (bundleKappa ρ g hg t sTop)).atlas.lab
      (ρ.augData.seedAt (t.along (δHom g hg)) (bundleKappa ρ g hg t sTop))
      Finset.univ Finset.univ _
      (fun x => (bundleClosedIso_label_seed ρ g hg t (le_refl sTop) x.1).1)
      (fun x v => (bundleClosedIso_props ρ g hg t (le_refl sTop)).2.2.2.1 x.1 v)
      (fun x => (bundleClosedIso_label_seed ρ g hg t (le_refl sTop) x.1).2)
  rw [hcyc]
  revert htop
  generalize bundleKappa ρ g hg t sTop = s₁
  intro htop; subst htop; rfl

/-! ### Strict composition laws for `faceRelIso`, `faceBdIso`, and `faceObsIso` -/

theorem totalMap_reindex_comp {S₁ S₂ S₃ : Type} [PartialOrder S₁] [Fintype S₁]
    [PartialOrder S₂] [Fintype S₂] [PartialOrder S₃] [Fintype S₃]
    {F₁ : HA.Diagram R S₁} {F₂ : HA.Diagram R S₂} {F₃ : HA.Diagram R S₃}
    (φ : S₁ → S₂) (hφ : StrictMono φ) (ψ : S₂ → S₃) (hψ : StrictMono ψ)
    (u : HA.DiagramHom F₁ (comapDiagram φ hφ F₂))
    (v : HA.DiagramHom F₂ (comapDiagram ψ hψ F₃))
    (w : HA.DiagramHom F₁ (comapDiagram (fun s => ψ (φ s)) (hψ.comp hφ) F₃))
    (hw : ∀ a b h, u.app a b h ≫ v.app (φ a) (φ b) (hφ.monotone h) = w.app a b h) :
    (HA.totalMap u ≫ reindexTotal φ hφ F₂) ≫ (HA.totalMap v ≫ reindexTotal ψ hψ F₃) =
      HA.totalMap w ≫ reindexTotal (fun s => ψ (φ s)) (hψ.comp hφ) F₃ := by
  rw [Category.assoc, ← Category.assoc (reindexTotal φ hφ F₂), ← reindexTotal_natural,
    ← Category.assoc, ← HA.totalMap_comp, Category.assoc, reindexTotal_comp]
  have heq : HA.DiagramHom.comp u (comapHom φ hφ v) = w := HA.DiagramHom.ext _ _ hw
  rw [heq]

private theorem totalMap_reindex_heq_comp
    {S₁ S₂ S₂' S₃ S₁' S₃' : Type}
    [p1 : PartialOrder S₁] [f1 : Fintype S₁]
    [p2 : PartialOrder S₂] [f2 : Fintype S₂]
    [p2' : PartialOrder S₂'] [f2' : Fintype S₂']
    [p3 : PartialOrder S₃] [f3 : Fintype S₃]
    [p1' : PartialOrder S₁'] [f1' : Fintype S₁']
    [p3' : PartialOrder S₃'] [f3' : Fintype S₃']
    (eS₁ : S₁ = S₁') (ep1 : HEq p1 p1')
    (eS₂ : S₂ = S₂') (ep2 : HEq p2 p2')
    (eS₃ : S₃ = S₃') (ep3 : HEq p3 p3')
    (F₁ : HA.Diagram R S₁) (F₂ : HA.Diagram R S₂) (F₂' : HA.Diagram R S₂')
    (F₃ : HA.Diagram R S₃) (F₁' : HA.Diagram R S₁') (F₃' : HA.Diagram R S₃')
    (eF₁ : HEq F₁ F₁') (eF₂ : HEq F₂ F₂') (eF₃ : HEq F₃ F₃')
    (φ : S₁ ≃o S₂) (ψ : S₂' ≃o S₃) (χ : S₁' ≃o S₃')
    (hχ : ∀ a a', HEq a a' → ∀ b, HEq (φ a) b → HEq (ψ b) (χ a'))
    (u : HA.DiagramHom F₁ (comapDiagram φ φ.strictMono F₂))
    (v : HA.DiagramHom F₂' (comapDiagram ψ ψ.strictMono F₃))
    (w : HA.DiagramHom F₁' (comapDiagram χ χ.strictMono F₃'))
    (hw : ∀ a b (hab : a ≤ b) a' b' (hab' : a' ≤ b') fa fb (hfab : fa ≤ fb),
      HEq a a' → HEq b b' → HEq (φ a) fa → HEq (φ b) fb →
      ∀ (m₁ : F₁.obj a b hab ⟶ F₂'.obj fa fb hfab), HEq m₁ (u.app a b hab) →
      HEq (m₁ ≫ v.app fa fb hfab) (w.app a' b' hab'))
    (g₁ : HA.totalDiagram F₁ ⟶ HA.totalDiagram F₂')
    (hg₁ : HEq g₁ (HA.totalMap u ≫ reindexTotal φ φ.strictMono F₂)) :
    HEq (g₁ ≫ (HA.totalMap v ≫ reindexTotal ψ ψ.strictMono F₃))
      (HA.totalMap w ≫ reindexTotal χ χ.strictMono F₃') := by
  subst eS₁ eS₂ eS₃
  obtain rfl := eq_of_heq ep1
  obtain rfl := eq_of_heq ep2
  obtain rfl := eq_of_heq ep3
  obtain rfl := Subsingleton.elim f1 f1'
  obtain rfl := Subsingleton.elim f2 f2'
  obtain rfl := Subsingleton.elim f3 f3'
  obtain rfl := eq_of_heq eF₁
  obtain rfl := eq_of_heq eF₂
  obtain rfl := eq_of_heq eF₃
  obtain rfl := eq_of_heq hg₁
  have efun : (fun s => ψ (φ s)) = ⇑χ := funext fun a => eq_of_heq (hχ a a HEq.rfl (φ a) HEq.rfl)
  have key : ∀ (η : S₁ → S₃) (hη : StrictMono η) (e : (fun s => ψ (φ s)) = η)
      (w' : HA.DiagramHom F₁ (comapDiagram η hη F₃)),
      (∀ a b h, HEq (u.app a b h ≫ v.app (φ a) (φ b) (φ.monotone h)) (w'.app a b h)) →
      (HA.totalMap u ≫ reindexTotal φ φ.strictMono F₂) ≫
        (HA.totalMap v ≫ reindexTotal ψ ψ.strictMono F₃) =
        HA.totalMap w' ≫ reindexTotal η hη F₃ := by
    intro η hη e w' hw'
    subst e
    exact totalMap_reindex_comp φ φ.strictMono ψ ψ.strictMono u v w' fun a b h => eq_of_heq (hw' a b h)
  exact heq_of_eq (key χ χ.strictMono efun w fun a b h =>
    hw a b h a b h (φ a) (φ b) (φ.monotone h) HEq.rfl HEq.rfl HEq.rfl HEq.rfl (u.app a b h) HEq.rfl)

private theorem relDiag_eq_of_heq
    {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
    {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
    [hF₁ : ∀ w, Finite (S₁.index w)]
    {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
    [hF₂ : ∀ w, Finite (S₂.index w)]
    (hS : HEq S₁ S₂)
    {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (haug : HEq aug₁ aug₂)
    {t₁ : FlowTriple (Generators.pullback f₁.toHom P)}
    {t₂ : FlowTriple (Generators.pullback f₂.toHom P)} (ht : HEq t₁ t₂)
    (c₁ : Coherent aug₁ t₁) (c₂ : Coherent aug₂ t₂) :
    HEq (relDiag c₁) (relDiag c₂) ∧ HEq (bdDiag c₁) (bdDiag c₂) := by
  subst ef
  obtain rfl := eq_of_heq hS
  obtain rfl := Subsingleton.elim hF₁ hF₂
  obtain rfl := eq_of_heq haug
  obtain rfl := eq_of_heq ht
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem obsDiag_eq_of_heq
    {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
    {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
    [hF₁ : ∀ w, Finite (S₁.index w)]
    {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
    [hF₂ : ∀ w, Finite (S₂.index w)]
    (hS : HEq S₁ S₂)
    {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (haug : HEq aug₁ aug₂)
    {t₁ : FlowTriple (Generators.pullback f₁.toHom P)}
    {t₂ : FlowTriple (Generators.pullback f₂.toHom P)} (ht : HEq t₁ t₂)
    (c₁ : ObsCoherent aug₁ t₁) (c₂ : ObsCoherent aug₂ t₂) :
    HEq (obsDiag c₁) (obsDiag c₂) := by
  subst ef
  obtain rfl := eq_of_heq hS
  obtain rfl := Subsingleton.elim hF₁ hF₂
  obtain rfl := eq_of_heq haug
  obtain rfl := eq_of_heq ht
  exact HEq.rfl

private theorem strata_eq_and_po
    {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
    {t₁ : FlowTriple (Generators.pullback f₁.toHom P)}
    {t₂ : FlowTriple (Generators.pullback f₂.toHom P)} (ht : HEq t₁ t₂) :
    (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁ =
      (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂ ∧
    HEq (inferInstance : PartialOrder ((ResolutionPullback.diagram E f₁.toHom).X.Strata t₁))
        (inferInstance : PartialOrder ((ResolutionPullback.diagram E f₂.toHom).X.Strata t₂)) := by
  subst ef
  obtain rfl := eq_of_heq ht
  exact ⟨rfl, HEq.rfl⟩

private theorem faceRelApp_comp_step {j : ℕ}
    (ρ : ResolutionChainData E A ω m R)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (h : Fin (k + 1) → Fin (j + 1)) (hh : StrictMono h)
    (ρ' : ResolutionChainData E A ω j R)
    (hf : ρ'.toSemiMap = faceSemiMap ρ.toSemiMap g hg)
    (hB : HEq ρ'.B (faceSubAtlasBundle ρ g hg).B)
    (hsub : HEq ρ'.subAtlasB (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas)
    (hidx : HEq ρ'.subAtlasB_index (faceSubAtlasBundle ρ g hg).subIndex)
    (hch : HEq ρ'.subAtlasB_chartHomeo (faceSubAtlasBundle ρ g hg).chartHomeo)
    (haug : HEq ρ'.augData (faceSubAtlasBundle ρ g hg).augData)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ'.toSemiMap h hh).toHom P))
    (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
    (ht : HEq t t')
    (t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (ht₁ : HEq (t.along (δHom h hh)) t₁)
    (a b : (ResolutionPullback.diagram E (faceSemiMap ρ'.toSemiMap h hh).toHom).X.Strata t) (hab : a ≤ b)
    (a' b' : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom).X.Strata t')
    (hab' : a' ≤ b')
    (fa fb : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t₁) (hfab : fa ≤ fb)
    (ha : HEq a a') (hb : HEq b b')
    (hfa : HEq (bundleKappa ρ' h hh t a) fa) (hfb : HEq (bundleKappa ρ' h hh t b) fb)
    (m₁ :
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
      relTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶
        relTerm (faceSubAtlasBundle ρ g hg).augData t₁ hfab)
    (hm₁ : HEq m₁ (faceRelApp ρ' h hh t a b hab)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).B_finite
        (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq (m₁ ≫ faceRelApp ρ g hg t₁ fa fb hfab)
      (faceRelApp ρ (g ∘ h) (hg.comp hh) t' a' b' hab') := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).B_finite
      (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subIndex
  letI : ∀ w, Finite (ρ'.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  -- Transport `bundleClosedIso ρ' h hh t hab` and `bundleClosedIso ρ (g ∘ h) t' hab'` to match `bundleClosedIso_comp`
  have hSubComp := faceSubAtlasBundle_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
  have hAugComp := faceSubAtlasBundle_augData_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
  have ef_comp : faceSemiMap ρ'.toSemiMap h hh = faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh) := by
    rw [hf]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh
  have hT_eq : t₁.along (δHom g hg) = t'.along (δHom (g ∘ h) (hg.comp hh)) := by
    have aux : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
        (t : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
        (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
        (ht : HEq t t')
        (t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
        (ht₁ : HEq (t.along (δHom h hh)) t₁),
        t₁.along (δHom g hg) = t'.along (δHom (g ∘ h) (hg.comp hh)) := by
      intro f₁ ef t t' ht t₁ ht₁
      subst ef; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq ht₁
      exact flowTriple_along_comp (δHom g hg) (δHom h hh) t
    exact aux hf t t' ht t₁ ht₁
  have hKa : HEq (bundleKappa ρ g hg t₁ fa) (bundleKappa ρ (g ∘ h) (hg.comp hh) t' a') := by
    have h1 := bundleKappa_comp ρ g hg h hh ρ' hf t a t' ht a' ha
    have aux : ∀ {u₁ u₂ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
        (eu : u₁ = u₂)
        {x₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₁}
        {x₂ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₂}
        (ex : HEq x₁ x₂),
        HEq (bundleKappa ρ g hg u₁ x₁) (bundleKappa ρ g hg u₂ x₂) := by
      intro u₁ u₂ eu x₁ x₂ ex; subst eu; obtain rfl := eq_of_heq ex; exact HEq.rfl
    exact (aux (eq_of_heq (ht₁.symm.trans (cast_heq _ _).symm))
      (hfa.symm.trans (cast_heq _ _).symm)).trans h1
  have hKb : HEq (bundleKappa ρ g hg t₁ fb) (bundleKappa ρ (g ∘ h) (hg.comp hh) t' b') := by
    have h1 := bundleKappa_comp ρ g hg h hh ρ' hf t b t' ht b' hb
    have aux : ∀ {u₁ u₂ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
        (eu : u₁ = u₂)
        {x₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₁}
        {x₂ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₂}
        (ex : HEq x₁ x₂),
        HEq (bundleKappa ρ g hg u₁ x₁) (bundleKappa ρ g hg u₂ x₂) := by
      intro u₁ u₂ eu x₁ x₂ ex; subst eu; obtain rfl := eq_of_heq ex; exact HEq.rfl
    exact (aux (eq_of_heq (ht₁.symm.trans (cast_heq _ _).symm))
      (hfb.symm.trans (cast_heq _ _).symm)).trans h1
  -- Extract transported `φ₁` and `φ₃` with the exact types needed for `bundleClosedIso_comp`
  have hφ₁_ex : ∃ φ₁ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab)
      (closedA (faceSubAtlasBundle ρ g hg).augData t₁ hfab),
      HEq φ₁ (bundleClosedIso ρ' h hh t hab).toAtlasMap := by
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
        {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        [hF₁ : ∀ w, Finite (S₁.index w)]
        {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
        {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
        {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
        {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
        {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
        {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
        (φ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab) (closedA aug₁ u₁ h₁)),
        ∃ ψ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab) (closedA aug₂ u₂ h₂), HEq ψ φ := by
      intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy φ
      subst ef; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy; exact ⟨φ, HEq.rfl⟩
    exact aux hf hsub haug ht₁ ((bundleKappa ρ' h hh t).monotone hab) hfab hfa hfb
      (bundleClosedIso ρ' h hh t hab).toAtlasMap
  obtain ⟨φ₁, hφ₁⟩ := hφ₁_ex
  have hφ₃_ex : ∃ φ₃ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab)
      (closedA ρ.augData (t₁.along (δHom g hg)) ((bundleKappa ρ g hg t₁).monotone hfab)),
      HEq φ₃ (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' hab').toAtlasMap := by
    have hSubC_CA : HEq (faceSubAtlasBundle ρ' h hh).subEq.toCornerAtlas
        (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.toCornerAtlas := by
      have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
          (S₁ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₁.toHom))
          (S₂ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₂.toHom)),
          HEq S₁ S₂ → HEq S₁.toCornerAtlas S₂.toCornerAtlas := by
        intro f₁ f₂ ef S₁ S₂ hS; subst ef; obtain rfl := eq_of_heq hS; exact HEq.rfl
      exact aux ef_comp _ _ hSubComp
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        [hF₁ : ∀ w, Finite (S₁.index w)]
        {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
        {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
        {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
        {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
        {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
        {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
        {v₁ v₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (hv : v₁ = v₂)
        {p₁ q₁ : ρ.pullbackDiagram.X.Strata v₁} (hp₁ : p₁ ≤ q₁)
        {p₂ q₂ : ρ.pullbackDiagram.X.Strata v₂} (hp₂ : p₂ ≤ q₂)
        (hp : HEq p₁ p₂) (hq : HEq q₁ q₂)
        (ψ : AtlasMap (closedA aug₂ u₂ h₂) (closedA ρ.augData v₂ hp₂)),
        ∃ φ : AtlasMap (closedA aug₁ u₁ h₁) (closedA ρ.augData v₁ hp₁), HEq φ ψ := by
      intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy
        v₁ v₂ hv p₁ q₁ hp₁ p₂ q₂ hp₂ hp hq ψ
      subst ef hv; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
      exact ⟨ψ, HEq.rfl⟩
    exact aux ef_comp hSubC_CA hAugComp ht hab hab' ha hb hT_eq
      ((bundleKappa ρ g hg t₁).monotone hfab) ((bundleKappa ρ (g ∘ h) (hg.comp hh) t').monotone hab')
      hKa hKb (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' hab').toAtlasMap
  obtain ⟨φ₃, hφ₃⟩ := hφ₃_ex
  have hcomp_map := bundleClosedIso_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
    t hab t' ht hab' ha hb ht₁ hfab hfa hfb φ₁ hφ₁ φ₃ hφ₃
  have hvt := ActRel.virtualTransport_comp φ₁ (bundleClosedIso ρ g hg t₁ hfab).toAtlasMap
    ((faceSubAtlasBundle ρ' h hh).augData.units t b)
    ((faceSubAtlasBundle ρ g hg).augData.units t₁ fb)
    (ρ.augData.units (t₁.along (δHom g hg)) (bundleKappa ρ g hg t₁ fb))
  rw [hcomp_map] at hvt
  -- Compare `m₁` with `shiftMap (virtualTransport φ₁)` and `faceRelApp` with `shiftMap (virtualTransport φ₃)`
  have hm₁_eq : m₁ =
      shiftMap (virtualTransport φ₁ R ((faceSubAtlasBundle ρ' h hh).augData.units t b)
        ((faceSubAtlasBundle ρ g hg).augData.units t₁ fb)) (a.codim : ℤ) ≫
      eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV (faceSubAtlasBundle ρ g hg).augData t₁ hfab))
        (show fa.codim = a.codim by
          have hc := bundleKappa_codim ρ' h hh t a
          have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
              {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
              {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
              (x₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁)
              (x₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂),
              HEq x₁ x₂ → x₁.codim = x₂.codim := by
            intro f₁ f₂ ef u₁ u₂ hu x₁ x₂ hx; subst ef; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx; rfl
          exact (aux hf ht₁ _ fa hfa).symm.trans hc).symm) := by
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
        {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        [hF₁ : ∀ w, Finite (S₁.index w)]
        {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
        {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
        {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
        {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
        {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
        {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
        (hc₁ : x₁.codim = a.codim) (hc₂ : x₂.codim = a.codim)
        (ψ₁ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab) (closedA aug₁ u₁ h₁))
        (ψ₂ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hab) (closedA aug₂ u₂ h₂))
        (hψ : HEq ψ₂ ψ₁)
        (m : relTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶ relTerm aug₂ u₂ h₂),
        HEq m (shiftMap (virtualTransport ψ₁ R ((faceSubAtlasBundle ρ' h hh).augData.units t b) (aug₁.units u₁ y₁)) (a.codim : ℤ) ≫
          eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV aug₁ u₁ h₁)) hc₁.symm)) →
        m = shiftMap (virtualTransport ψ₂ R ((faceSubAtlasBundle ρ' h hh).augData.units t b) (aug₂.units u₂ y₂)) (a.codim : ℤ) ≫
          eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV aug₂ u₂ h₂)) hc₂.symm) := by
      intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy hc₁ hc₂ ψ₁ ψ₂ hψ m hm
      subst ef; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hψ
      exact eq_of_heq hm
    exact aux hf hsub haug ht₁ ((bundleKappa ρ' h hh t).monotone hab) hfab hfa hfb
      (bundleKappa_codim ρ' h hh t a) _ (bundleClosedIso ρ' h hh t hab).toAtlasMap φ₁ hφ₁ m₁ hm₁
  rw [hm₁_eq]
  have hcomp_shift :
      (shiftMap (virtualTransport φ₁ R ((faceSubAtlasBundle ρ' h hh).augData.units t b)
          ((faceSubAtlasBundle ρ g hg).augData.units t₁ fb)) (a.codim : ℤ) ≫
        eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV (faceSubAtlasBundle ρ g hg).augData t₁ hfab))
          (show fa.codim = a.codim by
            have hc := bundleKappa_codim ρ' h hh t a
            have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
                {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
                {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
                (x₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁)
                (x₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂),
                HEq x₁ x₂ → x₁.codim = x₂.codim := by
              intro f₁ f₂ ef u₁ u₂ hu x₁ x₂ hx; subst ef; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx; rfl
            exact (aux hf ht₁ _ fa hfa).symm.trans hc).symm)) ≫
      faceRelApp ρ g hg t₁ fa fb hfab =
      shiftMap (virtualTransport φ₃ R ((faceSubAtlasBundle ρ' h hh).augData.units t b)
        (ρ.augData.units (t₁.along (δHom g hg)) (bundleKappa ρ g hg t₁ fb))) (a.codim : ℤ) ≫
      eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ)
        (relV ρ.augData (t₁.along (δHom g hg)) ((bundleKappa ρ g hg t₁).monotone hfab)))
        (show (bundleKappa ρ g hg t₁ fa).codim = a.codim by
          rw [bundleKappa_codim]
          have hc := bundleKappa_codim ρ' h hh t a
          have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
              {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
              {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
              (x₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁)
              (x₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂),
              HEq x₁ x₂ → x₁.codim = x₂.codim := by
            intro f₁ f₂ ef u₁ u₂ hu x₁ x₂ hx; subst ef; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx; rfl
          exact (aux hf ht₁ _ fa hfa).symm.trans hc).symm) := by
    unfold faceRelApp
    have key : ∀ {C₁ C₂ C₃ : HA.ComplexOf R} (p : C₁ ⟶ C₂) (q : C₂ ⟶ C₃)
        {n₁ n₂ n₃ : ℕ} (h12 : n₂ = n₁) (h23 : n₃ = n₂) (h13 : n₃ = n₁),
        (shiftMap p (n₁ : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) C₂) h12.symm)) ≫
          (shiftMap q (n₂ : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) C₃) h23.symm)) =
        shiftMap (p ≫ q) (n₁ : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) C₃) h13.symm) := by
      intro C₁ C₂ C₃ p q n₁ n₂ n₃ h12 h23 h13
      subst h12 h23
      simp [shiftMap_comp]
    rw [key _ _ _ (bundleKappa_codim ρ g hg t₁ fa) _, hvt]
  rw [hcomp_shift]
  -- Finally identify `shiftMap (virtualTransport φ₃)` with `faceRelApp ρ (g ∘ h) t' a' b' hab'`
  have hSubC_CA : HEq (faceSubAtlasBundle ρ' h hh).subEq.toCornerAtlas
      (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.toCornerAtlas := by
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        (S₁ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₁.toHom))
        (S₂ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₂.toHom)),
        HEq S₁ S₂ → HEq S₁.toCornerAtlas S₂.toCornerAtlas := by
      intro f₁ f₂ ef S₁ S₂ hS; subst ef; obtain rfl := eq_of_heq hS; exact HEq.rfl
    exact aux ef_comp _ _ hSubComp
  have hfin : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
      {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
      [hF₁ : ∀ w, Finite (S₁.index w)]
      {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
      [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
      {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
      {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
      {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
      {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
      {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
      (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
      {v₁ v₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (hv : v₁ = v₂)
      {p₁ q₁ : ρ.pullbackDiagram.X.Strata v₁} (hp₁ : p₁ ≤ q₁)
      {p₂ q₂ : ρ.pullbackDiagram.X.Strata v₂} (hp₂ : p₂ ≤ q₂)
      (hp : HEq p₁ p₂) (hq : HEq q₁ q₂)
      (hc₁ : p₁.codim = x₁.codim) (hc₂ : p₂.codim = x₂.codim)
      (ψ₁ : AtlasMap (closedA aug₁ u₁ h₁) (closedA ρ.augData v₁ hp₁))
      (ψ₂ : AtlasMap (closedA aug₂ u₂ h₂) (closedA ρ.augData v₂ hp₂)),
      HEq ψ₁ ψ₂ →
      HEq (shiftMap (virtualTransport ψ₁ R (aug₁.units u₁ y₁) (ρ.augData.units v₁ q₁)) (x₁.codim : ℤ) ≫
            eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV ρ.augData v₁ hp₁)) hc₁.symm))
          (shiftMap (virtualTransport ψ₂ R (aug₂.units u₂ y₂) (ρ.augData.units v₂ q₂)) (x₂.codim : ℤ) ≫
            eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV ρ.augData v₂ hp₂)) hc₂.symm)) := by
    intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy
      v₁ v₂ hv p₁ q₁ hp₁ p₂ q₂ hp₂ hp hq hc₁ hc₂ ψ₁ ψ₂ hψ
    subst ef hv; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
    obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hψ; exact HEq.rfl
  exact hfin ef_comp hSubC_CA hAugComp ht hab hab' ha hb hT_eq
    ((bundleKappa ρ g hg t₁).monotone hfab) ((bundleKappa ρ (g ∘ h) (hg.comp hh) t').monotone hab')
    hKa hKb _ (bundleKappa_codim ρ (g ∘ h) (hg.comp hh) t' a') φ₃
    (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' hab').toAtlasMap hφ₃

/-- Strict composition of `faceRelIso`, `faceBdIso`, and `faceObsIso` along `g ∘ h`. -/
theorem faceIsos_comp {j : ℕ}
    (ρ : ResolutionChainData E A ω m R)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (h : Fin (k + 1) → Fin (j + 1)) (hh : StrictMono h)
    (ρ' : ResolutionChainData E A ω j R)
    (hf : ρ'.toSemiMap = faceSemiMap ρ.toSemiMap g hg)
    (hB : HEq ρ'.B (faceSubAtlasBundle ρ g hg).B)
    (hsub : HEq ρ'.subAtlasB (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas)
    (hidx : HEq ρ'.subAtlasB_index (faceSubAtlasBundle ρ g hg).subIndex)
    (hch : HEq ρ'.subAtlasB_chartHomeo (faceSubAtlasBundle ρ g hg).chartHomeo)
    (haug : HEq ρ'.augData (faceSubAtlasBundle ρ g hg).augData)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ'.toSemiMap h hh).toHom P))
    (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
    (ht : HEq t t')
    (t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (ht₁ : HEq (t.along (δHom h hh)) t₁) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).B_finite
        (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subIndex
    letI : ∀ w, Finite (ρ'.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    (∀ (f₁ : augRel (AugmentedCoherence.coherent (faceSubAtlasBundle ρ' h hh).augData t) ⟶
          augRel (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t₁)),
        HEq f₁ (faceRelIso ρ' h hh t).hom →
        HEq (f₁ ≫ (faceRelIso ρ g hg t₁).hom) (faceRelIso ρ (g ∘ h) (hg.comp hh) t').hom) ∧
    (∀ (f₁ : augBd (AugmentedCoherence.coherent (faceSubAtlasBundle ρ' h hh).augData t) ⟶
          augBd (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t₁)),
        HEq f₁ (faceBdIso ρ' h hh t).hom →
        HEq (f₁ ≫ (faceBdIso ρ g hg t₁).hom) (faceBdIso ρ (g ∘ h) (hg.comp hh) t').hom) ∧
    (∀ (f₁ : augObs (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ' h hh).augData t) ⟶
          augObs (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t₁)),
        HEq f₁ (faceObsIso ρ' h hh t).hom →
        HEq (f₁ ≫ (faceObsIso ρ g hg t₁).hom) (faceObsIso ρ (g ∘ h) (hg.comp hh) t').hom) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).B_finite
      (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subIndex
  letI : ∀ w, Finite (ρ'.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hSubComp := faceSubAtlasBundle_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
  have hAugComp := faceSubAtlasBundle_augData_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
  have ef_comp : faceSemiMap ρ'.toSemiMap h hh = faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh) := by
    rw [hf]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh
  have hSubC_CA : HEq (faceSubAtlasBundle ρ' h hh).subEq.toCornerAtlas
      (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.toCornerAtlas := by
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        (S₁ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₁.toHom))
        (S₂ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₂.toHom)),
        HEq S₁ S₂ → HEq S₁.toCornerAtlas S₂.toCornerAtlas := by
      intro f₁ f₂ ef S₁ S₂ hS; subst ef; obtain rfl := eq_of_heq hS; exact HEq.rfl
    exact aux ef_comp _ _ hSubComp
  have hT_eq : t₁.along (δHom g hg) = t'.along (δHom (g ∘ h) (hg.comp hh)) := by
    have aux : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
        (t : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
        (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
        (ht : HEq t t')
        (t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
        (ht₁ : HEq (t.along (δHom h hh)) t₁),
        t₁.along (δHom g hg) = t'.along (δHom (g ∘ h) (hg.comp hh)) := by
      intro f₁ ef t t' ht t₁ ht₁
      subst ef; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq ht₁
      exact flowTriple_along_comp (δHom g hg) (δHom h hh) t
    exact aux hf t t' ht t₁ ht₁
  have hS1 := strata_eq_and_po ef_comp ht
  have hS2 := strata_eq_and_po hf ht₁
  have hS3 : ρ.pullbackDiagram.X.Strata (t₁.along (δHom g hg)) =
      ρ.pullbackDiagram.X.Strata (t'.along (δHom (g ∘ h) (hg.comp hh))) ∧
      HEq (inferInstance : PartialOrder (ρ.pullbackDiagram.X.Strata (t₁.along (δHom g hg))))
          (inferInstance : PartialOrder (ρ.pullbackDiagram.X.Strata (t'.along (δHom (g ∘ h) (hg.comp hh))))) := by
    rw [hT_eq]; exact ⟨rfl, HEq.rfl⟩
  have hχ : ∀ a a', HEq a a' → ∀ b, HEq (bundleKappa ρ' h hh t a) b →
      HEq (bundleKappa ρ g hg t₁ b) (bundleKappa ρ (g ∘ h) (hg.comp hh) t' a') := by
    intro a a' ha b hb
    have h1 := bundleKappa_comp ρ g hg h hh ρ' hf t a t' ht a' ha
    have aux : ∀ {u₁ u₂ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
        (eu : u₁ = u₂)
        {x₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₁}
        {x₂ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₂}
        (ex : HEq x₁ x₂),
        HEq (bundleKappa ρ g hg u₁ x₁) (bundleKappa ρ g hg u₂ x₂) := by
      intro u₁ u₂ eu x₁ x₂ ex; subst eu; obtain rfl := eq_of_heq ex; exact HEq.rfl
    exact (aux (eq_of_heq (ht₁.symm.trans (cast_heq _ _).symm))
      (hb.symm.trans (cast_heq _ _).symm)).trans h1
  have hD1 := relDiag_eq_of_heq ef_comp hSubC_CA hAugComp ht
    (AugmentedCoherence.coherent (faceSubAtlasBundle ρ' h hh).augData t)
    (AugmentedCoherence.coherent (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).augData t')
  have hD2 := relDiag_eq_of_heq hf hsub haug ht₁
    (ρ'.augCoh (t.along (δHom h hh)))
    (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t₁)
  have hD3 : HEq (relDiag (ρ.augCoh (t₁.along (δHom g hg))))
      (relDiag (ρ.augCoh (t'.along (δHom (g ∘ h) (hg.comp hh))))) ∧
      HEq (bdDiag (ρ.augCoh (t₁.along (δHom g hg))))
      (bdDiag (ρ.augCoh (t'.along (δHom (g ∘ h) (hg.comp hh))))) := by
    revert hT_eq
    generalize t'.along (δHom (g ∘ h) (hg.comp hh)) = T₂
    intro hT; subst hT; exact ⟨HEq.rfl, HEq.rfl⟩
  have hO1 := obsDiag_eq_of_heq ef_comp hSubC_CA hAugComp ht
    (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ' h hh).augData t)
    (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).augData t')
  have hO2 := obsDiag_eq_of_heq hf hsub haug ht₁
    (ρ'.augObsCoh (t.along (δHom h hh)))
    (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t₁)
  have hO3 : HEq (obsDiag (ρ.augObsCoh (t₁.along (δHom g hg))))
      (obsDiag (ρ.augObsCoh (t'.along (δHom (g ∘ h) (hg.comp hh))))) := by
    revert hT_eq
    generalize t'.along (δHom (g ∘ h) (hg.comp hh)) = T₂
    intro hT; subst hT; exact HEq.rfl
  refine ⟨fun f₁ hf₁ => ?_, fun f₁ hf₁ => ?_, fun f₁ hf₁ => ?_⟩
  · -- 1. `faceRelIso` composition
    exact totalMap_reindex_heq_comp hS1.1 hS1.2 hS2.1 hS2.2 hS3.1 hS3.2
      _ _ _ _ _ _ hD1.1 hD2.1 hD3.1
      (bundleKappa ρ' h hh t) (bundleKappa ρ g hg t₁) (bundleKappa ρ (g ∘ h) (hg.comp hh) t') hχ
      ⟨fun a b hab => faceRelApp ρ' h hh t a b hab, fun h' i' l' r' => faceRelApp_natural ρ' h hh t _ _ _ _ h' i' l' r'⟩
      ⟨fun a b hab => faceRelApp ρ g hg t₁ a b hab, fun h' i' l' r' => faceRelApp_natural ρ g hg t₁ _ _ _ _ h' i' l' r'⟩
      ⟨fun a b hab => faceRelApp ρ (g ∘ h) (hg.comp hh) t' a b hab,
        fun h' i' l' r' => faceRelApp_natural ρ (g ∘ h) (hg.comp hh) t' _ _ _ _ h' i' l' r'⟩
      (fun a b hab a' b' hab' fa fb hfab ha hb hfa hfb m₁ hm₁ =>
        faceRelApp_comp_step ρ g hg h hh ρ' hf hB hsub hidx hch haug t t' ht t₁ ht₁
          a b hab a' b' hab' fa fb hfab ha hb hfa hfb m₁ hm₁)
      f₁ hf₁
  · -- 2. `faceBdIso` composition (via `faceBdApp_square` + `bdArrowApp_mono` + `faceRelApp_comp_step`)
    refine totalMap_reindex_heq_comp hS1.1 hS1.2 hS2.1 hS2.2 hS3.1 hS3.2
      _ _ _ _ _ _ hD1.2 hD2.2 hD3.2
      (bundleKappa ρ' h hh t) (bundleKappa ρ g hg t₁) (bundleKappa ρ (g ∘ h) (hg.comp hh) t') hχ
      ⟨fun a b hab => faceBdApp ρ' h hh t a b hab, fun h' i' l' r' => faceBdApp_natural ρ' h hh t _ _ _ _ h' i' l' r'⟩
      ⟨fun a b hab => faceBdApp ρ g hg t₁ a b hab, fun h' i' l' r' => faceBdApp_natural ρ g hg t₁ _ _ _ _ h' i' l' r'⟩
      ⟨fun a b hab => faceBdApp ρ (g ∘ h) (hg.comp hh) t' a b hab,
        fun h' i' l' r' => faceBdApp_natural ρ (g ∘ h) (hg.comp hh) t' _ _ _ _ h' i' l' r'⟩
      (fun a b hab a' b' hab' fa fb hfab ha hb hfa hfb m₁ hm₁ => ?_)
      f₁ hf₁
    have hrel_step : ∃ r₁ : relTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶
        relTerm (faceSubAtlasBundle ρ g hg).augData t₁ hfab,
        HEq r₁ (faceRelApp ρ' h hh t a b hab) ∧
        m₁ ≫ bdArrowApp (faceSubAtlasBundle ρ g hg).augData t₁ hfab =
          bdArrowApp (faceSubAtlasBundle ρ' h hh).augData t hab ≫ r₁ := by
      have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
          {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
          [hF₁ : ∀ w, Finite (S₁.index w)]
          {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
          [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
          {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
          {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
          {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
          {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
          {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
          (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
          (b₁ : bdTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶ bdTerm aug₁ u₁ h₁)
          (r₁ : relTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶ relTerm aug₁ u₁ h₁)
          (hsq : b₁ ≫ bdArrowApp aug₁ u₁ h₁ = bdArrowApp (faceSubAtlasBundle ρ' h hh).augData t hab ≫ r₁)
          (m : bdTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶ bdTerm aug₂ u₂ h₂)
          (hm : HEq m b₁),
          ∃ r₂ : relTerm (faceSubAtlasBundle ρ' h hh).augData t hab ⟶ relTerm aug₂ u₂ h₂,
            HEq r₂ r₁ ∧ m ≫ bdArrowApp aug₂ u₂ h₂ = bdArrowApp (faceSubAtlasBundle ρ' h hh).augData t hab ≫ r₂ := by
        intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy b₁ r₁ hsq m hm
        subst ef; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
        obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
        obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hm
        exact ⟨r₁, HEq.rfl, hsq⟩
      exact aux hf hsub haug ht₁ ((bundleKappa ρ' h hh t).monotone hab) hfab hfa hfb
        (faceBdApp ρ' h hh t a b hab) (faceRelApp ρ' h hh t a b hab)
        (faceBdApp_square ρ' h hh t a b hab) m₁ hm₁
    obtain ⟨r₁, hr₁, hsq1⟩ := hrel_step
    have hrel_comp := faceRelApp_comp_step ρ g hg h hh ρ' hf hB hsub hidx hch haug
      t t' ht t₁ ht₁ a b hab a' b' hab' fa fb hfab ha hb hfa hfb r₁ hr₁
    have hKa := hχ a a' ha fa hfa
    have hKb := hχ b b' hb fb hfb
    have hfinal : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        [hF₁ : ∀ w, Finite (S₁.index w)]
        {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
        {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
        {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
        {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
        {x₁ y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁} (h₁ : x₁ ≤ y₁)
        {x₂ y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (h₂ : x₂ ≤ y₂)
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂)
        {v₁ v₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (hv : v₁ = v₂)
        {p₁ q₁ : ρ.pullbackDiagram.X.Strata v₁} (hp₁ : p₁ ≤ q₁)
        {p₂ q₂ : ρ.pullbackDiagram.X.Strata v₂} (hp₂ : p₂ ≤ q₂)
        (hp : HEq p₁ p₂) (hq : HEq q₁ q₂)
        (b₁ : bdTerm aug₁ u₁ h₁ ⟶ bdTerm ρ.augData v₁ hp₁)
        (b₂ : bdTerm aug₂ u₂ h₂ ⟶ bdTerm ρ.augData v₂ hp₂)
        (rr₁ : relTerm aug₁ u₁ h₁ ⟶ relTerm ρ.augData v₁ hp₁)
        (rr₂ : relTerm aug₂ u₂ h₂ ⟶ relTerm ρ.augData v₂ hp₂),
        HEq rr₁ rr₂ →
        b₁ ≫ bdArrowApp ρ.augData v₁ hp₁ = bdArrowApp aug₁ u₁ h₁ ≫ rr₁ →
        b₂ ≫ bdArrowApp ρ.augData v₂ hp₂ = bdArrowApp aug₂ u₂ h₂ ≫ rr₂ →
        HEq b₁ b₂ := by
      intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu x₁ y₁ h₁ x₂ y₂ h₂ hx hy
        v₁ v₂ hv p₁ q₁ hp₁ p₂ q₂ hp₂ hp hq b₁ b₂ rr₁ rr₂ hrr hs1 hs2
      subst ef hv; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hx
      obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
      obtain rfl := eq_of_heq hrr
      haveI := AugAction.bdArrowApp_mono ρ.augData v₁ hp₁
      exact heq_of_eq ((cancel_mono (bdArrowApp ρ.augData v₁ hp₁)).1 (hs1.trans hs2.symm))
    exact hfinal ef_comp hSubC_CA hAugComp ht hab hab' ha hb hT_eq
      ((bundleKappa ρ g hg t₁).monotone hfab) ((bundleKappa ρ (g ∘ h) (hg.comp hh) t').monotone hab')
      hKa hKb (m₁ ≫ faceBdApp ρ g hg t₁ fa fb hfab) (faceBdApp ρ (g ∘ h) (hg.comp hh) t' a' b' hab')
      (r₁ ≫ faceRelApp ρ g hg t₁ fa fb hfab) (faceRelApp ρ (g ∘ h) (hg.comp hh) t' a' b' hab')
      hrel_comp
      (by rw [Category.assoc, faceBdApp_square, ← Category.assoc, hsq1, Category.assoc])
      (faceBdApp_square ρ (g ∘ h) (hg.comp hh) t' a' b' hab')
  · -- 3. `faceObsIso` composition (via `faceObsApp_isAdded` + `IsAdded.comp` + `isAdded_unique_eq`)
    refine totalMap_reindex_heq_comp hS1.1 hS1.2 hS2.1 hS2.2 hS3.1 hS3.2
      _ _ _ _ _ _ hO1 hO2 hO3
      (bundleKappa ρ' h hh t) (bundleKappa ρ g hg t₁) (bundleKappa ρ (g ∘ h) (hg.comp hh) t') hχ
      ⟨fun _ b _ => faceObsApp ρ' h hh t b, fun _ _ _ r => faceObsApp_natural ρ' h hh t r⟩
      ⟨fun _ b _ => faceObsApp ρ g hg t₁ b, fun _ _ _ r => faceObsApp_natural ρ g hg t₁ r⟩
      ⟨fun _ b _ => faceObsApp ρ (g ∘ h) (hg.comp hh) t' b,
        fun _ _ _ r => faceObsApp_natural ρ (g ∘ h) (hg.comp hh) t' r⟩
      (fun a b hab a' b' hab' fa fb hfab ha hb hfa hfb m₁ hm₁ => ?_)
      f₁ hf₁
    have hKb := hχ b b' hb fb hfb
    have hφ₁_ex : ∃ φ₁ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b))
        (closedA (faceSubAtlasBundle ρ g hg).augData t₁ (le_refl fb)),
        HEq φ₁ (bundleClosedIso ρ' h hh t (le_refl b)).toAtlasMap ∧
        m₁ = vectorTransport (φ₁.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R := by
      have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
          {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
          [hF₁ : ∀ w, Finite (S₁.index w)]
          {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
          [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
          {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
          {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
          {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
          {y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁}
          {y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (hy : HEq y₁ y₂)
          (φ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b))
            (closedA aug₁ u₁ (le_refl y₁)))
          (m : vectorMinus R ((faceSubAtlasBundle ρ' h hh).subEq.atlas t b).atlas.lab Finset.univ ⟶
            vectorMinus R (S₂.atlas u₂ y₂).atlas.lab Finset.univ),
          HEq m (vectorTransport (φ.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R) →
          ∃ ψ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b))
            (closedA aug₂ u₂ (le_refl y₂)),
            HEq ψ φ ∧ m = vectorTransport (ψ.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R := by
        intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu y₁ y₂ hy φ m hm
        subst ef; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
        obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hy
        exact ⟨φ, HEq.rfl, eq_of_heq hm⟩
      exact aux hf hsub haug ht₁ hfb (bundleClosedIso ρ' h hh t (le_refl b)).toAtlasMap m₁ hm₁
    obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₁_ex
    have hφ₃_ex : ∃ φ₃ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b))
        (closedA ρ.augData (t₁.along (δHom g hg)) (le_refl (bundleKappa ρ g hg t₁ fb))),
        HEq φ₃ (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' (le_refl b')).toAtlasMap := by
      have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
          {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
          [hF₁ : ∀ w, Finite (S₁.index w)]
          {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
          [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
          {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
          {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
          {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
          {y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁}
          {y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (hy : HEq y₁ y₂)
          {v₁ v₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (hv : v₁ = v₂)
          {q₁ : ρ.pullbackDiagram.X.Strata v₁} {q₂ : ρ.pullbackDiagram.X.Strata v₂} (hq : HEq q₁ q₂)
          (ψ : AtlasMap (closedA aug₂ u₂ (le_refl y₂)) (closedA ρ.augData v₂ (le_refl q₂))),
          ∃ φ : AtlasMap (closedA aug₁ u₁ (le_refl y₁)) (closedA ρ.augData v₁ (le_refl q₁)), HEq φ ψ := by
        intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu y₁ y₂ hy v₁ v₂ hv q₁ q₂ hq ψ
        subst ef hv; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
        obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hy
        obtain rfl := eq_of_heq hq; exact ⟨ψ, HEq.rfl⟩
      exact aux ef_comp hSubC_CA hAugComp ht hb hT_eq hKb
        (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' (le_refl b')).toAtlasMap
    obtain ⟨φ₃, hφ₃⟩ := hφ₃_ex
    have hcomp_map := bundleClosedIso_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
      t (le_refl b) t' ht (le_refl b') hb hb ht₁ (le_refl fb) hfb hfb φ₁ hφ₁ φ₃ hφ₃
    have hobs1 : ∀ c v, HEq (φ₁.obs c v) v := by
      have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
          {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
          [hF₁ : ∀ w, Finite (S₁.index w)]
          {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
          [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
          {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
          {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
          {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
          {y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁}
          {y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (hy : HEq y₁ y₂)
          (ψ₁ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b)) (closedA aug₁ u₁ (le_refl y₁)))
          (ψ₂ : AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t (le_refl b)) (closedA aug₂ u₂ (le_refl y₂))),
          HEq ψ₂ ψ₁ → (∀ c v, HEq (ψ₁.obs c v) v) → (∀ c v, HEq (ψ₂.obs c v) v) := by
        intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu y₁ y₂ hy ψ₁ ψ₂ hψ ho
        subst ef; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
        obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hy
        obtain rfl := eq_of_heq hψ; exact ho
      exact aux hf hsub haug ht₁ hfb (bundleClosedIso ρ' h hh t (le_refl b)).toAtlasMap φ₁ hφ₁
        (bundleClosedIso_props ρ' h hh t (le_refl b)).2.2.2.1
    have hobs3 : ∀ c v, HEq (φ₃.obs c v) v := fun c v => by
      rw [← hcomp_map]
      exact ((bundleClosedIso_props ρ g hg t₁ (le_refl fb)).2.2.2.1 (φ₁.idx c) (φ₁.obs c v)).trans
        (hobs1 c v)
    have hadd1 := ActObs.isAdded_vt R ((faceSubAtlasBundle ρ g hg).augData.seedAt t₁ fb)
      φ₁.toLabelIso hobs1
    have hadd2 := faceObsApp_isAdded ρ g hg t₁ fb
    have hadd3 := ActObs.isAdded_vt R (ρ.augData.seedAt (t₁.along (δHom g hg)) (bundleKappa ρ g hg t₁ fb))
      φ₃.toLabelIso hobs3
    have hcomp_add := FaceObs.IsAdded.comp R (bundleClosedIso ρ g hg t₁ (le_refl fb)).idx.injective
      (fun c => (bundleClosedIso_label_seed ρ g hg t₁ (le_refl fb) c).1)
      (fun c => (bundleClosedIso_label_seed ρ g hg t₁ (le_refl fb) c).2)
      hadd1 hadd2
    have heq_vt : vectorTransport (φ₁.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R ≫
        faceObsApp ρ g hg t₁ fb =
      vectorTransport (φ₃.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R :=
      ActObs.isAdded_unique_eq R (by rw [← hcomp_map]; rfl) hcomp_add hadd3
    rw [heq_vt]
    have hfin_obs : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        [hF₁ : ∀ w, Finite (S₁.index w)]
        {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        [hF₂ : ∀ w, Finite (S₂.index w)] (hS : HEq S₁ S₂)
        {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (hA : HEq aug₁ aug₂)
        {u₁ : FlowTriple (Generators.pullback f₁.toHom P)}
        {u₂ : FlowTriple (Generators.pullback f₂.toHom P)} (hu : HEq u₁ u₂)
        {y₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata u₁}
        {y₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata u₂} (hy : HEq y₁ y₂)
        {v₁ v₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (hv : v₁ = v₂)
        {q₁ : ρ.pullbackDiagram.X.Strata v₁} {q₂ : ρ.pullbackDiagram.X.Strata v₂} (hq : HEq q₁ q₂)
        (ψ₁ : AtlasMap (closedA aug₁ u₁ (le_refl y₁)) (closedA ρ.augData v₁ (le_refl q₁)))
        (ψ₂ : AtlasMap (closedA aug₂ u₂ (le_refl y₂)) (closedA ρ.augData v₂ (le_refl q₂))),
        HEq ψ₁ ψ₂ →
        HEq (vectorTransport (ψ₁.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R)
            (vectorTransport (ψ₂.toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)) R) := by
      intro f₁ f₂ ef S₁ hF₁ S₂ hF₂ hS aug₁ aug₂ hA u₁ u₂ hu y₁ y₂ hy v₁ v₂ hv q₁ q₂ hq ψ₁ ψ₂ hψ
      subst ef hv; obtain rfl := eq_of_heq hS; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hy
      obtain rfl := eq_of_heq hq; obtain rfl := eq_of_heq hψ; exact HEq.rfl
    exact hfin_obs ef_comp hSubC_CA hAugComp ht hb hT_eq hKb φ₃
      (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' (le_refl b')).toAtlasMap hφ₃

end RelBdObsIsos

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
