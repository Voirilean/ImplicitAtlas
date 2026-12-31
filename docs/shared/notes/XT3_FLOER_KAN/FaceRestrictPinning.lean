import ImplicitAtlas.Impl.Full.FA.ResolutionKan.FaceRestrict.Modules
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Extend
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActRel.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Assembly

/-!
Pinning compatibilities (part 1) for the canonical face restriction of `ResolutionData`:
1. `bundleKappa` and `bundleClosedIso` commute with `faceStratum`, `prodStratum`, `faceIdx`,
   `prodIdx`, `ident.face`, and `ident.prod`.
2. `faceRelIso` and `faceObsIso` intertwine `sStar` (7.3.10).
3. `faceRelIso` and `faceBdIso` intertwine `faceMap` and `facePush` (7.3.7).
4. `faceObsIso` intertwines `obsFace` and `obsProd` (Def. 7.3.3).
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 800000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory MonoidalCategory TopologicalSpace FlowFactors
open scoped Classical TensorProduct DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]

/-! ### Section 1: `bundleKappa` and `bundleClosedIso` on faces and products -/

section FaceProdStrata

theorem bundleKappa_faceStratum (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U)
    (s : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U) :
    bundleKappa ρ g hg T (faceStratum
        (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d s) =
      faceStratum ρ.pullbackDiagram.X (d.along (δHom g hg)) (bundleKappa ρ g hg U s) := by
  have key : ∀ {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
        (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
      (eD : rawDiag ρ g hg = D₂) (s : D₂.X.Strata U),
      (strataOrderIsoOfEq eD T |>.trans (kappa ρ.pullbackDiagram (δHom g hg) T))
        (faceStratum D₂.X d s) =
      faceStratum ρ.pullbackDiagram.X (d.along (δHom g hg))
        ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) s) := by
    intro D₂ eD s'
    subst eD
    exact kappa_faceStratum (E := ρ.pullbackDiagram) (δHom g hg) d s'
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) s

theorem bundleKappa_prodStratum (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U V : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : ProdDatum T U V)
    (sU : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U)
    (sV : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata V) :
    bundleKappa ρ g hg T (prodStratum
        (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d sU sV) =
      prodStratum ρ.pullbackDiagram.X (d.along (δHom g hg))
        (bundleKappa ρ g hg U sU) (bundleKappa ρ g hg V sV) := by
  have key : ∀ {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
        (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
      (eD : rawDiag ρ g hg = D₂) (sU : D₂.X.Strata U) (sV : D₂.X.Strata V),
      (strataOrderIsoOfEq eD T |>.trans (kappa ρ.pullbackDiagram (δHom g hg) T))
        (prodStratum D₂.X d sU sV) =
      prodStratum ρ.pullbackDiagram.X (d.along (δHom g hg))
        ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) sU)
        ((strataOrderIsoOfEq eD V |>.trans (kappa ρ.pullbackDiagram (δHom g hg) V)) sV) := by
    intro D₂ eD sU' sV'
    subst eD
    exact kappa_prodStratum (E := ρ.pullbackDiagram) (δHom g hg) d sU' sV'
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) sU sV

theorem bundleClosedIso_toLabelIso_indep (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    (bundleClosedIso ρ g hg t h).toAtlasMap.toLabelIso =
      (bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hp1 := bundleClosedIso_props ρ g hg t h
  have hp2 := bundleClosedIso_props ρ g hg t (le_refl u)
  generalize (bundleClosedIso ρ g hg t h).toAtlasMap.toLabelIso = a at hp1 ⊢
  generalize (bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso = b at hp2 ⊢
  obtain ⟨i1, g1, o1, oa1⟩ := a
  obtain ⟨i2, g2, o2, oa2⟩ := b
  have ei : i1 = i2 := Equiv.ext fun x =>
    cornerIndex_ext _ _ ((hp1.1 x).trans (hp2.1 x).symm) ((hp1.2.1 x).trans (hp2.2.1 x).symm)
  subst ei
  have eg : g1 = g2 := funext fun x => MulEquiv.ext fun y =>
    eq_of_heq ((hp1.2.2.1 x y).trans (hp2.2.2.1 x y).symm)
  subst eg
  have eo : o1 = o2 := funext fun x => ContinuousLinearEquiv.ext <| funext fun v =>
    eq_of_heq ((hp1.2.2.2.1 x v).trans (hp2.2.2.2.1 x v).symm)
  subst eo
  rfl

theorem bundleClosedIso_idx_face (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U)
    {a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U}
    (hab : a ≤ b)
    (c : cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
      (faceSubAtlasBundle ρ g hg).subEq.index U b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq ((bundleClosedIso ρ g hg T
          (faceStratum_mono (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d hab)).idx
          (faceIdx (faceSubAtlasBundle ρ g hg).subEq.index d b c))
        (faceIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U b)
          ((bundleClosedIso ρ g hg U hab).idx c)) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hfs := bundleKappa_faceStratum ρ g hg d b
  have hpT := bundleClosedIso_props ρ g hg T (faceStratum_mono _ d hab)
  have hpU := bundleClosedIso_props ρ g hg U hab
  have hslot : ((bundleClosedIso ρ g hg T (faceStratum_mono _ d hab)).idx
        (faceIdx (faceSubAtlasBundle ρ g hg).subEq.index d b c)).1.1 =
      (faceIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U b)
        ((bundleClosedIso ρ g hg U hab).idx c)).1.1 := by
    rw [hpT.1]
    change toSlot (δHom g hg) (c.1.1.ofFace d) =
      ((bundleClosedIso ρ g hg U hab).idx c).1.1.ofFace (d.along (δHom g hg))
    rw [hpU.1]
    exact toSlot_ofFace (δHom g hg) d c.1.1
  have hsnd : HEq ((bundleClosedIso ρ g hg T (faceStratum_mono _ d hab)).idx
        (faceIdx (faceSubAtlasBundle ρ g hg).subEq.index d b c)).2
      (faceIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U b)
        ((bundleClosedIso ρ g hg U hab).idx c)).2 := by
    refine (hpT.2.1 _).trans ?_
    have hc1 : HEq (faceIdx (faceSubAtlasBundle ρ g hg).subEq.index d b c).2 c.2 := cast_heq _ _
    have hc2 : HEq (faceIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U b)
        ((bundleClosedIso ρ g hg U hab).idx c)).2 ((bundleClosedIso ρ g hg U hab).idx c).2 :=
      cast_heq _ _
    exact hc1.trans ((hpU.2.1 c).symm.trans hc2.symm)
  have key : ∀ {s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))} (hs : s₁ = s₂)
      (x₁ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s₁)
      (x₂ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s₂),
      x₁.1.1 = x₂.1.1 → HEq x₁.2 x₂.2 → HEq x₁ x₂ := by
    intro s₁ s₂ hs x₁ x₂ h1 h2; subst hs; exact heq_of_eq (cornerIndex_ext x₁ x₂ h1 h2)
  exact key hfs _ _ hslot hsnd

theorem bundleClosedIso_idx_prod (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U V : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : ProdDatum T U V)
    {su uu : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U}
    {sv uv : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata V}
    (hu : su ≤ uu) (hv : sv ≤ uv)
    (c : cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
          (faceSubAtlasBundle ρ g hg).subEq.index U uu ⊕
        cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
          (faceSubAtlasBundle ρ g hg).subEq.index V uv) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq ((bundleClosedIso ρ g hg T
          (prodStratum_mono (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d hu hv)).idx
          (prodIdx (faceSubAtlasBundle ρ g hg).subEq.index d uu uv c))
        (prodIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U uu) (bundleKappa ρ g hg V uv)
          (Sum.map (bundleClosedIso ρ g hg U hu).idx (bundleClosedIso ρ g hg V hv).idx c)) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hps := bundleKappa_prodStratum ρ g hg d uu uv
  have hpT := bundleClosedIso_props ρ g hg T (prodStratum_mono _ d hu hv)
  have hpU := bundleClosedIso_props ρ g hg U hu
  have hpV := bundleClosedIso_props ρ g hg V hv
  have key : ∀ {s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))} (hs : s₁ = s₂)
      (x₁ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s₁)
      (x₂ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s₂),
      x₁.1.1 = x₂.1.1 → HEq x₁.2 x₂.2 → HEq x₁ x₂ := by
    intro s₁ s₂ hs x₁ x₂ h1 h2; subst hs; exact heq_of_eq (cornerIndex_ext x₁ x₂ h1 h2)
  refine key hps _ _ ?_ ?_
  · rw [hpT.1]
    cases c with
    | inl a =>
      change toSlot (δHom g hg) (a.1.1.ofLeft d) =
        ((bundleClosedIso ρ g hg U hu).idx a).1.1.ofLeft (d.along (δHom g hg))
      rw [hpU.1]; exact toSlot_ofLeft (δHom g hg) d a.1.1
    | inr b =>
      change toSlot (δHom g hg) (b.1.1.ofRight d) =
        ((bundleClosedIso ρ g hg V hv).idx b).1.1.ofRight (d.along (δHom g hg))
      rw [hpV.1]; exact toSlot_ofRight (δHom g hg) d b.1.1
  · refine (hpT.2.1 _).trans ?_
    cases c with
    | inl a =>
      have hc1 : HEq (prodIdx (faceSubAtlasBundle ρ g hg).subEq.index d uu uv (Sum.inl a)).2 a.2 := cast_heq _ _
      have hc2 : HEq (prodIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U uu)
          (bundleKappa ρ g hg V uv) (Sum.inl ((bundleClosedIso ρ g hg U hu).idx a))).2
          ((bundleClosedIso ρ g hg U hu).idx a).2 := cast_heq _ _
      exact hc1.trans ((hpU.2.1 a).symm.trans hc2.symm)
    | inr b =>
      have hc1 : HEq (prodIdx (faceSubAtlasBundle ρ g hg).subEq.index d uu uv (Sum.inr b)).2 b.2 := cast_heq _ _
      have hc2 : HEq (prodIdx ρ.subAtlasB.index (d.along (δHom g hg)) (bundleKappa ρ g hg U uu)
          (bundleKappa ρ g hg V uv) (Sum.inr ((bundleClosedIso ρ g hg V hv).idx b))).2
          ((bundleClosedIso ρ g hg V hv).idx b).2 := cast_heq _ _
      exact hc1.trans ((hpV.2.1 b).symm.trans hc2.symm)

theorem bundle_ident_face (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U)
    (b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
      (faceSubAtlasBundle ρ g hg).subEq.index U b))
    (y : ((faceSubAtlasBundle ρ g hg).subEq.atlas U b).atlas.charts.space I)
    (K : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
      (U.along (δHom g hg)) (bundleKappa ρ g hg U b)))
    (hK : K = I.image (bundleClosedIso ρ g hg U (le_refl b)).idx)
    (y' : (ρ.subAtlasB.atlas (U.along (δHom g hg)) (bundleKappa ρ g hg U b)).atlas.charts.space K)
    (hy : HEq y' y) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq ((faceSubAtlasBundle ρ g hg).augData.ident.face d b I y)
        (ρ.augData.ident.face (d.along (δHom g hg)) (bundleKappa ρ g hg U b) K y') := by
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
      (b : D₂.X.Strata U)
      (φ : AugAction.Iso (closedA aug₂ U (le_refl b))
        (closedA ρ.augData (U.along (δHom g hg))
          ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)).monotone (le_refl b))))
      (_ : HEq φ (faceClosedIso ρ g hg U (le_refl (strataOrderIsoOfEq eD U b))))
      (I : Finset (cornerIndex D₂.toFlowCategoryDiagram S₂.index U b))
      (y : (S₂.atlas U b).atlas.charts.space I)
      (K : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
        (U.along (δHom g hg)) ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) b)))
      (_ : K = I.image φ.idx)
      (y' : (ρ.subAtlasB.atlas (U.along (δHom g hg))
        ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) b)).atlas.charts.space K),
      HEq y' y →
      HEq (aug₂.ident.face d b I y)
        (ρ.augData.ident.face (d.along (δHom g hg))
          ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) b) K y') := by
    intro D₂ eD S₂ hF₂ eS aug₂ eaug b' φ hφ I' y₁ K' hK' y₂ hy'
    subst eD
    obtain rfl := eq_of_heq eS
    obtain rfl := Subsingleton.elim (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)) hF₂
    obtain rfl := eq_of_heq eaug
    obtain rfl := eq_of_heq hφ
    have hKeq : K' = I'.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U b') := hK'
    subst hKeq
    have hy2 : y₂ = chartSpace (subEqAtlas ρ) (δHom g hg) U b' I' y₁ :=
      eq_of_heq (hy'.trans (chartSpace_heq (subEqAtlas ρ) (δHom g hg) U b' I' y₁).symm)
    subst hy2
    exact (chartSpace_heq (subEqAtlas ρ) (δHom g hg) T (faceStratum _ d b') _ _).symm.trans
      (faceChart_heq' (subEqAtlas ρ) (δHom g hg) d b' I' y₁)
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) hS
    (faceSubAtlasBundle_augData_heq ρ g hg).symm b
    (bundleClosedIso ρ g hg U (le_refl b)) (bundleClosedIso_heq_raw ρ g hg U (le_refl b))
    I y K hK y' hy

theorem bundle_ident_prod (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U V : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : ProdDatum T U V)
    (su : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U)
    (sv : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata V)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
      (faceSubAtlasBundle ρ g hg).subEq.index U su))
    (J : Finset (cornerIndex (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).toFlowCategoryDiagram
      (faceSubAtlasBundle ρ g hg).subEq.index V sv))
    (yU : ((faceSubAtlasBundle ρ g hg).subEq.atlas U su).atlas.charts.space I)
    (yV : ((faceSubAtlasBundle ρ g hg).subEq.atlas V sv).atlas.charts.space J)
    (KI : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
      (U.along (δHom g hg)) (bundleKappa ρ g hg U su)))
    (KJ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
      (V.along (δHom g hg)) (bundleKappa ρ g hg V sv)))
    (hKI : KI = I.image (bundleClosedIso ρ g hg U (le_refl su)).idx)
    (hKJ : KJ = J.image (bundleClosedIso ρ g hg V (le_refl sv)).idx)
    (yU' : (ρ.subAtlasB.atlas (U.along (δHom g hg)) (bundleKappa ρ g hg U su)).atlas.charts.space KI)
    (yV' : (ρ.subAtlasB.atlas (V.along (δHom g hg)) (bundleKappa ρ g hg V sv)).atlas.charts.space KJ)
    (hyU : HEq yU' yU) (hyV : HEq yV' yV) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq ((faceSubAtlasBundle ρ g hg).augData.ident.prod d su sv I J (yU, yV))
        (ρ.augData.ident.prod (d.along (δHom g hg)) (bundleKappa ρ g hg U su) (bundleKappa ρ g hg V sv)
          KI KJ (yU', yV')) := by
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
      (su : D₂.X.Strata U) (sv : D₂.X.Strata V)
      (φU : AugAction.Iso (closedA aug₂ U (le_refl su))
        (closedA ρ.augData (U.along (δHom g hg))
          ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)).monotone (le_refl su))))
      (_ : HEq φU (faceClosedIso ρ g hg U (le_refl (strataOrderIsoOfEq eD U su))))
      (φV : AugAction.Iso (closedA aug₂ V (le_refl sv))
        (closedA ρ.augData (V.along (δHom g hg))
          ((strataOrderIsoOfEq eD V |>.trans (kappa ρ.pullbackDiagram (δHom g hg) V)).monotone (le_refl sv))))
      (_ : HEq φV (faceClosedIso ρ g hg V (le_refl (strataOrderIsoOfEq eD V sv))))
      (I : Finset (cornerIndex D₂.toFlowCategoryDiagram S₂.index U su))
      (J : Finset (cornerIndex D₂.toFlowCategoryDiagram S₂.index V sv))
      (yU : (S₂.atlas U su).atlas.charts.space I) (yV : (S₂.atlas V sv).atlas.charts.space J)
      (KI : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
        (U.along (δHom g hg)) ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) su)))
      (KJ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
        (V.along (δHom g hg)) ((strataOrderIsoOfEq eD V |>.trans (kappa ρ.pullbackDiagram (δHom g hg) V)) sv)))
      (_ : KI = I.image φU.idx) (_ : KJ = J.image φV.idx)
      (yU' : (ρ.subAtlasB.atlas (U.along (δHom g hg))
        ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) su)).atlas.charts.space KI)
      (yV' : (ρ.subAtlasB.atlas (V.along (δHom g hg))
        ((strataOrderIsoOfEq eD V |>.trans (kappa ρ.pullbackDiagram (δHom g hg) V)) sv)).atlas.charts.space KJ),
      HEq yU' yU → HEq yV' yV →
      HEq (aug₂.ident.prod d su sv I J (yU, yV))
        (ρ.augData.ident.prod (d.along (δHom g hg))
          ((strataOrderIsoOfEq eD U |>.trans (kappa ρ.pullbackDiagram (δHom g hg) U)) su)
          ((strataOrderIsoOfEq eD V |>.trans (kappa ρ.pullbackDiagram (δHom g hg) V)) sv)
          KI KJ (yU', yV')) := by
    intro D₂ eD S₂ hF₂ eS aug₂ eaug su' sv' φU hφU φV hφV I' J' yU₁ yV₁ KI' KJ' hKI' hKJ' yU₂ yV₂ hyU' hyV'
    subst eD
    obtain rfl := eq_of_heq eS
    obtain rfl := Subsingleton.elim (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)) hF₂
    obtain rfl := eq_of_heq eaug
    obtain rfl := eq_of_heq hφU
    obtain rfl := eq_of_heq hφV
    have hKIeq : KI' = I'.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U su') := hKI'
    have hKJeq : KJ' = J'.image (idxEquiv (subEqAtlas ρ) (δHom g hg) V sv') := hKJ'
    subst hKIeq hKJeq
    have hyU2 : yU₂ = chartSpace (subEqAtlas ρ) (δHom g hg) U su' I' yU₁ :=
      eq_of_heq (hyU'.trans (chartSpace_heq (subEqAtlas ρ) (δHom g hg) U su' I' yU₁).symm)
    have hyV2 : yV₂ = chartSpace (subEqAtlas ρ) (δHom g hg) V sv' J' yV₁ :=
      eq_of_heq (hyV'.trans (chartSpace_heq (subEqAtlas ρ) (δHom g hg) V sv' J' yV₁).symm)
    subst hyU2 hyV2
    exact (chartSpace_heq (subEqAtlas ρ) (δHom g hg) T (prodStratum _ d su' sv') _ _).symm.trans
      (prodChart_heq' (subEqAtlas ρ) (δHom g hg) d su' sv' I' J' (yU₁, yV₁))
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) hS
    (faceSubAtlasBundle_augData_heq ρ g hg).symm su sv
    (bundleClosedIso ρ g hg U (le_refl su)) (bundleClosedIso_heq_raw ρ g hg U (le_refl su))
    (bundleClosedIso ρ g hg V (le_refl sv)) (bundleClosedIso_heq_raw ρ g hg V (le_refl sv))
    I J yU yV KI KJ hKI hKJ yU' yV' hyU hyV

end FaceProdStrata

/-! ### Section 2: `sStar` compatibility -/

section SStarComm

private theorem face_virtualPush_transport
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (q m : ℤ) (hm : m = d + q) (hm' : m = e + q)
    (x : ((virtualRel P R hP).obj (fullSupport X)).X m) :
    ((VA.virtualPush Q R hQ).f q).hom
        (HA.castX ((virtualRel Q R hQ).obj (fullSupport Y)) hm'
          (((virtualTransport φ R hP hQ).f m).hom x)) =
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
        (((VA.virtualPush P R hP).f q).hom
          (HA.castX ((virtualRel P R hP).obj (fullSupport X)) hm x)) := by
  obtain rfl : d = e := φ.dim_eq
  subst hm
  refine LinearMap.congr_fun (f := ((VA.virtualPush Q R hQ).f q).hom ∘ₗ
      ((virtualTransport φ R hP hQ).f (d + q)).hom)
    (g := ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom ∘ₗ
      ((VA.virtualPush P R hP).f q).hom) (flagSum_ext _ _ _ _ ?_) x
  intro p σ y
  simp only [LinearMap.comp_apply]
  refine (congrArg ((VA.virtualPush Q R hQ).f q).hom
    (virtualTransport_flag φ hP hQ p (d + q) σ y)).trans ?_
  cases p with
  | succ p =>
    refine (virtualPush_positive Q R hQ q p _).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
      (virtualPush_positive P R hP q p _)).symm
    exact (map_zero _).symm
  | zero =>
    let τ : HA.BarFlag (Finset κ) 0 := pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ
    refine (virtualPush_flag_zero Q hQ τ q _).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
      (virtualPush_flag_zero P hP σ q y)).symm
    rw [map_smul]
    have hweight : transitionWeight Q.lab R hQ (τ 0) ∅ =
        transitionWeight P.lab R hP (σ 0) ∅ :=
      (transitionWeight_transport φ R hP hQ (σ 0) ∅ (φ.intervalEmb (σ 0)) ∅
        (φ.mem_intervalEmb _) (by simp)).symm
    rw [hweight]
    refine congrArg (fun z => transitionWeight P.lab R hP (σ 0) ∅ • z) ?_
    have hcast : ∀ {C D : HA.ComplexOf R} (f : C ⟶ D) {n n' : ℤ} (hn : n = n') (z : C.X n),
        HA.castX D hn ((f.f n).hom z) = (f.f n').hom (HA.castX C hn z) := by
      intro C D f n n' hn z; subst hn; rfl
    refine (congrArg ((VA.partialPush Q R (τ 0) (τ (Fin.last 0))).f q).hom
      (hcast (partialTransport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
        (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) R)
        (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) y)).trans ?_
    exact partialPush_transport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
      (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) q _

private theorem face_total_sStar_comm
    {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : S → T) (hφ : StrictMono φ) (a : ℤ)
    (F G : HA.Diagram R S) (F' G' : HA.Diagram R T)
    (pX : HA.DiagramHom (shiftDiagram (-a) F) G)
    (pT : HA.DiagramHom (shiftDiagram (-a) F') G')
    (oA : HA.DiagramHom G (comapDiagram φ hφ G'))
    (rA : HA.DiagramHom F (comapDiagram φ hφ F'))
    (hterm : ∀ (s u : S) (h : s ≤ u),
      pX.app s u h ≫ oA.app s u h =
        AugmentedFlow.shiftMap (rA.app s u h) (-a) ≫ pT.app (φ s) (φ u) (hφ.monotone h)) :
    (totalUnshift (-a) F ≫ HA.totalMap pX) ≫ (HA.totalMap oA ≫ reindexTotal φ hφ G') =
      AugmentedFlow.shiftMap (HA.totalMap rA ≫ reindexTotal φ hφ F') (-a) ≫
        (totalUnshift (-a) F' ≫ HA.totalMap pT) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext F (q - -a) _ _ fun p σ y => ?_
  let hσ := σ.monotone (Fin.zero_le (Fin.last p))
  let τ : HA.BarFlag T p := pushFlag φ hφ σ
  let hτ := τ.monotone (Fin.zero_le (Fin.last p))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change reindexSum φ hφ G' q (HA.flagSumMap oA q (HA.flagSumMap pX q
      (flagShift F (shiftDiagram (-a) F) (-a) _ (q - -a) q (by omega)
        (HA.flagSumIn F p (q - -a) (HA.flagIn F p (q - -a + (p : ℤ)) σ y))))) =
    HA.flagSumMap pT q (flagShift F' (shiftDiagram (-a) F') (-a) _ (q - -a) q (by omega)
      (reindexSum φ hφ F' (q - -a) (HA.flagSumMap rA (q - -a)
        (HA.flagSumIn F p (q - -a) (HA.flagIn F p (q - -a + (p : ℤ)) σ y)))))
  rw [flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in, HA.flagSumMap_in, HA.flagColumnMap_in,
    reindexSum_in, reindexColumn_in]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in, flagShift_in,
    HA.flagSumMap_in, HA.flagColumnMap_in]
  refine congrArg (fun z => HA.flagSumIn G' p q (HA.flagIn G' p (q + (p : ℤ)) τ z)) ?_
  have hterm_q := congrArg (fun ψ => (ψ.f (q + (p : ℤ))).hom
    (HA.castX (F.obj (σ 0) (σ (Fin.last p)) hσ)
      (show q - -a + (p : ℤ) = q + (p : ℤ) - -a by omega) y))
    (hterm (σ 0) (σ (Fin.last p)) hσ)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hterm_q
  refine hterm_q.trans ?_
  refine congrArg ((pT.app (φ (σ 0)) (φ (σ (Fin.last p))) hτ).f (q + (p : ℤ))).hom ?_
  have hcast : ∀ {C D : HA.ComplexOf R} (f : C ⟶ D) {m m' : ℤ} (hm : m = m') (z : C.X m),
      (f.f m').hom (HA.castX C hm z) = HA.castX D hm ((f.f m).hom z) := by
    intro C D f m m' hm z; subst hm; rfl
  exact hcast (rA.app (σ 0) (σ (Fin.last p)) hσ)
    (show q - -a + (p : ℤ) = q + (p : ℤ) - -a by omega) y

theorem face_sStar_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugmentedFlow.sStar
        (AugmentedCoherence.pushCoherent (faceSubAtlasBundle ρ g hg).augData t)
        (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t)
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t) ≫
        (faceObsIso ρ g hg t).hom =
      AugmentedFlow.shiftMap (faceRelIso ρ g hg t).hom (-t.vdim) ≫
        AugmentedFlow.sStar (ρ.augPushCoh (t.along (δHom g hg)))
          (ρ.augCoh (t.along (δHom g hg))) (ρ.augObsCoh (t.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hv : (t.along (δHom g hg)).vdim = t.vdim := rfl
  unfold AugmentedFlow.sStar faceObsIso faceRelIso
  change (totalUnshift (-t.vdim) _ ≫ HA.totalMap _) ≫ (HA.totalMap _ ≫ reindexTotal _ _ _) =
    AugmentedFlow.shiftMap (HA.totalMap _ ≫ reindexTotal _ _ _) (-t.vdim) ≫
      (totalUnshift (-t.vdim) _ ≫ HA.totalMap _)
  refine face_total_sStar_comm (bundleKappa ρ g hg t) (bundleKappa ρ g hg t).strictMono t.vdim
    (relDiag (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t))
    (obsDiag (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t))
    (relDiag (ρ.augCoh (t.along (δHom g hg))))
    (obsDiag (ρ.augObsCoh (t.along (δHom g hg))))
    (pushHomDiag (AugmentedCoherence.pushCoherent (faceSubAtlasBundle ρ g hg).augData t)
      (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData t)
      (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData t))
    (pushHomDiag (ρ.augPushCoh (t.along (δHom g hg)))
      (ρ.augCoh (t.along (δHom g hg))) (ρ.augObsCoh (t.along (δHom g hg))))
    { app := fun _ b _ => faceObsApp ρ g hg t b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg t _ _ r }
    { app := fun a b h => faceRelApp ρ g hg t a b h
      naturality := fun h i l r => faceRelApp_natural ρ g hg t _ _ _ _ h i l r }
    fun s u h => ?_
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have hc : (bundleKappa ρ g hg t s).codim = s.codim := bundleKappa_codim ρ g hg t s
  have hcast : ∀ (C : HA.ComplexOf R) {c₁ c₂ : ℕ} (hcc : c₂ = c₁) {d : ℤ}
      (hd₁ : d = t.vdim - (c₁ : ℤ)) (q : ℤ) (y : C.X (q - -t.vdim - (c₁ : ℤ))),
      ((C.XIsoOfEq (show q - -t.vdim - (c₂ : ℤ) = d + q by omega)).hom.hom
        (((eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) C) hcc.symm)).f (q - -t.vdim)).hom y)) =
        HA.castX C (show q - -t.vdim - (c₁ : ℤ) = d + q by omega) y := by
    intro C c₁ c₂ hcc d hd₁ q y; subst hcc; simp [HomologicalComplex.XIsoOfEq]; rfl
  have hdim : (closedA (faceSubAtlasBundle ρ g hg).augData t h).dim =
      t.vdim - (s.codim : ℤ) := by
    change ((faceSubAtlasBundle ρ g hg).subEq.atlas t u).baseStrata.dim ⟨s, h⟩ = _
    rw [((faceSubAtlasBundle ρ g hg).subEq.atlas t u).dim_eq]
    exact (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).stratification_dim t s
  have hdim' : (closedA ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)).dim =
      t.vdim - (s.codim : ℤ) :=
    (bundleClosedIso ρ g hg t h).toAtlasMap.dim_eq.symm.trans hdim
  change ((faceObsApp ρ g hg t u).f q).hom (((VA.virtualPush _ R _).f q).hom _) =
    ((VA.virtualPush _ R _).f q).hom
      (((relV ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)).XIsoOfEq _).hom.hom
        (((eqToHom _).f (q - -t.vdim)).hom
          (((virtualTransport (bundleClosedIso ρ g hg t h).toAtlasMap R _ _).f (q - -t.vdim - (s.codim : ℤ))).hom x)))
  rw [hcast (relV ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)) hc hdim' q]
  have hlab : (bundleClosedIso ρ g hg t h).toAtlasMap.fin Finset.univ Finset.univ
        (bundleClosedIso ρ g hg t h).toAtlasMap.mem_univ =
      (bundleClosedIso ρ g hg t (le_refl u)).toAtlasMap.toLabelIso.fin Finset.univ Finset.univ
        (fun _ => by simp) := by
    have heq := bundleClosedIso_toLabelIso_indep ρ g hg t h
    change (bundleClosedIso ρ g hg t h).toAtlasMap.toLabelIso.fin Finset.univ Finset.univ _ = _
    rw [heq]
  have hvpt := face_virtualPush_transport (R := R) (bundleClosedIso ρ g hg t h).toAtlasMap
    ((faceSubAtlasBundle ρ g hg).augData.units t u)
    (ρ.augData.units (t.along (δHom g hg)) (bundleKappa ρ g hg t u))
    q (q - -t.vdim - (s.codim : ℤ)) (by omega) (by omega) x
  rw [hlab] at hvpt
  exact hvpt.symm

end SStarComm

/-! ### Section 3: Face maps (`faceMap` and `facePush`) compatibility -/

section FaceComm

private theorem face_faceComp_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U)
    {a b : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata U}
    (hab : a ≤ b) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    HEq (faceComp (faceSubAtlasBundle ρ g hg).augData d hab ≫
          shiftMap (faceRelApp ρ g hg T
            (faceStratum (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d a)
            (faceStratum (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X d b)
            (faceStratum_mono _ d hab)) (-1))
        (faceRelApp ρ g hg U a b hab ≫
          faceComp ρ.augData (d.along (δHom g hg))
            (faceStratum_mono ρ.pullbackDiagram.X (d.along (δHom g hg))
              ((bundleKappa ρ g hg U).monotone hab))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let Dk := ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom
  let bdl := faceSubAtlasBundle ρ g hg
  let d' := d.along (δHom g hg)
  have hfs_a : bundleKappa ρ g hg T (faceStratum Dk.X d a) =
      faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a) :=
    bundleKappa_faceStratum ρ g hg d a
  have hfs_b : bundleKappa ρ g hg T (faceStratum Dk.X d b) =
      faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b) :=
    bundleKappa_faceStratum ρ g hg d b
  let φU := (bundleClosedIso ρ g hg U hab).toAtlasMap
  -- Transport `bundleClosedIso T` to target strata `faceStratum d' (bundleKappa U a/b)`
  have key : ∀ (s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg)))
      (hs₁ : s₁ = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a))
      (hs₂ : s₂ = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))
      (h₁₂ : s₁ ≤ s₂)
      (ψT : AtlasMap (closedA bdl.augData T (faceStratum_mono Dk.X d hab))
        (closedA ρ.augData (T.along (δHom g hg)) h₁₂)),
      HEq ψT (bundleClosedIso ρ g hg T (faceStratum_mono Dk.X d hab)).toAtlasMap →
      HEq (faceComp bdl.augData d hab ≫
            shiftMap (shiftMap (virtualTransport ψT R
                (bdl.augData.units T (faceStratum Dk.X d b))
                (ρ.augData.units (T.along (δHom g hg)) s₂)) ((faceStratum Dk.X d a).codim : ℤ) ≫
              eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) (relV ρ.augData (T.along (δHom g hg)) h₁₂))
                (show s₁.codim = (faceStratum Dk.X d a).codim by
                  rw [hs₁, ← hfs_a]; exact bundleKappa_codim ρ g hg T _).symm)) (-1))
          (faceRelApp ρ g hg U a b hab ≫
            faceComp ρ.augData d' (faceStratum_mono ρ.pullbackDiagram.X d'
              ((bundleKappa ρ g hg U).monotone hab))) := by
    intro s₁ s₂ hs₁ hs₂ h₁₂ ψT hψT
    subst hs₁ hs₂
    -- Extract index, gam, obs, chart properties of `ψT`
    have hidx_f : ∀ c, ψT.idx (faceIdx bdl.subEq.index d b c) =
        faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b) (φU.idx c) := by
      intro c
      have h1 := bundleClosedIso_idx_face ρ g hg d hab c
      have aux : ∀ {s₁' s₂' : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))}
          (es₁ : s₁' = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a))
          (es₂ : s₂' = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))
          (h' : s₁' ≤ s₂')
          (m : AtlasMap (closedA bdl.augData T (faceStratum_mono Dk.X d hab))
            (closedA ρ.augData (T.along (δHom g hg)) h')),
          HEq ψT m →
          HEq (ψT.idx (faceIdx bdl.subEq.index d b c)) (m.idx (faceIdx bdl.subEq.index d b c)) := by
        intro s₁' s₂' es₁ es₂ h' m hm; subst es₁ es₂; obtain rfl := eq_of_heq hm; exact HEq.rfl
      exact eq_of_heq ((aux hfs_a hfs_b _ _ hψT).trans h1)
    have hSS' : ∀ x, x ∈ Set.range (faceIdx bdl.subEq.index d b) ↔
        ψT.idx x ∈ Set.range (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b)) := by
      intro x
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨φU.idx c, (hidx_f c).symm⟩
      · rintro ⟨c', hc'⟩
        obtain ⟨c, rfl⟩ := φU.idx.surjective c'
        exact ⟨c, ψT.idx.injective ((hidx_f c).trans hc')⟩
    have hψ_props : (∀ x y, HEq (ψT.gam x y) y) ∧ (∀ x v, HEq (ψT.obs x v) v) ∧
        (∀ I K hK y, HEq (ψT.chart I K hK y).val y.val) ∧
        (∀ x, labelAt (ρ.subAtlasB.atlas (T.along (δHom g hg))
            (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))).atlas.lab (ψT.idx x) =
            labelAt (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab x ∧
          HEq (ρ.augData.seedAt (T.along (δHom g hg))
              (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b)) (ψT.idx x))
            (bdl.augData.seedAt T (faceStratum Dk.X d b) x)) := by
      have aux : ∀ {s₁' s₂' : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))}
          (es₁ : s₁' = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a))
          (es₂ : s₂' = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))
          (h' : s₁' ≤ s₂')
          (m : AtlasMap (closedA bdl.augData T (faceStratum_mono Dk.X d hab))
            (closedA ρ.augData (T.along (δHom g hg)) h')),
          HEq ψT m →
          (∀ x y, HEq (m.gam x y) y) → (∀ x v, HEq (m.obs x v) v) →
          (∀ I K hK y, HEq (m.chart I K hK y).val y.val) →
          (∀ x, labelAt (ρ.subAtlasB.atlas (T.along (δHom g hg)) s₂').atlas.lab (m.idx x) =
              labelAt (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab x ∧
            HEq (ρ.augData.seedAt (T.along (δHom g hg)) s₂' (m.idx x))
              (bdl.augData.seedAt T (faceStratum Dk.X d b) x)) →
          (∀ x y, HEq (ψT.gam x y) y) ∧ (∀ x v, HEq (ψT.obs x v) v) ∧
          (∀ I K hK y, HEq (ψT.chart I K hK y).val y.val) ∧
          (∀ x, labelAt (ρ.subAtlasB.atlas (T.along (δHom g hg))
              (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))).atlas.lab (ψT.idx x) =
              labelAt (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab x ∧
            HEq (ρ.augData.seedAt (T.along (δHom g hg))
                (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b)) (ψT.idx x))
              (bdl.augData.seedAt T (faceStratum Dk.X d b) x)) := by
        intro s₁' s₂' es₁ es₂ h' m hm h1 h2 h3 h4
        subst es₁ es₂; obtain rfl := eq_of_heq hm; exact ⟨h1, h2, h3, h4⟩
      have hpT := bundleClosedIso_props ρ g hg T (faceStratum_mono Dk.X d hab)
      exact aux hfs_a hfs_b _ _ hψT hpT.2.2.1 hpT.2.2.2.1 hpT.2.2.2.2
        (bundleClosedIso_label_seed ρ g hg T (faceStratum_mono Dk.X d hab))
    have hpU := bundleClosedIso_props ρ g hg U hab
    have hcomm : ActRel.atlasMapComp (faceRestrMap bdl.augData d hab)
          (ActRel.atlasMapRestrict ψT (Set.range (faceIdx bdl.subEq.index d b))
            (Set.range (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b)))
            (bdl.augData.faceValid d a b hab)
            (ρ.augData.faceValid d' (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b)
              ((bundleKappa ρ g hg U).monotone hab)) hSS') =
        ActRel.atlasMapComp φU
          (faceRestrMap ρ.augData d' ((bundleKappa ρ g hg U).monotone hab)) := by
      refine ActRel.atlasMap_ext (fun c => Subtype.ext (hidx_f c)) (fun c x => ?_) (fun c v => ?_)
        (fun I K hK hK' y => Subtype.ext ?_)
      · change HEq (ψT.gam _ ((faceRestrMap bdl.augData d hab).gam c x))
          ((faceRestrMap ρ.augData d' _).gam (φU.idx c) (φU.gam c x))
        have hg1 := (Classical.choose_spec (Classical.choose_spec
          (indexLabel_iso ((bdl.augData.ident.face_isRestriction d b).2.1 c).symm))).1 x
        have hg2 := (Classical.choose_spec (Classical.choose_spec
          (indexLabel_iso ((ρ.augData.ident.face_isRestriction d' (bundleKappa ρ g hg U b)).2.1 (φU.idx c)).symm))).1 (φU.gam c x)
        exact (hψ_props.1 _ _).trans (hg1.trans ((hpU.2.2.1 c x).symm.trans hg2.symm))
      · change HEq (ψT.obs _ ((faceRestrMap bdl.augData d hab).obs c v))
          ((faceRestrMap ρ.augData d' _).obs (φU.idx c) (φU.obs c v))
        have ho1 := (Classical.choose_spec (Classical.choose_spec
          (indexLabel_iso ((bdl.augData.ident.face_isRestriction d b).2.1 c).symm))).2.1 v
        have ho2 := (Classical.choose_spec (Classical.choose_spec
          (indexLabel_iso ((ρ.augData.ident.face_isRestriction d' (bundleKappa ρ g hg U b)).2.1 (φU.idx c)).symm))).2.1 (φU.obs c v)
        exact (hψ_props.2.1 _ _).trans (ho1.trans ((hpU.2.2.2.1 c v).symm.trans ho2.symm))
      · apply eq_of_heq
        have hL1 : HEq ((ActRel.atlasMapComp (faceRestrMap bdl.augData d hab)
              (ActRel.atlasMapRestrict ψT _ _ _ _ hSS')).chart I K hK y).val
            ((faceRestrMap bdl.augData d hab).chart I (I.map (faceRestrMap bdl.augData d hab).idx.toEmbedding)
              ((faceRestrMap bdl.augData d hab).mem_image I) y).val :=
          hψ_props.2.2.1 _ _ _ _
        have hL2 : HEq ((faceRestrMap bdl.augData d hab).chart I
              (I.map (faceRestrMap bdl.augData d hab).idx.toEmbedding)
              ((faceRestrMap bdl.augData d hab).mem_image I) y).val
            (bdl.augData.ident.face d b I y.val) := by
          have sc : ∀ {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
              {J₁ J₂ : Finset ι} (e : J₁ = J₂) (z : C.space J₁), HEq (spaceCast C e z) z := by
            intro _ _ _ _ _ e _; subst e; rfl
          exact sc (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.charts _ _
        have hR2 : HEq ((ActRel.atlasMapComp φU
              (faceRestrMap ρ.augData d' ((bundleKappa ρ g hg U).monotone hab))).chart I K hK' y).val
            (ρ.augData.ident.face d' (bundleKappa ρ g hg U b) (I.map φU.idx.toEmbedding)
              (φU.chart I (I.map φU.idx.toEmbedding) (φU.mem_image I) y).val) := by
          have sc : ∀ {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
              {J₁ J₂ : Finset ι} (e : J₁ = J₂) (z : C.space J₁), HEq (spaceCast C e z) z := by
            intro _ _ _ _ _ e _; subst e; rfl
          exact sc (ρ.subAtlasB.atlas (T.along (δHom g hg))
            (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))).atlas.charts _ _
        have hidxU : I.map φU.idx.toEmbedding =
            I.image (bundleClosedIso ρ g hg U (le_refl b)).idx := by
          rw [Finset.map_eq_image]
          have heq := congrArg LabelIso.idx (bundleClosedIso_toLabelIso_indep ρ g hg U hab)
          exact Finset.image_congr fun x _ => congrArg (fun f => f x) heq
        exact hL1.trans (hL2.trans ((bundle_ident_face ρ g hg d b I y.val
          (I.map φU.idx.toEmbedding) hidxU
          (φU.chart I (I.map φU.idx.toEmbedding) (φU.mem_image I) y).val
          (hpU.2.2.2.2 I _ (φU.mem_image I) y)).trans hR2.symm))
    have hcyc : ((vectorTransport (ActRel.atlasMapComplFinIso ψT
          (Set.range (faceIdx bdl.subEq.index d b))
          (Set.range (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b))) hSS') R).f 0).hom
          (bdl.augData.faceCycle d b).val =
        (ρ.augData.faceCycle d' (bundleKappa ρ g hg U b)).val :=
      CycleProduct.cycleProd_vt R
        (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab
        (bdl.augData.seedAt T (faceStratum Dk.X d b))
        (ρ.subAtlasB.atlas (T.along (δHom g hg))
          (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))).atlas.lab
        (ρ.augData.seedAt (T.along (δHom g hg))
          (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b)))
        (Finset.univ \ GA.upSet (Set.range (faceIdx bdl.subEq.index d b)) Finset.univ)
        (Finset.univ \ GA.upSet (Set.range (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b))) Finset.univ)
        (ActRel.atlasMapComplFinIso ψT _ _ hSS')
        (fun x => (hψ_props.2.2.2 x.1).1)
        (fun x v => hψ_props.2.1 x.1 v)
        (fun x => (hψ_props.2.2.2 x.1).2)
    have hvirt : faceVirtual bdl.augData d hab ≫
          virtualTransport ψT R (bdl.augData.units T (faceStratum Dk.X d b))
            (ρ.augData.units (T.along (δHom g hg))
              (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))) =
        virtualTransport φU R (bdl.augData.units U b)
            (ρ.augData.units (U.along (δHom g hg)) (bundleKappa ρ g hg U b)) ≫
          faceVirtual ρ.augData d' ((bundleKappa ρ g hg U).monotone hab) := by
      unfold faceVirtual
      change ((faceSignValue : ℤ) • faceComponent _ _ _ _ _ _ _ _ _ _) ≫ _ =
        _ ≫ ((faceSignValue : ℤ) • faceComponent _ _ _ _ _ _ _ _ _ _)
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      congr 1
      exact ActRel.virtualTransport_faceComponent (R := R)
        (P := closedA bdl.augData U hab)
        (Q := closedA bdl.augData T (faceStratum_mono Dk.X d hab))
        (P' := closedA ρ.augData (U.along (δHom g hg)) ((bundleKappa ρ g hg U).monotone hab))
        (Q' := closedA ρ.augData (T.along (δHom g hg))
          (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab)))
        (bdl.augData.units U b) (bdl.augData.units T (faceStratum Dk.X d b))
        (ρ.augData.units (U.along (δHom g hg)) (bundleKappa ρ g hg U b))
        (ρ.augData.units (T.along (δHom g hg))
          (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b)))
        (Set.range (faceIdx bdl.subEq.index d b))
        (Set.range (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b)))
        (bdl.augData.faceValid d a b hab)
        (ρ.augData.faceValid d' (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b)
          ((bundleKappa ρ g hg U).monotone hab))
        (fun x => bdl.augData.units T (faceStratum Dk.X d b) x.val)
        (fun x => ρ.augData.units (T.along (δHom g hg))
          (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b)) x.val)
        (faceRestrMap bdl.augData d hab)
        (faceRestrMap ρ.augData d' ((bundleKappa ρ g hg U).monotone hab))
        φU ψT hSS' hcomm
        (bdl.augData.faceCycle d b).val (bdl.augData.faceCycle d b).closed
        (ρ.augData.faceCycle d' (bundleKappa ρ g hg U b)).val
        (ρ.augData.faceCycle d' (bundleKappa ρ g hg U b)).closed hcyc
    -- Lift `hvirt` through shifts
    have hca : (bundleKappa ρ g hg U a).codim = a.codim := bundleKappa_codim ρ g hg U a
    have hcf : (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a)).codim =
        (faceStratum Dk.X d a).codim := by
      rw [← hfs_a]; exact bundleKappa_codim ρ g hg T _
    have hshift : ∀ (cU cU' cT cT' : ℕ) (ecU : cU' = cU) (ecT : cT' = cT)
        (e₁ : (cU : ℤ) = -1 + (cT : ℤ)) (e₂ : (cU' : ℤ) = -1 + (cT' : ℤ))
        {CU CT CU' CT' : HA.ComplexOf R}
        (fU : CU ⟶ CU') (fT : CT ⟶ CT') (v : CU ⟶ CT) (v' : CU' ⟶ CT'),
        v ≫ fT = fU ≫ v' →
        (shiftMap v (cU : ℤ) ≫ shiftCast (-1) (cT : ℤ) (cU : ℤ) e₁ CT) ≫
            shiftMap (shiftMap fT (cT : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) CT') ecT.symm)) (-1) =
          (shiftMap fU (cU : ℤ) ≫ eqToHom (congrArg (fun c : ℕ => shiftCx (c : ℤ) CU') ecU.symm)) ≫
            (shiftMap v' (cU' : ℤ) ≫ shiftCast (-1) (cT' : ℤ) (cU' : ℤ) e₂ CT') := by
      intro cU cU' cT cT' ecU ecT e₁ e₂ CU CT CU' CT' fU fT v v' hvv
      subst ecU ecT
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
      rw [← ActProd.shiftCast_natural, ← Category.assoc (shiftMap v _), ← shiftMap_comp, hvv,
        shiftMap_comp, Category.assoc]
    exact heq_of_eq (hshift a.codim (bundleKappa ρ g hg U a).codim
      (faceStratum Dk.X d a).codim (faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a)).codim
      hca hcf (by have := codim_faceStratum Dk.X d a; omega)
      (by have := codim_faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a); omega)
      _ _ _ _ hvirt)
  exact key (bundleKappa ρ g hg T (faceStratum Dk.X d a))
    (bundleKappa ρ g hg T (faceStratum Dk.X d b)) hfs_a hfs_b
    ((bundleKappa ρ g hg T).monotone (faceStratum_mono Dk.X d hab))
    (bundleClosedIso ρ g hg T (faceStratum_mono Dk.X d hab)).toAtlasMap HEq.rfl

theorem face_faceMap_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugmentedFlow.faceMap
        (AugmentedCoherence.FM.facesOf (faceSubAtlasBundle ρ g hg).augData d).face
        (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData U)
        (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData T) ≫
        AugmentedFlow.shiftMap (faceBdIso ρ g hg T).hom (-1) =
      (faceRelIso ρ g hg U).hom ≫
        AugmentedFlow.faceMap (ρ.faceData (d.along (δHom g hg))).face
          (ρ.augCoh (U.along (δHom g hg))) (ρ.augCoh (T.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let Dk := ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom
  let bdl := faceSubAtlasBundle ρ g hg
  let d' := d.along (δHom g hg)
  let cohU := AugmentedCoherence.coherent bdl.augData U
  let cohT := AugmentedCoherence.coherent bdl.augData T
  let cohU' := ρ.augCoh (U.along (δHom g hg))
  let cohT' := ρ.augCoh (T.along (δHom g hg))
  let αU : HA.DiagramHom (relDiag cohU)
      (comapDiagram (bundleKappa ρ g hg U) (bundleKappa ρ g hg U).strictMono (relDiag cohU')) :=
    { app := fun a b h => faceRelApp ρ g hg U a b h
      naturality := fun h i l r => faceRelApp_natural ρ g hg U _ _ _ _ h i l r }
  let βT : HA.DiagramHom (bdDiag cohT)
      (comapDiagram (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono (bdDiag cohT')) :=
    { app := fun a b h => faceBdApp ρ g hg T a b h
      naturality := fun h i l r => faceBdApp_natural ρ g hg T _ _ _ _ h i l r }
  have hterm : ∀ (a b : Dk.X.Strata U) (hab : a ≤ b),
      HEq ((faceHom (FM.facesOf bdl.augData d).face cohU cohT).app a b hab ≫
            shiftMap (faceBdApp ρ g hg T (faceStratum Dk.X d a) (faceStratum Dk.X d b)
              (faceStratum_mono Dk.X d hab)) (-1))
          (faceRelApp ρ g hg U a b hab ≫
            (faceHom (ρ.faceData d').face cohU' cohT').app
              (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b) ((bundleKappa ρ g hg U).monotone hab)) := by
    intro a b hab
    have hfc := face_faceComp_comm ρ g hg d hab
    have hfs_a := bundleKappa_faceStratum ρ g hg d a
    have hfs_b := bundleKappa_faceStratum ρ g hg d b
    have key : ∀ (s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg)))
        (hs₁ : s₁ = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U a))
        (hs₂ : s₂ = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))
        (h₁₂ : s₁ ≤ s₂)
        (fb : bdTerm bdl.augData T (faceStratum_mono Dk.X d hab) ⟶ bdTerm ρ.augData (T.along (δHom g hg)) h₁₂)
        (fr : relTerm bdl.augData T (faceStratum_mono Dk.X d hab) ⟶ relTerm ρ.augData (T.along (δHom g hg)) h₁₂),
        fb ≫ bdArrowApp ρ.augData (T.along (δHom g hg)) h₁₂ =
          bdArrowApp bdl.augData T (faceStratum_mono Dk.X d hab) ≫ fr →
        HEq (faceComp bdl.augData d hab ≫ shiftMap fr (-1))
          (faceRelApp ρ g hg U a b hab ≫ faceComp ρ.augData d'
            (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))) →
        HEq ((faceHom (FM.facesOf bdl.augData d).face cohU cohT).app a b hab ≫ shiftMap fb (-1))
          (faceRelApp ρ g hg U a b hab ≫
            (faceHom (ρ.faceData d').face cohU' cohT').app
              (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b) ((bundleKappa ρ g hg U).monotone hab)) := by
      intro s₁ s₂ hs₁ hs₂ h₁₂ fb fr hsq hrel
      subst hs₁ hs₂
      haveI : Mono (bdArrowApp ρ.augData (T.along (δHom g hg))
          (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))) :=
        AugAction.Mono.bdArrowApp_mono ρ.augData (T.along (δHom g hg)) _
      haveI : Mono (shiftMap (bdArrowApp ρ.augData (T.along (δHom g hg))
          (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))) (-1)) := by
        refine ⟨fun {W} u v huv => ?_⟩
        apply HomologicalComplex.Hom.ext; funext q
        have hq := congrArg (fun φ => φ.f (q + -1)) huv
        haveI := AugAction.Mono.bdArrowApp_mono ρ.augData (T.along (δHom g hg))
          (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))
        exact (cancel_mono ((bdArrowApp ρ.augData (T.along (δHom g hg)) _).f q)).1
          (by simpa [shiftMap, HomologicalComplex.comp_f] using hq)
      refine heq_of_eq ((cancel_mono (shiftMap (bdArrowApp ρ.augData (T.along (δHom g hg))
        (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))) (-1))).1 ?_)
      simp only [Category.assoc]
      rw [← shiftMap_comp, hsq, shiftMap_comp, ← Category.assoc]
      have h1 : (faceHom (FM.facesOf bdl.augData d).face cohU cohT).app a b hab ≫
          shiftMap (bdArrowApp bdl.augData T (faceStratum_mono Dk.X d hab)) (-1) =
          faceComp bdl.augData d hab := by
        change (faceComp bdl.augData d hab ≫ eqToHom _) ≫ shiftMap (bdArrowApp _ _ _) (-1) = _
        unfold bdArrowApp
        rw [dif_neg (not_isTopPair_face d a b), shiftMap_eqToHom]
        simp
      have h2 : (faceHom (ρ.faceData d').face cohU' cohT').app
            (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b) ((bundleKappa ρ g hg U).monotone hab) ≫
          shiftMap (bdArrowApp ρ.augData (T.along (δHom g hg))
            (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab))) (-1) =
          faceComp ρ.augData d' (faceStratum_mono ρ.pullbackDiagram.X d' ((bundleKappa ρ g hg U).monotone hab)) := by
        change (faceComp ρ.augData d' _ ≫ eqToHom _) ≫ shiftMap (bdArrowApp _ _ _) (-1) = _
        unfold bdArrowApp
        rw [dif_neg (not_isTopPair_face d' (bundleKappa ρ g hg U a) (bundleKappa ρ g hg U b)), shiftMap_eqToHom]
        simp
      rw [h1, h2]
      exact eq_of_heq hrel
    exact key _ _ hfs_a hfs_b _ (faceBdApp ρ g hg T _ _ _) (faceRelApp ρ g hg T _ _ _)
      (faceBdApp_square ρ g hg T _ _ _) hfc
  -- Assemble the total-complex square using `totalShift_totalMap`, `totalShift_reindex`, `totalMap_reindex_comp`
  unfold AugmentedFlow.faceMap faceBdIso faceRelIso
  change ((HA.totalMap _ ≫ reindexTotal _ _ _) ≫ totalShift (-1) (bdDiag cohT)) ≫
      shiftMap (HA.totalMap βT ≫ reindexTotal _ _ (bdDiag cohT')) (-1) =
    (HA.totalMap αU ≫ reindexTotal _ _ (relDiag cohU')) ≫
      ((HA.totalMap _ ≫ reindexTotal _ _ _) ≫ totalShift (-1) (bdDiag cohT'))
  rw [shiftMap_comp, Category.assoc, Category.assoc,
    ← Category.assoc (totalShift (-1) (bdDiag cohT)), ActProd.totalShift_totalMap (-1) βT,
    Category.assoc, ActProd.totalShift_reindex (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono (bdDiag cohT') (-1)]
  simp only [← Category.assoc]
  congr 1
  rw [Category.assoc (HA.totalMap (faceHom _ _ _)), Category.assoc (HA.totalMap αU)]
  have eL := ActObs.totalMap_reindex_comp (faceStratum Dk.X d) (faceStratum_strictMono d)
    (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono
    (faceHom (FM.facesOf bdl.augData d).face cohU cohT) (ActProd.shiftDiagramHom (-1) βT)
  have eR := ActObs.totalMap_reindex_comp (bundleKappa ρ g hg U) (bundleKappa ρ g hg U).strictMono
    (faceStratum ρ.pullbackDiagram.X d') (faceStratum_strictMono d')
    αU (faceHom (ρ.faceData d').face cohU' cohT')
  rw [← Category.assoc (HA.totalMap (faceHom _ _ _)), eL, ← Category.assoc (HA.totalMap αU), eR]
  exact eq_of_heq (ActObs.totalMap_reindex_congr (G := fun _ : Unit => shiftDiagram (-1) (bdDiag cohT'))
    (i := ()) (i' := ()) rfl _ _ _ _ (fun s => heq_of_eq (bundleKappa_faceStratum ρ g hg d s)) _ _ hterm)

theorem face_facePush_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugmentedFlow.facePush
        (AugmentedCoherence.FM.facesOf (faceSubAtlasBundle ρ g hg).augData d).face
        (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData U)
        (AugmentedCoherence.coherent (faceSubAtlasBundle ρ g hg).augData T) ≫
        AugmentedFlow.shiftMap (faceRelIso ρ g hg T).hom (-1) =
      (faceRelIso ρ g hg U).hom ≫
        AugmentedFlow.facePush (ρ.faceData (d.along (δHom g hg))).face
          (ρ.augCoh (U.along (δHom g hg))) (ρ.augCoh (T.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  unfold AugmentedFlow.facePush
  rw [Category.assoc, ← shiftMap_comp, ← faceBdIso_square ρ g hg T, shiftMap_comp,
    ← Category.assoc, face_faceMap_comm ρ g hg d, Category.assoc]

end FaceComm

/-! ### Section 4: Obstruction face and product compatibility -/

section ObsComm

theorem face_obsFace_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : FaceDatum T U) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugmentedFlow.obsFace
        (AugmentedCoherence.FM.facesOf (faceSubAtlasBundle ρ g hg).augData d).obsFace
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData U)
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData T) ≫
        (faceObsIso ρ g hg T).hom =
      (faceObsIso ρ g hg U).hom ≫
        AugmentedFlow.obsFace (ρ.faceData (d.along (δHom g hg))).obsFace
          (ρ.augObsCoh (U.along (δHom g hg))) (ρ.augObsCoh (T.along (δHom g hg))) := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let Dk := ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom
  let bdl := faceSubAtlasBundle ρ g hg
  let d' := d.along (δHom g hg)
  let ocU := AugmentedCoherence.obsCoherent bdl.augData U
  let ocT := AugmentedCoherence.obsCoherent bdl.augData T
  let ocU' := ρ.augObsCoh (U.along (δHom g hg))
  let ocT' := ρ.augObsCoh (T.along (δHom g hg))
  let αU : HA.DiagramHom (obsDiag ocU)
      (comapDiagram (bundleKappa ρ g hg U) (bundleKappa ρ g hg U).strictMono (obsDiag ocU')) :=
    { app := fun _ b _ => faceObsApp ρ g hg U b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg U _ _ r }
  let αT : HA.DiagramHom (obsDiag ocT)
      (comapDiagram (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono (obsDiag ocT')) :=
    { app := fun _ b _ => faceObsApp ρ g hg T b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg T _ _ r }
  unfold AugmentedFlow.obsFace faceObsIso
  change (HA.totalMap _ ≫ reindexTotal _ _ _) ≫ (HA.totalMap αT ≫ reindexTotal _ _ _) =
    (HA.totalMap αU ≫ reindexTotal _ _ _) ≫ (HA.totalMap _ ≫ reindexTotal _ _ _)
  rw [ActObs.totalMap_reindex_comp, ActObs.totalMap_reindex_comp]
  refine eq_of_heq (ActObs.totalMap_reindex_congr (G := fun _ : Unit => obsDiag ocT')
    (i := ()) (i' := ()) rfl _ _ _ _ (fun s => heq_of_eq (bundleKappa_faceStratum ρ g hg d s)) _ _ ?_)
  intro a b hab
  change HEq (obsFaceApp bdl.augData d b ≫ faceObsApp ρ g hg T (faceStratum Dk.X d b))
    (faceObsApp ρ g hg U b ≫ obsFaceApp ρ.augData d' (bundleKappa ρ g hg U b))
  have hfs_b := bundleKappa_faceStratum ρ g hg d b
  have key : ∀ (s : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg)))
      (hs : s = faceStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b))
      (fT : vectorMinus R (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab Finset.univ ⟶
        vectorMinus R (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab Finset.univ)
      (rT : cornerIndex Dk.toFlowCategoryDiagram bdl.subEq.index T (faceStratum Dk.X d b) ≃
        cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s),
      FaceObs.IsAdded R (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab
        (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab
        (ρ.augData.seedAt (T.along (δHom g hg)) s) rT fT →
      (∀ x, labelAt (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab (rT x) =
          labelAt (bdl.subEq.atlas T (faceStratum Dk.X d b)).atlas.lab x ∧
        HEq (ρ.augData.seedAt (T.along (δHom g hg)) s (rT x))
          (bdl.augData.seedAt T (faceStratum Dk.X d b) x)) →
      (∀ c, HEq (rT (faceIdx bdl.subEq.index d b c))
        (faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b)
          ((bundleClosedIso ρ g hg U (le_refl b)).idx c))) →
      HEq (obsFaceApp bdl.augData d b ≫ fT)
        (faceObsApp ρ g hg U b ≫ obsFaceApp ρ.augData d' (bundleKappa ρ g hg U b)) := by
    intro s hs fT rT hadd hls hidx
    subst hs
    have L := FaceObs.IsAdded.comp R (r₂ := rT) rT.injective
      (fun x => (hls x).1) (fun x => (hls x).2)
      (FaceObs.isAdded_face bdl.augData d b) hadd
    have Rr := FaceObs.IsAdded.comp R
      (r₂ := faceIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b))
      (FaceObs.faceIdx_injective _ _ _)
      (FaceObs.face_label ρ.augData d' (bundleKappa ρ g hg U b))
      (FaceObs.face_seed ρ.augData d' (bundleKappa ρ g hg U b))
      (faceObsApp_isAdded ρ g hg U b)
      (FaceObs.isAdded_face ρ.augData d' (bundleKappa ρ g hg U b))
    exact heq_of_eq (ActObs.isAdded_unique_eq R (funext fun c => eq_of_heq (hidx c)) L Rr)
  exact key _ hfs_b (faceObsApp ρ g hg T (faceStratum Dk.X d b))
    (bundleClosedIso ρ g hg T (le_refl (faceStratum Dk.X d b))).idx
    (faceObsApp_isAdded ρ g hg T (faceStratum Dk.X d b))
    (bundleClosedIso_label_seed ρ g hg T (le_refl (faceStratum Dk.X d b)))
    (fun c => by
      have heq := congrArg LabelIso.idx (bundleClosedIso_toLabelIso_indep ρ g hg T (faceStratum_mono Dk.X d (le_refl b)))
      exact (heq_of_eq (congrArg (fun f => f _) heq).symm).trans
        (bundleClosedIso_idx_face ρ g hg d (le_refl b) c))

theorem face_obsProd_comm (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {T U V : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (d : ProdDatum T U V) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugmentedFlow.obsProd
        (AugmentedCoherence.FM.products (faceSubAtlasBundle ρ g hg).augData d).obs
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData U)
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData V)
        (AugmentedCoherence.obsCoherent (faceSubAtlasBundle ρ g hg).augData T)
        (AugmentedCoherence.FM.products (faceSubAtlasBundle ρ g hg).augData d).ezObs ≫
        (faceObsIso ρ g hg T).hom =
      HA.tensorMap (faceObsIso ρ g hg U).hom (faceObsIso ρ g hg V).hom ≫
        AugmentedFlow.obsProd (ρ.prodData (d.along (δHom g hg))).obs
          (ρ.augObsCoh (U.along (δHom g hg))) (ρ.augObsCoh (V.along (δHom g hg)))
          (ρ.augObsCoh (T.along (δHom g hg))) (ρ.prodData (d.along (δHom g hg))).ezObs := by
  letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
    Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
      (faceSubAtlasBundle ρ g hg).subIndex
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let Dk := ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom
  let bdl := faceSubAtlasBundle ρ g hg
  let d' := d.along (δHom g hg)
  let ocU := AugmentedCoherence.obsCoherent bdl.augData U
  let ocV := AugmentedCoherence.obsCoherent bdl.augData V
  let ocT := AugmentedCoherence.obsCoherent bdl.augData T
  let ocU' := ρ.augObsCoh (U.along (δHom g hg))
  let ocV' := ρ.augObsCoh (V.along (δHom g hg))
  let ocT' := ρ.augObsCoh (T.along (δHom g hg))
  let αU : HA.DiagramHom (obsDiag ocU)
      (comapDiagram (bundleKappa ρ g hg U) (bundleKappa ρ g hg U).strictMono (obsDiag ocU')) :=
    { app := fun _ b _ => faceObsApp ρ g hg U b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg U _ _ r }
  let αV : HA.DiagramHom (obsDiag ocV)
      (comapDiagram (bundleKappa ρ g hg V) (bundleKappa ρ g hg V).strictMono (obsDiag ocV')) :=
    { app := fun _ b _ => faceObsApp ρ g hg V b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg V _ _ r }
  let αT : HA.DiagramHom (obsDiag ocT)
      (comapDiagram (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono (obsDiag ocT')) :=
    { app := fun _ b _ => faceObsApp ρ g hg T b
      naturality := fun _ _ _ r => faceObsApp_natural ρ g hg T _ _ r }
  unfold AugmentedFlow.obsProd faceObsIso
  refine ActObs.prod_square (bundleKappa ρ g hg U) (bundleKappa ρ g hg U).strictMono
    (bundleKappa ρ g hg V) (bundleKappa ρ g hg V).strictMono
    (bundleKappa ρ g hg T) (bundleKappa ρ g hg T).strictMono
    (fun p => prodStratum Dk.X d p.1 p.2) (prodStratum_strictMono d)
    (fun p => prodStratum ρ.pullbackDiagram.X d' p.1 p.2) (prodStratum_strictMono d')
    αU αV αT
    (obsProdHom (FM.products bdl.augData d).obs ocU ocV ocT)
    (obsProdHom (ρ.prodData d').obs ocU' ocV' ocT')
    (FM.products bdl.augData d).ezObs (ρ.prodData d').ezObs
    (fun p => bundleKappa_prodStratum ρ g hg d p.1 p.2) fun a b h => ?_
  change HEq (obsProdApp bdl.augData (FM.products bdl.augData d).input b.1 b.2 ≫
        faceObsApp ρ g hg T (prodStratum Dk.X d b.1 b.2))
      (HA.tensorMap (faceObsApp ρ g hg U b.1) (faceObsApp ρ g hg V b.2) ≫
        obsProdApp ρ.augData (ρ.prodData d').input (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
  let pin := (FM.products bdl.augData d).input
  let pin' := (ρ.prodData d').input
  have hps := bundleKappa_prodStratum ρ g hg d b.1 b.2
  have key : ∀ (s : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg)))
      (hs : s = prodStratum ρ.pullbackDiagram.X d' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
      (fT : vectorMinus R (bdl.subEq.atlas T (prodStratum Dk.X d b.1 b.2)).atlas.lab Finset.univ ⟶
        vectorMinus R (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab Finset.univ)
      (rT : cornerIndex Dk.toFlowCategoryDiagram bdl.subEq.index T (prodStratum Dk.X d b.1 b.2) ≃
        cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index (T.along (δHom g hg)) s),
      FaceObs.IsAdded R (bdl.subEq.atlas T (prodStratum Dk.X d b.1 b.2)).atlas.lab
        (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab
        (ρ.augData.seedAt (T.along (δHom g hg)) s) rT fT →
      (∀ x, labelAt (ρ.subAtlasB.atlas (T.along (δHom g hg)) s).atlas.lab (rT x) =
          labelAt (bdl.subEq.atlas T (prodStratum Dk.X d b.1 b.2)).atlas.lab x ∧
        HEq (ρ.augData.seedAt (T.along (δHom g hg)) s (rT x))
          (bdl.augData.seedAt T (prodStratum Dk.X d b.1 b.2) x)) →
      (∀ c, HEq (rT (prodIdx bdl.subEq.index d b.1 b.2 c))
        (prodIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2)
          (Sum.map (bundleClosedIso ρ g hg U (le_refl b.1)).idx
            (bundleClosedIso ρ g hg V (le_refl b.2)).idx c))) →
      HEq (obsProdApp bdl.augData pin b.1 b.2 ≫ fT)
        (HA.tensorMap (faceObsApp ρ g hg U b.1) (faceObsApp ρ g hg V b.2) ≫
          obsProdApp ρ.augData pin' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2)) := by
    intro s hs fT rT hadd hls hidx
    subst hs
    rw [ActObs.obsProdApp_eq, ActObs.obsProdApp_eq]
    obtain ⟨β, hβi, hβo, hQ⟩ := ActObs.prodQ_comm R pin pin' b.1 b.2
      (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2)
      (bundleClosedIso ρ g hg U (le_refl b.1)).toAtlasMap.toLabelIso
      (bundleClosedIso ρ g hg V (le_refl b.2)).toAtlasMap.toLabelIso
      (bundleClosedIso_props ρ g hg U (le_refl b.1)).2.2.2.1
      (bundleClosedIso_props ρ g hg V (le_refl b.2)).2.2.2.1
    refine heq_of_eq ?_
    rw [Category.assoc, ← Category.assoc (HA.tensorMap _ _), hQ, Category.assoc]
    congr 1
    have L := FaceObs.IsAdded.comp R (r₂ := rT) rT.injective
      (fun x => (hls x).1) (fun x => (hls x).2)
      (ActObs.isAdded_prodW R pin b.1 b.2) hadd
    have Rr := FaceObs.IsAdded.comp R
      (r₂ := prodIdx ρ.subAtlasB.index d' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
      (FaceObs.prodIdx_injective _ _ _ _)
      (FaceObs.prod_label ρ.augData pin' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
      (FaceObs.prod_seed ρ.augData pin' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
      (ActObs.isAdded_vt R _ β hβo)
      (ActObs.isAdded_prodW R pin' (bundleKappa ρ g hg U b.1) (bundleKappa ρ g hg V b.2))
    exact ActObs.isAdded_unique_eq R (funext fun c => (eq_of_heq (hidx c)).trans (by rw [hβi])) L Rr
  exact key _ hps (faceObsApp ρ g hg T (prodStratum Dk.X d b.1 b.2))
    (bundleClosedIso ρ g hg T (le_refl (prodStratum Dk.X d b.1 b.2))).idx
    (faceObsApp_isAdded ρ g hg T (prodStratum Dk.X d b.1 b.2))
    (bundleClosedIso_label_seed ρ g hg T (le_refl (prodStratum Dk.X d b.1 b.2)))
    (fun c => by
      have heq := congrArg LabelIso.idx
        (bundleClosedIso_toLabelIso_indep ρ g hg T (prodStratum_mono Dk.X d (le_refl b.1) (le_refl b.2)))
      exact (heq_of_eq (congrArg (fun f => f _) heq).symm).trans
        (bundleClosedIso_idx_prod ρ g hg d (le_refl b.1) (le_refl b.2) c))

end ObsComm

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
end
