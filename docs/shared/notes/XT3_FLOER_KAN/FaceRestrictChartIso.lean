import ImplicitAtlas.Impl.Full.FA.ResolutionKan.FaceRestrict.Augment
import ImplicitAtlas.Impl.Full.FA.ResolutionKan.FaceRestrict.FModulePullback
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActRel.Transport
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Iso

/-!
# Closed-stratum atlas isomorphisms for face restriction

Given `ρ : ResolutionChainData E A ω m R` and a face inclusion `δ = faceHom g hg : Δ^k → Δ^m`,
constructs the `AugAction.Iso` identifying each closed-stratum atlas `closedA (rawAugData ρ g hg) t h`
with `closedA ρ.augData (t.along δ) (kappa.mono h)`, transports it to `faceSubAtlasBundle ρ g hg`
(`bundleKappa`, `bundleClosedIso`), and proves strict composition laws (`bundleKappa_comp`,
`faceSubAtlasBundle_augData_comp`, `bundleClosedIso_comp`).
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActChart
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActRel
open scoped Classical

section RawChartIso

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]
  (ρ : ResolutionChainData E A ω m R) (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)

private theorem closedStratum_homeo_mem
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u)
    (x : CornerSpace (rawDiag ρ g hg).toFlowCategoryDiagram t u) :
    ((rawSub ρ g hg).atlas t u).baseStrata.level x ≤ ⟨s, h⟩ ↔
      (ρ.subAtlasB.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t u)).baseStrata.level
        (cornerHomeo ρ.pullbackDiagram (δHom g hg) t u x) ≤
      ⟨kappa ρ.pullbackDiagram (δHom g hg) t s,
        (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h⟩ := by
  have h1 := (chartSpace_facts (subEqAtlas ρ) (δHom g hg) t u).2.2.2.1 x
  rw [h1]
  exact (strataEquiv ρ.pullbackDiagram (δHom g hg) t u).symm_apply_le

/-- Homeomorphism between the closed stratum base spaces at `(t, s ≤ u)` and at `(t.along δ, κ s ≤ κ u)`. -/
def faceBaseHomeo
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) :
    ↥(closedStratum ((rawSub ρ g hg).atlas t u).baseStrata ⟨s, h⟩) ≃ₜ
      ↥(closedStratum (ρ.subAtlasB.atlas (t.along (δHom g hg))
          (kappa ρ.pullbackDiagram (δHom g hg) t u)).baseStrata
        ⟨kappa ρ.pullbackDiagram (δHom g hg) t s,
          (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h⟩) where
  toFun x := ⟨cornerHomeo ρ.pullbackDiagram (δHom g hg) t u x.1,
    (closedStratum_homeo_mem ρ g hg t h x.1).mp x.2⟩
  invFun y := ⟨(cornerHomeo ρ.pullbackDiagram (δHom g hg) t u).symm y.1,
    (closedStratum_homeo_mem ρ g hg t h _).mpr (by
      simpa only [Homeomorph.apply_symm_apply] using y.2)⟩
  left_inv x := Subtype.ext ((cornerHomeo ρ.pullbackDiagram (δHom g hg) t u).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((cornerHomeo ρ.pullbackDiagram (δHom g hg) t u).apply_symm_apply y.1)
  continuous_toFun :=
    ((cornerHomeo ρ.pullbackDiagram (δHom g hg) t u).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((cornerHomeo ρ.pullbackDiagram (δHom g hg) t u).symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem finset_eq_image_of_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (I : Finset α) (K : Finset β) (hK : ∀ a, a ∈ I ↔ e a ∈ K) :
    I.image e = K := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [e.injective.mem_finset_image, hK a]

/-- The `AugAction.Iso` identifying `closedA (rawAugData ρ g hg) t h` with
`closedA ρ.augData (t.along δ) (κ h)`. -/
def faceClosedIso
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) :
    letI : ∀ w, Finite ((rawSub ρ g hg).index w) :=
      Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugAction.Iso (closedA (rawAugData ρ g hg) t h)
      (closedA ρ.augData (t.along (δHom g hg))
        ((kappa ρ.pullbackDiagram (δHom g hg) t).monotone h)) := by
  letI : ∀ w, Finite ((rawSub ρ g hg).index w) :=
    Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)
  letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  let ie := idxEquiv (subEqAtlas ρ) (δHom g hg) t u
  have hr := chartSpace_isRestriction (subEqAtlas ρ) (δHom g hg) t u
  have hlab : ∀ a, labelAt (ρ.subAtlasB.atlas (t.along (δHom g hg))
        (kappa ρ.pullbackDiagram (δHom g hg) t u)).atlas.lab (ie a) =
      labelAt ((rawSub ρ g hg).atlas t u).atlas.lab a := hr.2.1
  let zz : ∀ (I : Finset _) (K : Finset _) (_ : ∀ a, a ∈ I ↔ ie a ∈ K),
      ((rawSub ρ g hg).atlas t u).atlas.charts.space I ≃ₜ
        (ρ.subAtlasB.atlas (t.along (δHom g hg))
          (kappa ρ.pullbackDiagram (δHom g hg) t u)).atlas.charts.space K :=
    fun I K hK =>
      (chartSpace (subEqAtlas ρ) (δHom g hg) t u I).trans
        (castSpace _ (finset_eq_image_of_iff ie I K hK))
  have hlev : ∀ I K hK (y : ((rawSub ρ g hg).atlas t u).atlas.charts.space I),
      ((rawSub ρ g hg).atlas t u).chartLevel I y ≤ ⟨s, h⟩ ↔
        (ρ.subAtlasB.atlas (t.along (δHom g hg))
          (kappa ρ.pullbackDiagram (δHom g hg) t u)).chartLevel K (zz I K hK y) ≤
        ⟨kappa ρ.pullbackDiagram (δHom g hg) t s,
          (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h⟩ := by
    intro I K hK y
    change (((rawSub ρ g hg).atlas t u).chartLevel I y).1 ≤ s ↔
      ((ρ.subAtlasB.atlas _ _).chartLevel K (zz I K hK y)).1 ≤
        kappa ρ.pullbackDiagram (δHom g hg) t s
    have h1 := castSpace_level (ρ.subAtlasB.atlas _ _).atlas.charts
      (ρ.subAtlasB.atlas _ _).chartLevel (finset_eq_image_of_iff ie I K hK)
      (chartSpace (subEqAtlas ρ) (δHom g hg) t u I y)
    have h2 := chartSpace_level_val (subEqAtlas ρ) (δHom g hg) t u I y
    show _ ↔ ((ρ.subAtlasB.atlas _ _).chartLevel K (castSpace _ _ _)).1 ≤ _
    rw [h1, h2]
    exact (kappa ρ.pullbackDiagram (δHom g hg) t).le_iff_le.symm
  refine
    { idx := ie
      gam := fun a => gamOf (hlab a)
      obs := fun a => obsOf (hlab a)
      obs_act := fun a x v => obsOf_act (hlab a) x v
      dim_eq := (chartSpace_facts (subEqAtlas ρ) (δHom g hg) t u).2.2.2.2.2.2 ⟨s, h⟩
      chart := fun I K hK =>
        ⟨fun y => ⟨zz I K hK y.1, (hlev I K hK y.1).mp y.2⟩,
          ((zz I K hK).continuous.comp continuous_subtype_val).subtype_mk _⟩
      chart_act := fun I K hK g' x => by
        refine Subtype.ext ?_
        dsimp only [zz, Homeomorph.trans_apply, ContinuousMap.coe_mk]
        let g4 := gamEq (LabelIso.fin
          (L := ((rawSub ρ g hg).atlas t u).atlas.lab)
          (M := (ρ.subAtlasB.atlas _ _).atlas.lab)
          ⟨ie, fun a => gamOf (hlab a), fun a => obsOf (hlab a),
            fun a x v => obsOf_act (hlab a) x v⟩ I K hK) g'
        let g1 := pushGam ((rawSub ρ g hg).atlas t u).atlas.lab
          (ρ.subAtlasB.atlas _ _).atlas.lab ie hlab I g'
        have hact1 := hr.2.2.1 I g' g1 (fun a => pushGam_spec _ _ _ hlab hr.1 I g' a _) x.1
        change castSpace _ (finset_eq_image_of_iff ie I K hK)
            (chartSpace (subEqAtlas ρ) (δHom g hg) t u I
              (((rawSub ρ g hg).atlas t u).atlas.charts.act I g' x.1)) =
          (ρ.subAtlasB.atlas _ _).atlas.charts.act K g4
            (castSpace _ (finset_eq_image_of_iff ie I K hK)
              (chartSpace (subEqAtlas ρ) (δHom g hg) t u I x.1))
        dsimp only [GA.Atlas.toPre] at hact1
        rw [hact1]
        refine castSpace_act _ (finset_eq_image_of_iff ie I K hK) g1 g4 (fun c h₁ h₂ => ?_) _
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
        have hp := pushGam_spec _ _ _ hlab hr.1 I g' ⟨a, ha⟩ h₁
        have hga := gamEq_apply (LabelIso.fin
          (L := ((rawSub ρ g hg).atlas t u).atlas.lab)
          (M := (ρ.subAtlasB.atlas _ _).atlas.lab)
          ⟨ie, fun a => gamOf (hlab a), fun a => obsOf (hlab a),
            fun a x v => obsOf_act (hlab a) x v⟩ I K hK) g' ⟨a, ha⟩
        exact ((heq_of_eq hga).trans (gamOf_heq (hlab a) (g' ⟨a, ha⟩))).trans hp.symm
      chart_coord := fun I K hK a x => by
        apply eq_of_heq
        change HEq ((ρ.subAtlasB.atlas _ _).atlas.charts.coord K ⟨ie a.1, (hK a.1).1 a.2⟩
            (castSpace _ (finset_eq_image_of_iff ie I K hK)
              (chartSpace (subEqAtlas ρ) (δHom g hg) t u I x.1)))
          (obsOf (hlab a.1) (((rawSub ρ g hg).atlas t u).atlas.charts.coord I a x.1))
        have h1 := castSpace_coord (ρ.subAtlasB.atlas _ _).atlas.charts
          (finset_eq_image_of_iff ie I K hK) (ie a.1)
          (Finset.mem_image_of_mem ie a.2) ((hK a.1).1 a.2)
          (chartSpace (subEqAtlas ρ) (δHom g hg) t u I x.1)
        have h2 := hr.2.2.2.1 I a x.1
        exact h1.trans (h2.trans (obsOf_heq (hlab a.1) _).symm)
      chart_reg := fun I K hK x hx => by
        change zz I K hK x.1 ∈ (ρ.subAtlasB.atlas _ _).atlas.charts.reg K
        exact (castSpace_reg _ (finset_eq_image_of_iff ie I K hK) _).2 ((hr.2.2.2.2.2.1 I x.1).1 hx)
      chart_foot := fun I K hK J L hL y x hf => by
        have hf' := (foot_closed ((rawSub ρ g hg).atlas t u)
          ((rawAugData ρ g hg).valid t u) ⟨s, h⟩ I J y x).1 hf
        refine (foot_closed (ρ.subAtlasB.atlas _ _) (ρ.augData.valid _ _)
          ⟨kappa ρ.pullbackDiagram (δHom g hg) t s,
            (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h⟩ K L _ _).2 ?_
        exact (castSpace_foot _ _ (finset_eq_image_of_iff ie I K hK)
          (finset_eq_image_of_iff ie J L hL) _ _).2 ((hr.2.2.2.2.2.2.2.1 I J y.1 x.1).1 hf')
      σ := faceBaseHomeo ρ g hg t h
      inv := fun I K hK =>
        ⟨fun y => ⟨(zz I K hK).symm y.1, (hlev I K hK _).mpr (by
            simpa only [Homeomorph.apply_symm_apply] using y.2)⟩,
          ((zz I K hK).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
      inv_chart := fun I K hK x => Subtype.ext ((zz I K hK).symm_apply_apply x.1)
      chart_inv := fun I K hK y => Subtype.ext ((zz I K hK).apply_symm_apply y.1)
      reg_of := fun I K hK x hx => by
        change x.1 ∈ ((rawSub ρ g hg).atlas t u).atlas.charts.reg I
        exact (hr.2.2.2.2.2.1 I x.1).2 ((castSpace_reg _ (finset_eq_image_of_iff ie I K hK) _).1 hx)
      bd_iff := fun I K hK x => by
        change zz I K hK x.1 ∈ (ρ.subAtlasB.atlas _ _).atlas.charts.bd K ↔
          x.1 ∈ ((rawSub ρ g hg).atlas t u).atlas.charts.bd I
        exact (castSpace_bd _ (finset_eq_image_of_iff ie I K hK) _).trans
          (hr.2.2.2.2.2.2.1 I x.1).symm
      foot_of := fun I K hK J L hL y x hf => by
        have hf' := (foot_closed (ρ.subAtlasB.atlas _ _) (ρ.augData.valid _ _)
          ⟨kappa ρ.pullbackDiagram (δHom g hg) t s,
            (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h⟩ K L _ _).1 hf
        refine (foot_closed ((rawSub ρ g hg).atlas t u)
          ((rawAugData ρ g hg).valid t u) ⟨s, h⟩ I J y x).2 ?_
        exact (hr.2.2.2.2.2.2.2.1 I J y.1 x.1).2
          ((castSpace_foot _ _ (finset_eq_image_of_iff ie I K hK)
            (finset_eq_image_of_iff ie J L hL) _ _).1 hf')
      base := fun h0 x => by
        refine Subtype.ext ?_
        change zz ∅ ∅ h0 (((rawSub ρ g hg).atlas t u).atlas.base x.1) =
          (ρ.subAtlasB.atlas _ _).atlas.base (cornerHomeo ρ.pullbackDiagram (δHom g hg) t u x.1)
        have hbase := hr.2.2.2.2.2.2.2.2.2.2 x.1 (cornerHomeo ρ.pullbackDiagram (δHom g hg) t u x.1) rfl
        exact eq_of_heq ((castSpace_heq _ (finset_eq_image_of_iff ie ∅ ∅ h0) _).trans hbase) }

theorem faceClosedIso_chart_heq
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u)
    (I K) (hK) (y) :
    HEq (((faceClosedIso ρ g hg t h).chart I K hK y).val) y.val :=
  (castSpace_heq _ (finset_eq_image_of_iff _ I K hK) _).trans
    (chartSpace_heq (subEqAtlas ρ) (δHom g hg) t u I y.val)

theorem faceClosedIso_gam_heq
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) (a) (x) :
    HEq ((faceClosedIso ρ g hg t h).gam a x) x :=
  gamOf_heq _ x

theorem faceClosedIso_obs_heq
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) (a) (v) :
    HEq ((faceClosedIso ρ g hg t h).obs a v) v :=
  obsOf_heq _ v

theorem faceClosedIso_idx_slot
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) (a) :
    ((faceClosedIso ρ g hg t h).idx a).1.1 = toSlot (δHom g hg) a.1.1 :=
  rfl

theorem faceClosedIso_idx_snd
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    {s u : (rawDiag ρ g hg).X.Strata t} (h : s ≤ u) (a) :
    HEq ((faceClosedIso ρ g hg t h).idx a).2 a.2 :=
  idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t u a

end RawChartIso

section BundleChartIso

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]

theorem faceSubAtlasBundle_augData_heq (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    HEq (faceSubAtlasBundle ρ g hg).augData (rawAugData ρ g hg) :=
  (faceSubAtlasBundle_props ρ g hg).2.2.2.2

private def strataOrderIsoOfEq {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {D₁ D₂ : EquivariantFlowCategoryDiagram Y Q H} (hD : D₁ = D₂) (t : FlowTriple Q) :
    D₂.X.Strata t ≃o D₁.X.Strata t := by
  subst hD
  exact OrderIso.refl _

/-- Order isomorphism from the strata of the canonical pullback diagram along `faceSemiMap` to the
strata of `ρ.pullbackDiagram` at `t.along (δHom g hg)`. -/
def bundleKappa (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t ≃o
      ρ.pullbackDiagram.X.Strata (t.along (δHom g hg)) :=
  (strataOrderIsoOfEq (diagram_comp E ρ.toSemiMap.toHom g hg) t).trans
    (kappa ρ.pullbackDiagram (δHom g hg) t)

theorem bundleKappa_val (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (s : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t) :
    (bundleKappa ρ g hg t s).1 = alongF (δHom g hg) s.1 := by
  unfold bundleKappa
  generalize diagram_comp E ρ.toSemiMap.toHom g hg = eD
  generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD s ⊢
  subst eD
  rfl

theorem bundleKappa_codim (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    (s : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t) :
    (bundleKappa ρ g hg t s).codim = s.codim := by
  have h := bundleKappa_val ρ g hg t s
  change (bundleKappa ρ g hg t s).1.codim = s.1.codim
  rw [h]
  rfl

private def closedIsoTransport
    {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {D₁ D₂ : EquivariantFlowCategoryDiagram Y Q H} (hD : D₁ = D₂)
    {S₁ : CornerAtlas D₁.toFlowCategoryDiagram} [hF₁ : ∀ w, Finite (S₁.index w)]
    {S₂ : CornerAtlas D₂.toFlowCategoryDiagram} [hF₂ : ∀ w, Finite (S₂.index w)]
    (hS : HEq S₁ S₂)
    {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R} (haug : HEq aug₁ aug₂)
    {X' : Type} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {κ : Type} [DecidableEq κ] [Fintype κ] {e : ℤ} {B : GA.Atlas X' κ e}
    (t : FlowTriple Q) {s u : D₂.X.Strata t} (h : s ≤ u)
    (φ : AugAction.Iso (closedA aug₁ t ((strataOrderIsoOfEq hD t).monotone h)) B) :
    AugAction.Iso (closedA aug₂ t h) B := by
  subst hD
  obtain rfl := eq_of_heq hS
  obtain rfl := Subsingleton.elim hF₁ hF₂
  obtain rfl := eq_of_heq haug
  exact φ

/-- The `AugAction.Iso` from `closedA (faceSubAtlasBundle ρ g hg).augData t h` to
`closedA ρ.augData (t.along δ) ((bundleKappa ρ g hg t).monotone h)`. -/
def bundleClosedIso (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ u) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite
        (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    AugAction.Iso (closedA (faceSubAtlasBundle ρ g hg).augData t h)
      (closedA ρ.augData (t.along (δHom g hg)) ((bundleKappa ρ g hg t).monotone h)) := by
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
    subst eD
    intro h1
    obtain rfl := eq_of_heq h1
    exact HEq.rfl
  exact closedIsoTransport (diagram_comp E ρ.toSemiMap.toHom g hg) hS
    (faceSubAtlasBundle_augData_heq ρ g hg).symm t h
    (faceClosedIso ρ g hg t ((strataOrderIsoOfEq (diagram_comp E ρ.toSemiMap.toHom g hg) t).monotone h))

theorem bundleClosedIso_heq_raw (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ u) :
    HEq (bundleClosedIso ρ g hg t h)
      (faceClosedIso ρ g hg t
        ((strataOrderIsoOfEq (diagram_comp E ρ.toSemiMap.toHom g hg) t).monotone h)) := by
  unfold bundleClosedIso closedIsoTransport
  generalize hD : diagram_comp E ρ.toSemiMap.toHom g hg = eD
  generalize haug : (faceSubAtlasBundle_augData_heq ρ g hg).symm = ea
  revert ea
  generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂ at eD s u h ⊢
  subst eD
  intro ea
  have hS' : (rawSub ρ g hg).toCornerAtlas = (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas := by
    have h1 := (faceSubAtlasBundle_subEq_heq ρ g hg).symm
    exact congrArg EquivariantCornerAtlas.toCornerAtlas (eq_of_heq h1)
  revert ea
  generalize (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas = S₂ at hS'
  subst hS'
  intro ea
  obtain rfl := eq_of_heq ea
  exact HEq.rfl

theorem bundleClosedIso_props (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t}
    (h : s ≤ u) :
    (∀ a, ((bundleClosedIso ρ g hg t h).idx a).1.1 = toSlot (δHom g hg) a.1.1) ∧
    (∀ a, HEq ((bundleClosedIso ρ g hg t h).idx a).2 a.2) ∧
    (∀ a x, HEq ((bundleClosedIso ρ g hg t h).gam a x) x) ∧
    (∀ a v, HEq ((bundleClosedIso ρ g hg t h).obs a v) v) ∧
    (∀ I K hK y, HEq (((bundleClosedIso ρ g hg t h).chart I K hK y).val) y.val) := by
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
    subst eD
    intro h1
    obtain rfl := eq_of_heq h1
    exact HEq.rfl
  have key : ∀ {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
        (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
      (eD : rawDiag ρ g hg = D₂)
      {S₂ : CornerAtlas D₂.toFlowCategoryDiagram} [hF₂ : ∀ w, Finite (S₂.index w)]
      (eS : HEq (rawSub ρ g hg).toCornerAtlas S₂)
      {aug₂ : AugmentationData S₂ R} (eaug : HEq (rawAugData ρ g hg) aug₂)
      (s u : D₂.X.Strata t) (h : s ≤ u)
      (φ : AugAction.Iso (closedA aug₂ t h)
        (closedA ρ.augData (t.along (δHom g hg))
          ((strataOrderIsoOfEq eD t |>.trans (kappa ρ.pullbackDiagram (δHom g hg) t)).monotone h))),
      HEq φ (faceClosedIso ρ g hg t ((strataOrderIsoOfEq eD t).monotone h)) →
      (∀ a, (φ.idx a).1.1 = toSlot (δHom g hg) a.1.1) ∧
      (∀ a, HEq (φ.idx a).2 a.2) ∧
      (∀ a x, HEq (φ.gam a x) x) ∧
      (∀ a v, HEq (φ.obs a v) v) ∧
      (∀ I K hK y, HEq ((φ.chart I K hK y).val) y.val) := by
    intro D₂ eD S₂ hF₂ eS aug₂ eaug s u h φ hφ
    subst eD
    obtain rfl := eq_of_heq eS
    obtain rfl := Subsingleton.elim (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)) hF₂
    obtain rfl := eq_of_heq eaug
    obtain rfl := eq_of_heq hφ
    exact ⟨faceClosedIso_idx_slot ρ g hg t h,
      faceClosedIso_idx_snd ρ g hg t h,
      faceClosedIso_gam_heq ρ g hg t h,
      faceClosedIso_obs_heq ρ g hg t h,
      faceClosedIso_chart_heq ρ g hg t h⟩
  exact key (diagram_comp E ρ.toSemiMap.toHom g hg) hS
    (faceSubAtlasBundle_augData_heq ρ g hg).symm s u h
    (bundleClosedIso ρ g hg t h) (bundleClosedIso_heq_raw ρ g hg t h)

/-! ### Strict composition laws for `bundleKappa`, `faceSubAtlasBundle.augData`, and `bundleClosedIso` -/

theorem alongF_comp {Y₁ Y₂ Y₃ : SemiBase.{0}} {Q : Generators.{0, 0} Y₃}
    (f : SemiBase.Hom Y₂ Y₃) (g : SemiBase.Hom Y₁ Y₂)
    (t : FlowTriple (Generators.pullback (SemiBase.Hom.comp f g) Q))
    (w : FlowFactors t) :
    HEq (alongF f (alongF (P := Generators.pullback f Q) g w))
      (alongF (SemiBase.Hom.comp f g) w) := by
  have hT := flowTriple_along_comp f g t
  have key : ∀ {T₁ T₂ : FlowTriple Q} (eT : T₁ = T₂)
      (w₁ : FlowFactors T₁) (w₂ : FlowFactors T₂),
      w₁.len = w₂.len →
      (∀ i : Fin (w₁.len + 1), HEq (w₁.cut i) (w₂.cut (Fin.cast (by omega) i))) →
      (∀ i : Fin (w₁.len + 1), HEq (w₁.gen i) (w₂.gen (Fin.cast (by omega) i))) →
      HEq w₁ w₂ := by
    intro T₁ T₂ eT w₁ w₂ hlen hcut hgen
    subst eT
    cases w₁; cases w₂
    dsimp only at hlen hcut hgen
    subst hlen
    have ec : _ = _ := funext fun i => eq_of_heq (hcut i)
    subst ec
    have eg : _ = _ := funext fun i => eq_of_heq (hgen i)
    subst eg
    rfl
  refine key hT _ _ rfl (fun i => HEq.rfl) (fun i => ?_)
  dsimp only [alongF, castVertexAt]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

theorem bundleKappa_comp {j : ℕ}
    (ρ : ResolutionChainData E A ω m R)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (h : Fin (k + 1) → Fin (j + 1)) (hh : StrictMono h)
    (ρ' : ResolutionChainData E A ω j R)
    (hf : ρ'.toSemiMap = faceSemiMap ρ.toSemiMap g hg)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ'.toSemiMap h hh).toHom P))
    (s : (ResolutionPullback.diagram E (faceSemiMap ρ'.toSemiMap h hh).toHom).X.Strata t)
    (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
    (ht : HEq t t')
    (s' : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom).X.Strata t')
    (hs : HEq s s') :
    HEq (bundleKappa ρ g hg (cast (by rw [hf]) (t.along (δHom h hh)))
          (cast (by rw [ResolutionAtlasData.pullbackDiagram, hf]) (bundleKappa ρ' h hh t s)))
        (bundleKappa ρ (g ∘ h) (hg.comp hh) t' s') := by
  have hv := bundleKappa_val ρ' h hh t s
  have key : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
      (t₁ : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
      (s₁ : (ResolutionPullback.diagram E (faceSemiMap f₁ h hh).toHom).X.Strata t₁)
      (s₂ : (ResolutionPullback.diagram E f₁.toHom).X.Strata (t₁.along (δHom h hh)))
      (hs₂ : s₂.1 = alongF (δHom h hh) s₁.1)
      (ht₁ : HEq t₁ t') (hs₁ : HEq s₁ s'),
      HEq (bundleKappa ρ g hg (cast (by rw [ef]) (t₁.along (δHom h hh)))
            (cast (by subst ef; rfl) s₂))
          (bundleKappa ρ (g ∘ h) (hg.comp hh) t' s') := by
    intro f₁ ef t₁ s₁ s₂ hs₂ ht₁ hs₁
    subst ef
    obtain rfl := eq_of_heq ht₁
    obtain rfl := eq_of_heq hs₁
    have hT := flowTriple_along_comp (δHom g hg) (δHom h hh) t₁
    have hval1 : HEq (bundleKappa ρ g hg (t₁.along (δHom h hh)) s₂).1
        (alongF (δHom (g ∘ h) (hg.comp hh)) s₁.1) := by
      rw [bundleKappa_val, hs₂]
      exact alongF_comp (δHom g hg) (δHom h hh) t₁ s₁.1
    have hval2 : (bundleKappa ρ (g ∘ h) (hg.comp hh) t₁ s₁).1 =
        alongF (δHom (g ∘ h) (hg.comp hh)) s₁.1 :=
      bundleKappa_val ρ (g ∘ h) (hg.comp hh) t₁ s₁
    have hsub : ∀ {T₁ T₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (eT : T₁ = T₂)
        (a : ρ.pullbackDiagram.X.Strata T₁) (b : ρ.pullbackDiagram.X.Strata T₂),
        HEq a.1 b.1 → HEq a b := by
      intro T₁ T₂ eT a b hab; subst eT; exact heq_of_eq (Subtype.ext (eq_of_heq hab))
    exact hsub hT _ _ (hval1.trans (heq_of_eq hval2.symm))
  exact key hf t s (bundleKappa ρ' h hh t s) hv ht hs

private theorem augmentationData_heq_of_fields
    {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
    {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k) (Generators.pullback f₁.toHom P) H}
    {D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k) (Generators.pullback f₂.toHom P) H}
    (hD : HEq D₁ D₂)
    {S₁ : EquivariantCornerAtlas D₁} {S₂ : EquivariantCornerAtlas D₂} (hS : HEq S₁ S₂)
    [hF₁ : ∀ w, Finite (S₁.index w)] [hF₂ : ∀ w, Finite (S₂.index w)]
    (A₁ : AugmentationData S₁.toCornerAtlas R) (A₂ : AugmentationData S₂.toCornerAtlas R)
    (hi1 : A₁.ident = S₁.identification) (hi2 : A₂.ident = S₂.identification)
    (hbl : ∀ t a, HEq (A₁.baseLabel t a)
      (A₂.baseLabel (cast (by rw [ef]) t)
        (cast (by subst ef; obtain rfl := eq_of_heq hD; obtain rfl := eq_of_heq hS; rfl) a)))
    (hsd : ∀ t a, HEq (A₁.seed t a).val
      (A₂.seed (cast (by rw [ef]) t)
        (cast (by subst ef; obtain rfl := eq_of_heq hD; obtain rfl := eq_of_heq hS; rfl) a)).val) :
    HEq A₁ A₂ := by
  subst ef
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hS
  obtain rfl := Subsingleton.elim hF₁ hF₂
  cases A₁ with
  | mk i1 u1 v1 l1 bl1 sd1 bls1 =>
    cases A₂ with
    | mk i2 u2 v2 l2 bl2 sd2 bls2 =>
      dsimp only at hi1 hi2 hbl hsd
      subst hi1 hi2
      have ebl : bl1 = bl2 := funext fun t => funext fun a => eq_of_heq (hbl t a)
      subst ebl
      have esd : sd1 = sd2 := funext fun t => funext fun a => Subtype.ext (eq_of_heq (hsd t a))
      subst esd
      rfl

theorem faceSubAtlasBundle_augData_comp {j : ℕ}
    (ρ : ResolutionChainData E A ω m R)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (h : Fin (k + 1) → Fin (j + 1)) (hh : StrictMono h)
    (ρ' : ResolutionChainData E A ω j R)
    (hf : ρ'.toSemiMap = faceSemiMap ρ.toSemiMap g hg)
    (hB : HEq ρ'.B (faceSubAtlasBundle ρ g hg).B)
    (hsub : HEq ρ'.subAtlasB (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas)
    (hidx : HEq ρ'.subAtlasB_index (faceSubAtlasBundle ρ g hg).subIndex)
    (hch : HEq ρ'.subAtlasB_chartHomeo (faceSubAtlasBundle ρ g hg).chartHomeo)
    (haug : HEq ρ'.augData (faceSubAtlasBundle ρ g hg).augData) :
    HEq (faceSubAtlasBundle ρ' h hh).augData
      (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).augData := by
  have hsubEq := faceSubAtlasBundle_comp ρ g hg h hh ρ' hf hB hsub hidx hch haug
  have haug1 := faceSubAtlasBundle_augData_heq ρ' h hh
  have haug2 := faceSubAtlasBundle_augData_heq ρ (g ∘ h) (hg.comp hh)
  have hraw_g := faceSubAtlasBundle_augData_heq ρ g hg
  have hraw_sub_1 := faceSubAtlasBundle_subEq_heq ρ' h hh
  have hraw_sub_2 := faceSubAtlasBundle_subEq_heq ρ (g ∘ h) (hg.comp hh)
  have hraw_sub_eq : HEq (rawSub ρ' h hh) (rawSub ρ (g ∘ h) (hg.comp hh)) :=
    hraw_sub_1.symm.trans (hsubEq.trans hraw_sub_2)
  have ef_comp : faceSemiMap ρ'.toSemiMap h hh = faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh) := by
    rw [hf]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh
  have eD1 : HEq (rawDiag ρ' h hh) (rawDiag ρ (g ∘ h) (hg.comp hh)) := by
    have h1 := diagram_comp E ρ'.toSemiMap.toHom h hh
    have h2 := diagram_comp E ρ.toSemiMap.toHom (g ∘ h) (hg.comp hh)
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        (D₁ : EquivariantFlowCategoryDiagram _ (Generators.pullback f₁.toHom P) H)
        (D₂ : EquivariantFlowCategoryDiagram _ (Generators.pullback f₂.toHom P) H),
        D₁ = ResolutionPullback.diagram E f₁.toHom →
        D₂ = ResolutionPullback.diagram E f₂.toHom → HEq D₁ D₂ := by
      intro f₁ f₂ ef D₁ D₂ h1 h2; subst ef h1 h2; exact HEq.rfl
    exact aux ef_comp _ _ h1 h2
  have hS_g : HEq ρ'.subAtlasB (rawSub ρ g hg).toCornerAtlas := by
    have eD2 : ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = rawDiag ρ g hg :=
      (diagram_comp E ρ.toSemiMap.toHom g hg).symm
    have h2 := faceSubAtlasBundle_subEq_heq ρ g hg
    refine hsub.trans ?_
    revert h2
    generalize ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom = D₂' at eD2
    subst eD2; intro h2; obtain rfl := eq_of_heq h2; exact HEq.rfl
  letI : ∀ w, Finite ((rawSub ρ' h hh).index w) :=
    Resolution.subAtlasBFinite (rawB_finite ρ' h hh) (rawIndex ρ' h hh)
  letI : ∀ w, Finite ((rawSub ρ (g ∘ h) (hg.comp hh)).index w) :=
    Resolution.subAtlasBFinite (rawB_finite ρ (g ∘ h) (hg.comp hh)) (rawIndex ρ (g ∘ h) (hg.comp hh))
  have hraw_aug_eq : HEq (rawAugData ρ' h hh) (rawAugData ρ (g ∘ h) (hg.comp hh)) := by
    refine augmentationData_heq_of_fields ef_comp eD1 hraw_sub_eq
      (rawAugData ρ' h hh) (rawAugData ρ (g ∘ h) (hg.comp hh)) rfl rfl (fun t a => ?_) (fun t a => ?_)
    · -- baseLabel
      have hbl_eq : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
          {D₁' : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex j) (Generators.pullback f₁.toHom P) H}
          (hD' : HEq D₁' (rawDiag ρ g hg))
          {S₁' : CornerAtlas D₁'.toFlowCategoryDiagram} [hF₁' : ∀ w, Finite (S₁'.index w)]
          (hS' : HEq S₁' (rawSub ρ g hg).toCornerAtlas)
          (A₁' : AugmentationData S₁' R) (hA' : HEq A₁' (rawAugData ρ g hg))
          (t : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
          (a : S₁'.index (t.along (δHom h hh)))
          (a' : ρ.subAtlasB.index ((cast (by rw [ef]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh) t).along (δHom (g ∘ h) (hg.comp hh)))),
          HEq a a' →
          HEq (A₁'.baseLabel (t.along (δHom h hh)) a)
            (ρ.augData.baseLabel ((cast (by rw [ef]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh) t).along (δHom (g ∘ h) (hg.comp hh))) a') := by
        intro f₁ ef D₁' hD' S₁' hF₁' hS' A₁' hA' t a a' haa'
        subst ef
        obtain rfl := eq_of_heq hD'
        obtain rfl := eq_of_heq hS'
        obtain rfl := Subsingleton.elim hF₁' (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg))
        obtain rfl := eq_of_heq hA'
        have hT := flowTriple_along_comp (δHom g hg) (δHom h hh) t
        have aux : ∀ {T₁ T₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (eT : T₁ = T₂)
            (x : ρ.subAtlasB.index T₁) (y : ρ.subAtlasB.index T₂),
            HEq x y → ρ.augData.baseLabel T₁ x = ρ.augData.baseLabel T₂ y := by
          intro T₁ T₂ eT x y hxy; subst eT; obtain rfl := eq_of_heq hxy; rfl
        exact heq_of_eq (aux hT a a' haa')
      have hD' : HEq ρ'.pullbackDiagram (rawDiag ρ g hg) := by
        have h1 : ρ'.pullbackDiagram = ResolutionPullback.diagram E ρ'.toSemiMap.toHom := rfl
        have h2 := diagram_comp E ρ.toSemiMap.toHom g hg
        have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
            (D₂ : EquivariantFlowCategoryDiagram _ (Generators.pullback f₂.toHom P) H),
            D₂ = ResolutionPullback.diagram E f₂.toHom →
            HEq (ResolutionPullback.diagram E f₁.toHom) D₂ := by
          intro f₁ f₂ ef D₂ h2; subst ef h2; exact HEq.rfl
        exact aux hf _ h2
      letI : ∀ w, Finite (ρ'.subAtlasB.index w) := Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
      exact hbl_eq hf hD' hS_g ρ'.augData (haug.trans hraw_g) t a _ (cast_heq _ a).symm
    · -- seed
      have hsd_eq : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
          {D₁' : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex j) (Generators.pullback f₁.toHom P) H}
          (hD' : HEq D₁' (rawDiag ρ g hg))
          {S₁' : CornerAtlas D₁'.toFlowCategoryDiagram} [hF₁' : ∀ w, Finite (S₁'.index w)]
          (hS' : HEq S₁' (rawSub ρ g hg).toCornerAtlas)
          (A₁' : AugmentationData S₁' R) (hA' : HEq A₁' (rawAugData ρ g hg))
          (t : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
          (a : S₁'.index (t.along (δHom h hh)))
          (a' : ρ.subAtlasB.index ((cast (by rw [ef]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh) t).along (δHom (g ∘ h) (hg.comp hh)))),
          HEq a a' →
          HEq (A₁'.seed (t.along (δHom h hh)) a).val
            (ρ.augData.seed ((cast (by rw [ef]; exact faceSemiMap_comp ρ.toSemiMap g hg h hh) t).along (δHom (g ∘ h) (hg.comp hh))) a').val := by
        intro f₁ ef D₁' hD' S₁' hF₁' hS' A₁' hA' t a a' haa'
        subst ef
        obtain rfl := eq_of_heq hD'
        obtain rfl := eq_of_heq hS'
        obtain rfl := Subsingleton.elim hF₁' (Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg))
        obtain rfl := eq_of_heq hA'
        have hT := flowTriple_along_comp (δHom g hg) (δHom h hh) t
        have aux : ∀ {T₁ T₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (eT : T₁ = T₂)
            (x : ρ.subAtlasB.index T₁) (y : ρ.subAtlasB.index T₂),
            HEq x y → HEq (ρ.augData.seed T₁ x).val (ρ.augData.seed T₂ y).val := by
          intro T₁ T₂ eT x y hxy; subst eT; obtain rfl := eq_of_heq hxy; exact HEq.rfl
        exact aux hT a a' haa'
      have hD' : HEq ρ'.pullbackDiagram (rawDiag ρ g hg) := by
        have h2 := diagram_comp E ρ.toSemiMap.toHom g hg
        have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
            (D₂ : EquivariantFlowCategoryDiagram _ (Generators.pullback f₂.toHom P) H),
            D₂ = ResolutionPullback.diagram E f₂.toHom →
            HEq (ResolutionPullback.diagram E f₁.toHom) D₂ := by
          intro f₁ f₂ ef D₂ h2; subst ef h2; exact HEq.rfl
        exact aux hf _ h2
      letI : ∀ w, Finite (ρ'.subAtlasB.index w) := Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
      exact hsd_eq hf hD' hS_g ρ'.augData (haug.trans hraw_g) t a _ (cast_heq _ a).symm
  exact haug1.trans (hraw_aug_eq.trans haug2.symm)

private theorem atlasMap_props_transfer_f
    {f₁ f₁' : SemiMap (SemiBase.stdSimplex k) Z} (ef₁ : f₁ = f₁')
    {Y₂ : SemiBase.{0}} {f₂ f₂' : SemiBase.Hom Y₂ Z} (ef₂ : f₂ = f₂')
    {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
    [hF₁ : ∀ w, Finite (S₁.index w)]
    {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂).toFlowCategoryDiagram}
    [hF₂ : ∀ w, Finite (S₂.index w)]
    {aug₁ : AugmentationData S₁ R} {aug₂ : AugmentationData S₂ R}
    {t₁ : FlowTriple (Generators.pullback f₁.toHom P)}
    {s₁ u₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁} (h₁ : s₁ ≤ u₁)
    {t₂ : FlowTriple (Generators.pullback f₂ P)}
    {s₂ u₂ : (ResolutionPullback.diagram E f₂).X.Strata t₂} (h₂ : s₂ ≤ u₂)
    {S₁' : CornerAtlas (ResolutionPullback.diagram E f₁'.toHom).toFlowCategoryDiagram}
    [hF₁' : ∀ w, Finite (S₁'.index w)]
    {S₂' : CornerAtlas (ResolutionPullback.diagram E f₂').toFlowCategoryDiagram}
    [hF₂' : ∀ w, Finite (S₂'.index w)]
    {aug₁' : AugmentationData S₁' R} {aug₂' : AugmentationData S₂' R}
    {t₁' : FlowTriple (Generators.pullback f₁'.toHom P)}
    {s₁' u₁' : (ResolutionPullback.diagram E f₁'.toHom).X.Strata t₁'} (h₁' : s₁' ≤ u₁')
    {t₂' : FlowTriple (Generators.pullback f₂' P)}
    {s₂' u₂' : (ResolutionPullback.diagram E f₂').X.Strata t₂'} (h₂' : s₂' ≤ u₂')
    (eS₁ : HEq S₁ S₁') (eaug₁ : HEq aug₁ aug₁') (et₁ : HEq t₁ t₁') (es₁ : HEq s₁ s₁') (eu₁ : HEq u₁ u₁')
    (eS₂ : HEq S₂ S₂') (eaug₂ : HEq aug₂ aug₂') (et₂ : HEq t₂ t₂') (es₂ : HEq s₂ s₂') (eu₂ : HEq u₂ u₂')
    (φ : AtlasMap (closedA aug₁ t₁ h₁) (closedA aug₂ t₂ h₂))
    (ψ : AtlasMap (closedA aug₁' t₁' h₁') (closedA aug₂' t₂' h₂'))
    (hφψ : HEq φ ψ)
    (Pslot : ∀ (a : cornerIndex (ResolutionPullback.diagram E f₁'.toHom).toFlowCategoryDiagram S₁'.index t₁' u₁'),
      CornerSlot t₂')
    (hP : ∀ a, (ψ.idx a).1.1 = Pslot a)
    (hSnd : ∀ a, HEq (ψ.idx a).2 a.2)
    (hGam : ∀ a x, HEq (ψ.gam a x) x)
    (hObs : ∀ a v, HEq (ψ.obs a v) v)
    (hCh : ∀ I K hK y, HEq ((ψ.chart I K hK y).val) y.val) :
    (∀ a, HEq (φ.idx a).1.1
      (Pslot (cast (by subst ef₁; obtain rfl := eq_of_heq eS₁; obtain rfl := eq_of_heq et₁; obtain rfl := eq_of_heq eu₁; rfl) a))) ∧
    (∀ a, HEq (φ.idx a).2 a.2) ∧
    (∀ a x, HEq (φ.gam a x) x) ∧
    (∀ a v, HEq (φ.obs a v) v) ∧
    (∀ I K hK y, HEq ((φ.chart I K hK y).val) y.val) := by
  subst ef₁ ef₂
  obtain rfl := eq_of_heq eS₁
  obtain rfl := eq_of_heq eS₂
  obtain rfl := Subsingleton.elim hF₁ hF₁'
  obtain rfl := Subsingleton.elim hF₂ hF₂'
  obtain rfl := eq_of_heq eaug₁
  obtain rfl := eq_of_heq eaug₂
  obtain rfl := eq_of_heq et₁
  obtain rfl := eq_of_heq et₂
  obtain rfl := eq_of_heq es₁
  obtain rfl := eq_of_heq eu₁
  obtain rfl := eq_of_heq es₂
  obtain rfl := eq_of_heq eu₂
  obtain rfl := eq_of_heq hφψ
  exact ⟨fun a => heq_of_eq (hP a), hSnd, hGam, hObs, hCh⟩

/-- Strict composition law for `bundleClosedIso` under `ActRel.atlasMapComp`. -/
theorem bundleClosedIso_comp {j : ℕ}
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
    {s u : (ResolutionPullback.diagram E (faceSemiMap ρ'.toSemiMap h hh).toHom).X.Strata t}
    (hs : s ≤ u)
    (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
    (ht : HEq t t')
    {s' u' : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom).X.Strata t'}
    (hs' : s' ≤ u') (hss' : HEq s s') (huu' : HEq u u')
    {t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
    (ht₁ : HEq (t.along (δHom h hh)) t₁)
    {s₁ u₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata t₁}
    (hs₁ : s₁ ≤ u₁)
    (hss₁ : HEq (bundleKappa ρ' h hh t s) s₁)
    (huu₁ : HEq (bundleKappa ρ' h hh t u) u₁)
    (φ₁ :
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
      AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hs)
        (closedA (faceSubAtlasBundle ρ g hg).augData t₁ hs₁))
    (hφ₁ :
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
      letI : ∀ w, Finite (ρ'.subAtlasB.index w) :=
        Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
      HEq φ₁ (bundleClosedIso ρ' h hh t hs).toAtlasMap)
    (φ₃ :
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
      letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      AtlasMap (closedA (faceSubAtlasBundle ρ' h hh).augData t hs)
        (closedA ρ.augData (t₁.along (δHom g hg)) ((bundleKappa ρ g hg t₁).monotone hs₁)))
    (hφ₃ :
      letI : ∀ w, Finite ((faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq.index w) :=
        Resolution.subAtlasBFinite (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).B_finite
          (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subIndex
      letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      HEq φ₃ (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' hs').toAtlasMap) :
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ' h hh).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ' h hh).B_finite (faceSubAtlasBundle ρ' h hh).subIndex
    letI : ∀ w, Finite ((faceSubAtlasBundle ρ g hg).subEq.index w) :=
      Resolution.subAtlasBFinite (faceSubAtlasBundle ρ g hg).B_finite (faceSubAtlasBundle ρ g hg).subIndex
    letI : ∀ w, Finite (ρ.subAtlasB.index w) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    ActRel.atlasMapComp φ₁ (bundleClosedIso ρ g hg t₁ hs₁).toAtlasMap = φ₃ := by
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
  have hP1' := bundleClosedIso_props ρ' h hh t hs
  have hP2 := bundleClosedIso_props ρ g hg t₁ hs₁
  have hP3' := bundleClosedIso_props ρ (g ∘ h) (hg.comp hh) t' hs'
  have hP1 := atlasMap_props_transfer_f rfl (congrArg SemiMap.toHom hf).symm hs hs₁
    hs ((bundleKappa ρ' h hh t).monotone hs)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    hsub.symm haug.symm ht₁.symm hss₁.symm huu₁.symm
    φ₁ (bundleClosedIso ρ' h hh t hs).toAtlasMap hφ₁
    (fun a => toSlot (δHom h hh) a.1.1) hP1'.1 hP1'.2.1 hP1'.2.2.1 hP1'.2.2.2.1 hP1'.2.2.2.2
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
  have hKs : HEq (bundleKappa ρ g hg t₁ s₁) (bundleKappa ρ (g ∘ h) (hg.comp hh) t' s') := by
    have h1 := bundleKappa_comp ρ g hg h hh ρ' hf t s t' ht s' hss'
    have h2 : HEq (bundleKappa ρ g hg t₁ s₁)
        (bundleKappa ρ g hg (cast (by rw [hf]) (t.along (δHom h hh)))
          (cast (by rw [ResolutionAtlasData.pullbackDiagram, hf]) (bundleKappa ρ' h hh t s))) := by
      have aux : ∀ {u₁ u₂ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
          (eu : u₁ = u₂)
          {x₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₁}
          {x₂ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₂}
          (ex : HEq x₁ x₂),
          HEq (bundleKappa ρ g hg u₁ x₁) (bundleKappa ρ g hg u₂ x₂) := by
        intro u₁ u₂ eu x₁ x₂ ex; subst eu; obtain rfl := eq_of_heq ex; exact HEq.rfl
      exact aux (eq_of_heq (ht₁.symm.trans (cast_heq _ _).symm))
        (hss₁.symm.trans (cast_heq _ _).symm)
    exact h2.trans h1
  have hKu : HEq (bundleKappa ρ g hg t₁ u₁) (bundleKappa ρ (g ∘ h) (hg.comp hh) t' u') := by
    have h1 := bundleKappa_comp ρ g hg h hh ρ' hf t u t' ht u' huu'
    have h2 : HEq (bundleKappa ρ g hg t₁ u₁)
        (bundleKappa ρ g hg (cast (by rw [hf]) (t.along (δHom h hh)))
          (cast (by rw [ResolutionAtlasData.pullbackDiagram, hf]) (bundleKappa ρ' h hh t u))) := by
      have aux : ∀ {u₁ u₂ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)}
          (eu : u₁ = u₂)
          {x₁ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₁}
          {x₂ : (ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom).X.Strata u₂}
          (ex : HEq x₁ x₂),
          HEq (bundleKappa ρ g hg u₁ x₁) (bundleKappa ρ g hg u₂ x₂) := by
        intro u₁ u₂ eu x₁ x₂ ex; subst eu; obtain rfl := eq_of_heq ex; exact HEq.rfl
      exact aux (eq_of_heq (ht₁.symm.trans (cast_heq _ _).symm))
        (huu₁.symm.trans (cast_heq _ _).symm)
    exact h2.trans h1
  have hP3 := atlasMap_props_transfer_f ef_comp rfl hs ((bundleKappa ρ g hg t₁).monotone hs₁)
    hs' ((bundleKappa ρ (g ∘ h) (hg.comp hh) t').monotone hs')
    hSubC_CA hAugComp ht hss' huu'
    HEq.rfl HEq.rfl (heq_of_eq hT_eq) hKs hKu
    φ₃ (bundleClosedIso ρ (g ∘ h) (hg.comp hh) t' hs').toAtlasMap hφ₃
    (fun a => toSlot (δHom (g ∘ h) (hg.comp hh)) a.1.1)
    hP3'.1 hP3'.2.1 hP3'.2.2.1 hP3'.2.2.2.1 hP3'.2.2.2.2
  refine ActRel.atlasMap_ext (fun a => ?_) (fun a x => ?_) (fun a v => ?_) (fun I K hK hK' y => ?_)
  · -- idx
    apply cornerIndex_ext
    · have h1 := hP1.1 a
      have h2 := hP2.1 (φ₁.idx a)
      have h3 := hP3.1 a
      have hslot : HEq (toSlot (δHom g hg) (φ₁.idx a).1.1)
          (toSlot (δHom (g ∘ h) (hg.comp hh))
            (cast (by subst ef_comp; obtain rfl := eq_of_heq hSubC_CA; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq huu'; rfl) a).1.1) := by
        have aux : ∀ {f₁ : SemiMap (SemiBase.stdSimplex j) Z} (ef : f₁ = faceSemiMap ρ.toSemiMap g hg)
            (t : FlowTriple (Generators.pullback (faceSemiMap f₁ h hh).toHom P))
            (t' : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap (g ∘ h) (hg.comp hh)).toHom P))
            (ht : HEq t t')
            (t₁ : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P))
            (ht₁ : HEq (t.along (δHom h hh)) t₁)
            (x : CornerSlot t) (x' : CornerSlot t') (hxx' : HEq x x')
            (y : CornerSlot t₁) (hy : HEq y (toSlot (δHom h hh) x)),
            HEq (toSlot (δHom g hg) y) (toSlot (δHom (g ∘ h) (hg.comp hh)) x') := by
          intro f₁ ef t t' ht t₁ ht₁ x x' hxx' y hy
          subst ef; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq ht₁
          obtain rfl := eq_of_heq hxx'; obtain rfl := eq_of_heq hy
          have hT := flowTriple_along_comp (δHom g hg) (δHom h hh) t
          have aux2 : ∀ {T₁ T₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : T₁ = T₂)
              (p : CornerSlot T₁) (q : CornerSlot T₂),
              p.pos = q.pos → p.p = q.p → p.q = q.q → HEq p q := by
            intro T₁ T₂ e p q h1 h2 h3; subst e; exact heq_of_eq (CornerSlot.ext h1 h2 h3)
          exact aux2 hT _ _ rfl rfl rfl
        have hax : HEq a.1.1
            (cast (by subst ef_comp; obtain rfl := eq_of_heq hSubC_CA; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq huu'; rfl) a).1.1 := by
          have auxc : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
              {S₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
              {S₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eS : HEq S₁ S₂)
              {t₁ : FlowTriple _} {t₂ : FlowTriple _} (et : HEq t₁ t₂)
              {u₁ : _} {u₂ : _} (eu : HEq u₁ u₂)
              (a : cornerIndex _ S₁.index t₁ u₁),
              HEq a.1.1 (cast (by subst ef; obtain rfl := eq_of_heq eS; obtain rfl := eq_of_heq et; obtain rfl := eq_of_heq eu; rfl) a).1.1 := by
            intro f₁ f₂ ef S₁ S₂ eS t₁ t₂ et u₁ u₂ eu a
            subst ef; obtain rfl := eq_of_heq eS; obtain rfl := eq_of_heq et; obtain rfl := eq_of_heq eu
            exact HEq.rfl
          exact auxc ef_comp hSubC_CA ht huu' a
        exact aux hf t t' ht t₁ ht₁ a.1.1 _ hax (φ₁.idx a).1.1 h1
      exact eq_of_heq ((heq_of_eq h2).trans (hslot.trans h3.symm))
    · exact (hP2.2.1 (φ₁.idx a)).trans ((hP1.2.1 a).trans (hP3.2.1 a).symm)
  · -- gam
    exact (hP2.2.2.1 (φ₁.idx a) (φ₁.gam a x)).trans ((hP1.2.2.1 a x).trans (hP3.2.2.1 a x).symm)
  · -- obs
    exact (hP2.2.2.2.1 (φ₁.idx a) (φ₁.obs a v)).trans ((hP1.2.2.2.1 a v).trans (hP3.2.2.2.1 a v).symm)
  · -- chart
    refine Subtype.ext (eq_of_heq ?_)
    exact (hP2.2.2.2.2 _ K _ _).trans ((hP1.2.2.2.2 I _ _ y).trans (hP3.2.2.2.2 I K hK' y).symm)

end BundleChartIso

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
