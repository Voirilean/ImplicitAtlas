import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Restriction
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Augment

/-!
# Face restriction of atlas and augmentation data (Pardon, Remark 7.5.4 / Prop. 7.5.5)

Promotes the finite subatlas `ρ.subAtlasB` of a `ResolutionChainData` to an
`EquivariantCornerAtlas ρ.pullbackDiagram`, pulls it back along a face inclusion
`δ = faceHom g hg : Δ^k → Δ^m` using `ResolutionPullback.atlas`, and constructs the
pulled-back `AugmentationData` together with strict functoriality (`face_comp`).
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActChart
open scoped Classical

/-- Any strictly monotone map `Fin (m + 1) → Fin (m + 1)` is the identity. -/
theorem strictMono_fin_eq_id {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) (hf : StrictMono f) :
    f = id := by
  funext i
  have hge : ∀ k : Fin (m + 1), k.val ≤ (f k).val := by
    intro k
    induction k using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (f j.castSucc).val < (f j.succ).val := hf j.castSucc_lt_succ
      change j.val ≤ (f j.castSucc).val at ih
      change j.val + 1 ≤ (f j.succ).val
      omega
  have hle : ∀ k : Fin (m + 1), (f k).val ≤ k.val := by
    intro k
    suffices ∀ d : ℕ, ∀ j : Fin (m + 1), m - j.val = d → (f j).val ≤ j.val from
      this (m - k.val) k rfl
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j.val = m := by omega
      have := (f j).isLt
      omega
    | succ d ih =>
      intro j hj
      have hjlt : j.val + 1 < m + 1 := by omega
      let j' : Fin (m + 1) := ⟨j.val + 1, hjlt⟩
      have hlt : (f j).val < (f j').val := hf (show j < j' from Nat.lt_succ_self j.val)
      have hle' : (f j').val ≤ j'.val := ih j' (by change m - (j.val + 1) = d; omega)
      have hj'v : j'.val = j.val + 1 := rfl
      omega
  exact Fin.ext (le_antisymm (hle i) (hge i))

section SubEqAtlas

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m : ℕ} {R : Type} [CommRing R]
  (ρ : ResolutionChainData E A ω m R)

/-- Base index action on `ρ.subAtlasB`, conjugated from `ρ.pullbackAtlas.barAct`. -/
def subBarAct (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (a : ρ.subAtlasB.index t) : ρ.subAtlasB.index (ρ.pullbackDiagram.gen.triple g t) :=
  (ρ.subAtlasB_index _).symm ⟨ρ.pullbackAtlas.barAct g t (ρ.subAtlasB_index t a).val, by
    rw [← ρ.B_invariant g t]
    exact Set.mem_image_of_mem _ (ρ.subAtlasB_index t a).2⟩

theorem subBarAct_val (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (a : ρ.subAtlasB.index t) :
    (ρ.subAtlasB_index _ (subBarAct ρ g t a)).val =
      ρ.pullbackAtlas.barAct g t (ρ.subAtlasB_index t a).val := by
  simp only [subBarAct, Equiv.apply_symm_apply]

theorem subBarAct_one (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (a : ρ.subAtlasB.index t) : HEq (subBarAct ρ 1 t a) a := by
  have key : ∀ (u : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (hu : u = t)
      (b : ρ.subAtlasB.index u),
      HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index t a).val → HEq b a := by
    intro u hu b hb; subst hu
    exact heq_of_eq ((ρ.subAtlasB_index u).injective (Subtype.ext (eq_of_heq hb)))
  refine key _ (ρ.pullbackDiagram.gen.triple_one t) _ ?_
  rw [subBarAct_val]
  exact ρ.pullbackAtlas.barAct_one t (ρ.subAtlasB_index t a).val

theorem subBarAct_mul (g h : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (a : ρ.subAtlasB.index t) :
    HEq (subBarAct ρ (g * h) t a) (subBarAct ρ g _ (subBarAct ρ h t a)) := by
  have key : ∀ (u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (hu : u = v)
      (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
      HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val → HEq b c := by
    intro u v hu b c hbc; subst hu
    exact heq_of_eq ((ρ.subAtlasB_index u).injective (Subtype.ext (eq_of_heq hbc)))
  refine key _ _ (ρ.pullbackDiagram.gen.triple_mul g h t) _ _ ?_
  rw [subBarAct_val, subBarAct_val, subBarAct_val]
  exact ρ.pullbackAtlas.barAct_mul g h t (ρ.subAtlasB_index t a).val

/-- Corner index lift on `ρ.subAtlasB`. -/
def subLift (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t) :
    cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s →
      cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index
        (ρ.pullbackDiagram.gen.triple g t) (ρ.pullbackDiagram.strataAct g s) :=
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  ActChart.idxFun ρ.pullbackAtlas ρ.B ρ.B_invariant ρ.subAtlasB ρ.subAtlasB_index g t s

theorem subLift_inc (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (a : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s) :
    Resolution.incIdx ρ.subAtlasB_index (ρ.pullbackDiagram.gen.triple g t)
        (ρ.pullbackDiagram.strataAct g s) (subLift ρ g t s a) =
      ρ.pullbackAtlas.lift g t s (Resolution.incIdx ρ.subAtlasB_index t s a) :=
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  ActChart.inc_idxFun ρ.pullbackAtlas ρ.B ρ.B_invariant ρ.subAtlasB ρ.subAtlasB_index g t s a

theorem subLift_spec (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (a : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s) :
    IsTranslateSlot ρ.pullbackDiagram.gen g a.1.1 (subLift ρ g t s a).1.1 ∧
      HEq (subLift ρ g t s a).2 (subBarAct ρ g a.1.1.triple a.2) := by
  have hinc := subLift_inc ρ g t s a
  have hslot : (subLift ρ g t s a).1.1 =
      (ρ.pullbackAtlas.lift g t s (Resolution.incIdx ρ.subAtlasB_index t s a)).1.1 :=
    congrArg Subtype.val (Sigma.mk.inj_iff.mp hinc).1
  have hsp := ρ.pullbackAtlas.lift_spec g t s (Resolution.incIdx ρ.subAtlasB_index t s a)
  refine ⟨hslot ▸ hsp.1, ?_⟩
  have htr : (subLift ρ g t s a).1.1.triple = ρ.pullbackDiagram.gen.triple g a.1.1.triple :=
    hslot ▸ ActChart.triple_translate g _ _ hsp.1
  have key : ∀ (u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (hu : u = v)
      (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
      HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val → HEq b c := by
    intro u v hu b c hbc; subst hu
    exact heq_of_eq ((ρ.subAtlasB_index u).injective (Subtype.ext (eq_of_heq hbc)))
  refine key _ _ htr _ _ ?_
  have hval : HEq (ρ.subAtlasB_index _ (subLift ρ g t s a).2).val
      (ρ.pullbackAtlas.lift g t s (Resolution.incIdx ρ.subAtlasB_index t s a)).2 :=
    (Sigma.mk.inj_iff.mp hinc).2
  refine hval.trans (hsp.2.trans ?_)
  rw [subBarAct_val]

theorem subLift_img (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s)) :
    (I.image (Resolution.incIdx ρ.subAtlasB_index t s)).image (ρ.pullbackAtlas.lift g t s) =
      (I.image (subLift ρ g t s)).image
        (Resolution.incIdx ρ.subAtlasB_index (ρ.pullbackDiagram.gen.triple g t)
          (ρ.pullbackDiagram.strataAct g s)) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => (subLift_inc ρ g t s a).symm

/-- Chart action homeomorphism on `ρ.subAtlasB`, conjugated from `ρ.pullbackAtlas.chartAct`. -/
def subChartAct (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s)) :
    (ρ.subAtlasB.atlas t s).atlas.charts.space I ≃ₜ
      (ρ.subAtlasB.atlas (ρ.pullbackDiagram.gen.triple g t)
        (ρ.pullbackDiagram.strataAct g s)).atlas.charts.space (I.image (subLift ρ g t s)) :=
  ((ρ.subAtlasB_chartHomeo t s I).trans
    (ρ.pullbackAtlas.chartAct g t s (I.image (Resolution.incIdx ρ.subAtlasB_index t s)))).trans
    ((castSpace (ρ.pullbackAtlas.atlas (ρ.pullbackDiagram.gen.triple g t)
        (ρ.pullbackDiagram.strataAct g s)).atlas.charts (subLift_img ρ g t s I)).trans
      (ρ.subAtlasB_chartHomeo _ _ (I.image (subLift ρ g t s))).symm)

theorem subChartAct_heq (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s))
    (y : (ρ.subAtlasB.atlas t s).atlas.charts.space I) :
    HEq (ρ.subAtlasB_chartHomeo _ _ (I.image (subLift ρ g t s)) (subChartAct ρ g t s I y))
      (ρ.pullbackAtlas.chartAct g t s (I.image (Resolution.incIdx ρ.subAtlasB_index t s))
        (ρ.subAtlasB_chartHomeo t s I y)) := by
  simp only [subChartAct, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact castSpace_heq _ (subLift_img ρ g t s I) _

private theorem chartHomeo_heq_inj
    {t₁ t₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (ht : t₁ = t₂)
    {s₁ : ρ.pullbackDiagram.X.Strata t₁} {s₂ : ρ.pullbackDiagram.X.Strata t₂} (hs : HEq s₁ s₂)
    {I₁ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₁ s₁)}
    {I₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₂ s₂)}
    (hI : HEq I₁ I₂)
    {y₁ : (ρ.subAtlasB.atlas t₁ s₁).atlas.charts.space I₁}
    {y₂ : (ρ.subAtlasB.atlas t₂ s₂).atlas.charts.space I₂}
    (h : HEq (ρ.subAtlasB_chartHomeo t₁ s₁ I₁ y₁) (ρ.subAtlasB_chartHomeo t₂ s₂ I₂ y₂)) :
    HEq y₁ y₂ := by
  subst ht
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hI
  exact heq_of_eq ((ρ.subAtlasB_chartHomeo t₁ s₁ I₁).injective (eq_of_heq h))

theorem subChartAct_isRestriction (g : H)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t) :
    IsRestriction (ρ.subAtlasB.atlas t s).atlas.toPre
      (ρ.subAtlasB.atlas (ρ.pullbackDiagram.gen.triple g t)
        (ρ.pullbackDiagram.strataAct g s)).atlas.toPre
      (subLift ρ g t s) (fun x y => y.1 = ρ.pullbackDiagram.act g t x.1)
      (subChartAct ρ g t s) := by
  have hr1 := ρ.subAtlasB_isRestriction t s
  have hr2 := ρ.pullbackAtlas.chartAct_isRestriction g t s
  have hr3 := ρ.subAtlasB_isRestriction (ρ.pullbackDiagram.gen.triple g t)
    (ρ.pullbackDiagram.strataAct g s)
  have hlab : ∀ a, labelAt (ρ.subAtlasB.atlas _ _).atlas.lab (subLift ρ g t s a) =
      labelAt (ρ.subAtlasB.atlas t s).atlas.lab a := fun a => by
    have h1 : labelAt (ρ.pullbackAtlas.atlas _ _).atlas.lab
          (Resolution.incIdx ρ.subAtlasB_index _ _ (subLift ρ g t s a)) =
        labelAt (ρ.subAtlasB.atlas _ _).atlas.lab (subLift ρ g t s a) :=
      hr3.2.1 (subLift ρ g t s a)
    rw [subLift_inc] at h1
    exact h1.symm.trans ((hr2.2.1 _).trans (hr1.2.1 a))
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  refine ⟨ActChart.idxFun_injective ρ.pullbackAtlas ρ.B ρ.B_invariant ρ.subAtlasB
      ρ.subAtlasB_index g t s, hlab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I g₁ g₂ hg y
    apply (ρ.subAtlasB_chartHomeo _ _ _).injective
    let g₁' := pushGam (ρ.subAtlasB.atlas t s).atlas.lab (ρ.pullbackAtlas.atlas t s).atlas.lab
      (Resolution.incIdx ρ.subAtlasB_index t s) hr1.2.1 I g₁
    let g₂' := pushGam (ρ.subAtlasB.atlas _ _).atlas.lab (ρ.pullbackAtlas.atlas _ _).atlas.lab
      (Resolution.incIdx ρ.subAtlasB_index _ _) hr3.2.1 (I.image (subLift ρ g t s)) g₂
    have hact1 : ρ.subAtlasB_chartHomeo t s I ((ρ.subAtlasB.atlas t s).atlas.charts.act I g₁ y) =
        (ρ.pullbackAtlas.atlas t s).atlas.charts.act _ g₁' (ρ.subAtlasB_chartHomeo t s I y) :=
      hr1.2.2.1 I g₁ g₁' (fun a => pushGam_spec _ _ _ hr1.2.1 hr1.1 I g₁ a _) y
    have hact3 : ρ.subAtlasB_chartHomeo _ _ _ ((ρ.subAtlasB.atlas _ _).atlas.charts.act _ g₂
          (subChartAct ρ g t s I y)) =
        (ρ.pullbackAtlas.atlas _ _).atlas.charts.act _ g₂'
          (ρ.subAtlasB_chartHomeo _ _ _ (subChartAct ρ g t s I y)) :=
      hr3.2.2.1 _ g₂ g₂' (fun a => pushGam_spec _ _ _ hr3.2.1 hr3.1 _ g₂ a _) _
    dsimp only [GA.Atlas.toPre]
    rw [hact3]
    simp only [subChartAct, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rw [hact1]
    let g₂'' : GA.Gamma (ρ.pullbackAtlas.atlas _ _).atlas.lab
        ((I.image (Resolution.incIdx ρ.subAtlasB_index t s)).image (ρ.pullbackAtlas.lift g t s)) :=
      fun c => cast (congrArg (ρ.pullbackAtlas.atlas _ _).atlas.lab.Γ rfl)
        (g₂' ⟨c.1, (subLift_img ρ g t s I) ▸ c.2⟩)
    have hact2 := hr2.2.2.1 (I.image (Resolution.incIdx ρ.subAtlasB_index t s)) g₁' g₂''
      (fun ⟨c, hc⟩ => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        have h1 := pushGam_spec _ _ _ hr1.2.1 hr1.1 I g₁ ⟨a, ha⟩ hc
        have h2 := pushGam_spec _ _ _ hr3.2.1 hr3.1 (I.image (subLift ρ g t s)) g₂
          ⟨subLift ρ g t s a, Finset.mem_image_of_mem _ ha⟩
          (by
            rw [← subLift_img]
            change Resolution.incIdx ρ.subAtlasB_index _ _ (subLift ρ g t s a) ∈ _
            rw [subLift_inc]
            exact Finset.mem_image_of_mem (ρ.pullbackAtlas.lift g t s) hc)
        have h3 := hg ⟨a, ha⟩
        refine HEq.trans ?_ (h3.trans h1.symm)
        have hgc : HEq (g₂'' ⟨ρ.pullbackAtlas.lift g t s (Resolution.incIdx ρ.subAtlasB_index t s a),
              Finset.mem_image_of_mem (ρ.pullbackAtlas.lift g t s) hc⟩)
            (g₂' ⟨Resolution.incIdx ρ.subAtlasB_index _ _ (subLift ρ g t s a),
              by rw [← subLift_img, subLift_inc]; exact Finset.mem_image_of_mem (ρ.pullbackAtlas.lift g t s) hc⟩) :=
          (cast_heq _ _).trans (gam_congr _ _ g₂' (subLift_inc ρ g t s a).symm _ _)
        exact hgc.trans h2)
      (ρ.subAtlasB_chartHomeo t s I y)
    dsimp only [GA.Atlas.toPre] at hact2
    rw [hact2]
    exact castSpace_act _ (subLift_img ρ g t s I) g₂'' g₂'
      (fun c _ _ => (cast_heq _ _).symm) _
  · intro I a y
    have h3 := hr3.2.2.2.1 (I.image (subLift ρ g t s))
      ⟨subLift ρ g t s a.1, Finset.mem_image_of_mem _ a.2⟩ (subChartAct ρ g t s I y)
    have h2 := hr2.2.2.2.1 (I.image (Resolution.incIdx ρ.subAtlasB_index t s))
      ⟨Resolution.incIdx ρ.subAtlasB_index t s a.1, Finset.mem_image_of_mem _ a.2⟩
      (ρ.subAtlasB_chartHomeo t s I y)
    have h1 := hr1.2.2.2.1 I a y
    refine h3.symm.trans (HEq.trans ?_ (h2.trans h1))
    have hc := castSpace_coord (ρ.pullbackAtlas.atlas _ _).atlas.charts (subLift_img ρ g t s I)
      (ρ.pullbackAtlas.lift g t s (Resolution.incIdx ρ.subAtlasB_index t s a.1))
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ a.2))
      (by rw [← subLift_img]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ a.2))
      (ρ.pullbackAtlas.chartAct g t s _ (ρ.subAtlasB_chartHomeo t s I y))
    refine HEq.trans ?_ hc
    have hsub_app : ρ.subAtlasB_chartHomeo _ _ (I.image (subLift ρ g t s)) (subChartAct ρ g t s I y) =
        castSpace _ (subLift_img ρ g t s I)
          (ρ.pullbackAtlas.chartAct g t s _ (ρ.subAtlasB_chartHomeo t s I y)) :=
      (ρ.subAtlasB_chartHomeo _ _ (I.image (subLift ρ g t s))).apply_symm_apply _
    dsimp only [GA.Atlas.toPre]
    rw [hsub_app]
    exact ActChart.coord_congr _ _ (subLift_inc ρ g t s a.1) _ _ _
  · intro I J hIJ y
    have h1 := hr1.2.2.2.2.1 I J hIJ y
    have h2 := hr2.2.2.2.2.1 _ _ (Finset.image_subset_image hIJ) (ρ.subAtlasB_chartHomeo t s I y)
    have h3 := hr3.2.2.2.2.1 _ _ (Finset.image_subset_image hIJ) (subChartAct ρ g t s I y)
    exact h1.trans (h2.trans ((foot_mem_congr _ (subLift_img ρ g t s I)
      (subLift_img ρ g t s J) (subChartAct_heq ρ g t s I y).symm).trans h3.symm))
  · intro I y
    have h1 := hr1.2.2.2.2.2.1 I y
    have h2 := hr2.2.2.2.2.2.1 _ (ρ.subAtlasB_chartHomeo t s I y)
    have h3 := hr3.2.2.2.2.2.1 _ (subChartAct ρ g t s I y)
    exact h1.trans (h2.trans ((reg_mem_congr _ (subLift_img ρ g t s I)
      (subChartAct_heq ρ g t s I y).symm).trans h3.symm))
  · intro I y
    have h1 := hr1.2.2.2.2.2.2.1 I y
    have h2 := hr2.2.2.2.2.2.2.1 _ (ρ.subAtlasB_chartHomeo t s I y)
    have h3 := hr3.2.2.2.2.2.2.1 _ (subChartAct ρ g t s I y)
    exact h1.trans (h2.trans ((bd_mem_congr _ (subLift_img ρ g t s I)
      (subChartAct_heq ρ g t s I y).symm).trans h3.symm))
  · intro I J y x
    have h1 := hr1.2.2.2.2.2.2.2.1 I J y x
    have h2 := hr2.2.2.2.2.2.2.2.1 _ _ (ρ.subAtlasB_chartHomeo t s J y) (ρ.subAtlasB_chartHomeo t s I x)
    have h3 := hr3.2.2.2.2.2.2.2.1 _ _ (subChartAct ρ g t s J y) (subChartAct ρ g t s I x)
    exact h1.trans (h2.trans ((graph_congr _ _ (subLift_img ρ g t s I)
      (subLift_img ρ g t s J) (subChartAct_heq ρ g t s J y).symm
      (subChartAct_heq ρ g t s I x).symm).trans h3.symm))
  · exact hr2.2.2.2.2.2.2.2.2.1
  · exact hr2.2.2.2.2.2.2.2.2.2.1
  · intro x y hxy
    have h1 := hr1.2.2.2.2.2.2.2.2.2.2 x x rfl
    have h2 := hr2.2.2.2.2.2.2.2.2.2.2 x y hxy
    have h3 := hr3.2.2.2.2.2.2.2.2.2.2 y y rfl
    refine chartHomeo_heq_inj ρ rfl HEq.rfl (heq_of_eq (Finset.image_empty _)) ?_
    refine (subChartAct_heq ρ g t s ∅ _).trans ?_
    have hc : HEq (ρ.pullbackAtlas.chartAct g t s
          ((∅ : Finset _).image (Resolution.incIdx ρ.subAtlasB_index t s))
          (ρ.subAtlasB_chartHomeo t s ∅ ((ρ.subAtlasB.atlas t s).atlas.base x)))
        (ρ.pullbackAtlas.chartAct g t s ∅ ((ρ.pullbackAtlas.atlas t s).atlas.base x)) := by
      have key : ∀ (J : Finset _) (hJ : J = ∅) (z : (ρ.pullbackAtlas.atlas t s).atlas.charts.space J)
          (z' : (ρ.pullbackAtlas.atlas t s).atlas.charts.space ∅), HEq z z' →
          HEq (ρ.pullbackAtlas.chartAct g t s J z) (ρ.pullbackAtlas.chartAct g t s ∅ z') := by
        intro J hJ z z' hz; subst hJ; rw [eq_of_heq hz]
      exact key _ (Finset.image_empty _) _ _ h1
    exact hc.trans (h2.trans h3.symm)

theorem subChartAct_level (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.X.Strata t)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s))
    (y : (ρ.subAtlasB.atlas t s).atlas.charts.space I) :
    ((ρ.subAtlasB.atlas (ρ.pullbackDiagram.gen.triple g t)
        (ρ.pullbackDiagram.strataAct g s)).chartLevel _ (subChartAct ρ g t s I y)).1 =
      ρ.pullbackDiagram.strataAct g ((ρ.subAtlasB.atlas t s).chartLevel I y).1 := by
  rw [ρ.subAtlasB_chartLevel, ρ.subAtlasB_chartLevel]
  have hl := level_congr (ρ.pullbackAtlas.atlas _ _).atlas.charts
    (ρ.pullbackAtlas.atlas _ _).chartLevel (subLift_img ρ g t s I).symm
    (subChartAct_heq ρ g t s I y)
  rw [congrArg Subtype.val hl]
  exact ρ.pullbackAtlas.chartAct_level g t s _ (ρ.subAtlasB_chartHomeo t s I y)

private def toTransSlot {g : H} {t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)}
    {a : CornerSlot t} {b : CornerSlot (ρ.pullbackDiagram.gen.triple g t)}
    (h : IsTranslateSlot ρ.pullbackDiagram.gen g a b) :
    TransSlot (fun z p => ρ.pullbackDiagram.gen.act z g p) a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private def toTransStratum {g : H} {t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)}
    {u : FlowFactors t} {v : FlowFactors (ρ.pullbackDiagram.gen.triple g t)}
    (h : IsTranslateStratum ρ.pullbackDiagram.gen g u v) :
    TransStratum (fun z p => ρ.pullbackDiagram.gen.act z g p) u v :=
  ⟨h.1, h.2.1, fun i j hij => toTransSlot ρ (h.2.2 i j hij)⟩

/-- Promotion of `ρ.subAtlasB` to an `EquivariantCornerAtlas ρ.pullbackDiagram`. -/
def subEqAtlas : EquivariantCornerAtlas ρ.pullbackDiagram where
  toCornerAtlas := ρ.subAtlasB
  identification :=
    letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    ρ.augData.ident
  barAct := subBarAct ρ
  barAct_one := subBarAct_one ρ
  barAct_mul := subBarAct_mul ρ
  strataAct_translate := ρ.pullbackAtlas.strataAct_translate
  lift := subLift ρ
  lift_spec := subLift_spec ρ
  chartAct := subChartAct ρ
  chartAct_isRestriction := subChartAct_isRestriction ρ
  chartAct_level := subChartAct_level ρ
  chartAct_one t s I y := by
    have ht : ρ.pullbackDiagram.gen.triple 1 t = t := ρ.pullbackDiagram.gen.triple_one t
    have hs : HEq (ρ.pullbackDiagram.strataAct 1 s) s := by
      rw [ρ.pullbackDiagram.strataAct_one]; exact cast_heq _ _
    have hI : HEq (I.image (subLift ρ 1 t s)) I := by
      have key : ∀ (t' : FlowTriple _) (ht' : t' = t) (s' : ρ.pullbackDiagram.X.Strata t')
          (hs' : HEq s' s) (f : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s →
            cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t' s'),
          (∀ a, HEq (f a) a) → HEq (I.image f) I := by
        intro t' ht' s' hs' f hf; subst ht'; obtain rfl := eq_of_heq hs'
        exact heq_of_eq (by rw [show f = id from funext fun a => eq_of_heq (hf a), Finset.image_id])
      refine key _ ht _ hs (subLift ρ 1 t s) fun a => ?_
      have hsp := subLift_spec ρ 1 t s a
      have htr : TransSlot (fun z p => ρ.pullbackDiagram.gen.act z 1 p) a.1.1 (subLift ρ 1 t s a).1.1 :=
        toTransSlot ρ hsp.1
      have key2 : ∀ (t' : FlowTriple _) (ht' : t' = t) (s' : ρ.pullbackDiagram.X.Strata t')
          (hs' : HEq s' s)
          (b : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t' s'),
          TransSlot (fun z p => ρ.pullbackDiagram.gen.act z 1 p) a.1.1 b.1.1 →
          HEq b.2 a.2 → HEq b a := by
        intro t' ht' s' hs' b hb1 hb2; subst ht'; obtain rfl := eq_of_heq hs'
        have hid : TransSlot (fun z p => ρ.pullbackDiagram.gen.act z 1 p) a.1.1 a.1.1 := by
          refine ⟨rfl, fun k l h => congrArg (fun x => (a.1.1.pos.emb x).val) (Fin.ext h), ?_, ?_⟩ <;>
            exact Sigma.ext rfl (heq_of_eq (ρ.pullbackDiagram.gen.act_one _ _).symm)
        exact heq_of_eq (cornerIndex_ext b a (hb1.unique hid) hb2)
      exact key2 _ ht _ hs _ htr (hsp.2.trans (subBarAct_one ρ _ a.2))
    refine chartHomeo_heq_inj ρ ht hs hI ?_
    exact (subChartAct_heq ρ 1 t s I y).trans (ρ.pullbackAtlas.chartAct_one t s _ _)
  chartAct_mul g h t s I y := by
    have ht : ρ.pullbackDiagram.gen.triple (g * h) t =
        ρ.pullbackDiagram.gen.triple g (ρ.pullbackDiagram.gen.triple h t) :=
      ρ.pullbackDiagram.gen.triple_mul g h t
    have hs : HEq (ρ.pullbackDiagram.strataAct (g * h) s)
        (ρ.pullbackDiagram.strataAct g (ρ.pullbackDiagram.strataAct h s)) := by
      rw [ρ.pullbackDiagram.strataAct_mul]; exact cast_heq _ _
    have hI : HEq (I.image (subLift ρ (g * h) t s))
        ((I.image (subLift ρ h t s)).image (subLift ρ g _ _)) := by
      rw [Finset.image_image]
      have key : ∀ (t₁ t₂ : FlowTriple _) (ht' : t₁ = t₂)
          (s₁ : ρ.pullbackDiagram.X.Strata t₁) (s₂ : ρ.pullbackDiagram.X.Strata t₂)
          (hs' : HEq s₁ s₂)
          (f₁ : _ → cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₁ s₁)
          (f₂ : _ → cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₂ s₂),
          (∀ a, HEq (f₁ a) (f₂ a)) → HEq (I.image f₁) (I.image f₂) := by
        intro t₁ t₂ ht' s₁ s₂ hs' f₁ f₂ hf; subst ht'; obtain rfl := eq_of_heq hs'
        exact heq_of_eq (Finset.image_congr fun a _ => eq_of_heq (hf a))
      refine key _ _ ht _ _ hs _ _ fun a => ?_
      have h1 := subLift_spec ρ (g * h) t s a
      have h2 := subLift_spec ρ h t s a
      have h3 := subLift_spec ρ g _ _ (subLift ρ h t s a)
      have key2 : ∀ (t₁ t₂ : FlowTriple _) (ht' : t₁ = t₂)
          (s₁ : ρ.pullbackDiagram.X.Strata t₁) (s₂ : ρ.pullbackDiagram.X.Strata t₂)
          (hs' : HEq s₁ s₂)
          (b₁ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₁ s₁)
          (b₂ : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₂ s₂),
          TransSlot (fun z p => ρ.pullbackDiagram.gen.act z (g * h) p) a.1.1 b₁.1.1 →
          TransSlot (fun z p => ρ.pullbackDiagram.gen.act z g p) (subLift ρ h t s a).1.1 b₂.1.1 →
          HEq b₁.2 b₂.2 → HEq b₁ b₂ := by
        intro t₁ t₂ ht' s₁ s₂ hs' b₁ b₂ hb₁ hb₂ h22; subst ht'; obtain rfl := eq_of_heq hs'
        have hcomp : TransSlot (fun z p => ρ.pullbackDiagram.gen.act z (g * h) p) a.1.1 b₂.1.1 := by
          obtain ⟨m1, e1, p1, q1⟩ := toTransSlot ρ h2.1
          obtain ⟨m2, e2, p2, q2⟩ := hb₂
          refine ⟨m2.trans m1, fun k l hkl => (e2 k ⟨k.val, by omega⟩ rfl).trans
            (e1 ⟨k.val, by omega⟩ l hkl), ?_, ?_⟩
          · rw [p2, p1]; exact Sigma.ext rfl (heq_of_eq (ρ.pullbackDiagram.gen.act_mul _ g h _).symm)
          · rw [q2, q1]; exact Sigma.ext rfl (heq_of_eq (ρ.pullbackDiagram.gen.act_mul _ g h _).symm)
        exact heq_of_eq (cornerIndex_ext b₁ b₂ (hb₁.unique hcomp) h22)
      refine key2 _ _ ht _ _ hs _ _ (toTransSlot ρ h1.1) (toTransSlot ρ h3.1) ?_
      have htr := ActChart.triple_translate h _ _ h2.1
      have hbarc : ∀ (u v : FlowTriple _) (e : u = v)
          (x : ρ.subAtlasB.index u) (y : ρ.subAtlasB.index v),
          HEq x y → HEq (subBarAct ρ g u x) (subBarAct ρ g v y) := by
        intro u v e x y hxy; subst e; obtain rfl := eq_of_heq hxy; exact HEq.rfl
      exact h1.2.trans ((subBarAct_mul ρ g h _ a.2).trans
        ((hbarc _ _ htr _ _ h2.2).symm.trans h3.2.symm))
    refine chartHomeo_heq_inj ρ ht hs hI ?_
    refine (subChartAct_heq ρ (g * h) t s I y).trans ?_
    refine (ρ.pullbackAtlas.chartAct_mul g h t s _ (ρ.subAtlasB_chartHomeo t s I y)).trans ?_
    refine HEq.trans ?_ (subChartAct_heq ρ g _ _ (I.image (subLift ρ h t s))
      (subChartAct ρ h t s I y)).symm
    let th := ρ.pullbackDiagram.gen.triple h t
    let sh := ρ.pullbackDiagram.strataAct h s
    have hcongr : ∀ (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index th sh))
        (hJ : J₁ = J₂)
        (z₁ : (ρ.pullbackAtlas.atlas th sh).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas th sh).atlas.charts.space J₂),
        HEq z₁ z₂ →
        HEq (ρ.pullbackAtlas.chartAct g th sh J₁ z₁) (ρ.pullbackAtlas.chartAct g th sh J₂ z₂) := by
      intro J₁ J₂ hJ z₁ z₂ hz; subst hJ; rw [eq_of_heq hz]
    exact hcongr _ _ (subLift_img ρ h t s I) _ _ (subChartAct_heq ρ h t s I y).symm
  chartAct_restr g t s s' h I y hy hz := by
    letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    let tg := ρ.pullbackDiagram.gen.triple g t
    let sg := ρ.pullbackDiagram.strataAct g s
    let sg' := ρ.pullbackDiagram.strataAct g s'
    have hg_le : sg ≤ sg' := ρ.pullbackDiagram.strataAct_mono g h
    have hz' : (ρ.pullbackAtlas.atlas tg sg').chartLevel _
        (ρ.pullbackAtlas.chartAct g t s' _ (ρ.subAtlasB_chartHomeo t s' I y)) ≤ ⟨sg, hg_le⟩ := by
      change ((ρ.pullbackAtlas.atlas tg sg').chartLevel _ _).1 ≤ sg
      rw [ρ.pullbackAtlas.chartAct_level, ← ρ.subAtlasB_chartLevel]
      exact ρ.pullbackDiagram.strataAct_mono g hy
    have hI : (I.image (restrIdx ρ.subAtlasB.index h)).image (subLift ρ g t s) =
        (I.image (subLift ρ g t s')).image (restrIdx ρ.subAtlasB.index hg_le) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      have h1 := subLift_spec ρ g t s (restrIdx ρ.subAtlasB.index h a)
      have h2 := subLift_spec ρ g t s' a
      exact cornerIndex_ext _ _ ((toTransSlot ρ h1.1).unique (toTransSlot ρ h2.1)) (h1.2.trans h2.2.symm)
    refine chartHomeo_heq_inj ρ rfl HEq.rfl (heq_of_eq hI) ?_
    refine (subChartAct_heq ρ g t s _ _).trans ?_
    have hy' : (ρ.pullbackAtlas.atlas t s').chartLevel _ (ρ.subAtlasB_chartHomeo t s' I y) ≤ ⟨s, h⟩ := by
      change ((ρ.pullbackAtlas.atlas t s').chartLevel _ _).1 ≤ s
      rw [← ρ.subAtlasB_chartLevel]; exact hy
    have hre1 : HEq (ρ.subAtlasB_chartHomeo t s _ (ρ.augData.ident.restr t s s' h I ⟨y, hy⟩))
        (ρ.pullbackAtlas.identification.restr t s s' h _
          ⟨ρ.subAtlasB_chartHomeo t s' I y, hy'⟩) :=
      ρ.augData_ident_restr t s s' h I y hy hy'
    have hre2 := ρ.pullbackAtlas.chartAct_restr g t s s' h _
      (ρ.subAtlasB_chartHomeo t s' I y) hy' hz'
    have hz_sub : (ρ.pullbackAtlas.atlas tg sg').chartLevel _
        (ρ.subAtlasB_chartHomeo tg sg' (I.image (subLift ρ g t s')) (subChartAct ρ g t s' I y)) ≤
        ⟨sg, hg_le⟩ := by
      change ((ρ.pullbackAtlas.atlas tg sg').chartLevel _ _).1 ≤ sg
      rw [← ρ.subAtlasB_chartLevel]; exact hz
    have hre3 : HEq (ρ.subAtlasB_chartHomeo tg sg _
          (ρ.augData.ident.restr tg sg sg' hg_le (I.image (subLift ρ g t s'))
            ⟨subChartAct ρ g t s' I y, hz⟩))
        (ρ.pullbackAtlas.identification.restr tg sg sg' hg_le _
          ⟨ρ.subAtlasB_chartHomeo tg sg' (I.image (subLift ρ g t s')) (subChartAct ρ g t s' I y),
            hz_sub⟩) :=
      ρ.augData_ident_restr tg sg sg' hg_le (I.image (subLift ρ g t s'))
        (subChartAct ρ g t s' I y) hz hz_sub
    have hJ : (I.image (restrIdx ρ.subAtlasB.index h)).image (Resolution.incIdx ρ.subAtlasB_index t s) =
        (I.image (Resolution.incIdx ρ.subAtlasB_index t s')).image (restrIdx ρ.pullbackAtlas.index h) := by
      rw [Finset.image_image, Finset.image_image]; rfl
    have hact_c : ∀ (J₁ J₂ : Finset _) (eJ : J₁ = J₂) (z₁ : (ρ.pullbackAtlas.atlas t s).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas t s).atlas.charts.space J₂), HEq z₁ z₂ →
        HEq (ρ.pullbackAtlas.chartAct g t s J₁ z₁) (ρ.pullbackAtlas.chartAct g t s J₂ z₂) := by
      intro J₁ J₂ eJ z₁ z₂ hzz; subst eJ; rw [eq_of_heq hzz]
    have hres_c : ∀ (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index tg sg'))
        (eJ : J₁ = J₂)
        (z₁ : {z : (ρ.pullbackAtlas.atlas tg sg').atlas.charts.space J₁ // (ρ.pullbackAtlas.atlas tg sg').chartLevel J₁ z ≤ ⟨sg, hg_le⟩})
        (z₂ : {z : (ρ.pullbackAtlas.atlas tg sg').atlas.charts.space J₂ // (ρ.pullbackAtlas.atlas tg sg').chartLevel J₂ z ≤ ⟨sg, hg_le⟩}),
        HEq z₁.1 z₂.1 →
        HEq (ρ.pullbackAtlas.identification.restr tg sg sg' hg_le J₁ z₁)
          (ρ.pullbackAtlas.identification.restr tg sg sg' hg_le J₂ z₂) := by
      intro J₁ J₂ eJ z₁ z₂ hzz; subst eJ
      obtain rfl : z₁ = z₂ := Subtype.ext (eq_of_heq hzz); exact HEq.rfl
    exact (hact_c _ _ hJ _ _ hre1).trans (hre2.trans
      ((hres_c _ _ (subLift_img ρ g t s' I) _ _ (subChartAct_heq ρ g t s' I y).symm).trans hre3.symm))
  chartAct_face g T X d d' hk s I y := by
    letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    have hs : ρ.pullbackDiagram.strataAct g (faceStratum ρ.pullbackDiagram.X d s) =
        faceStratum ρ.pullbackDiagram.X d' (ρ.pullbackDiagram.strataAct g s) :=
      pullStrataAct_face A ρ.toSemiMap.toHom g d d' hk s
    have hI : HEq ((I.image (faceIdx ρ.subAtlasB.index d s)).image (subLift ρ g T _))
        ((I.image (subLift ρ g X s)).image (faceIdx ρ.subAtlasB.index d' _)) := by
      rw [Finset.image_image, Finset.image_image]
      refine image_heq hs I _ _ (fun a => ?_) (fun a => ?_)
      · have h1 := toTransSlot ρ (subLift_spec ρ g T _ (faceIdx ρ.subAtlasB.index d s a)).1
        have h2 := toTransSlot ρ (subLift_spec ρ g X s a).1
        exact h1.unique (h2.ofFace d d' hk)
      · have h1 := (subLift_spec ρ g T _ (faceIdx ρ.subAtlasB.index d s a)).2
        have h2 := (subLift_spec ρ g X s a).2
        have hbarc : ∀ (u v : FlowTriple _) (e : u = v)
            (x : ρ.subAtlasB.index u) (y : ρ.subAtlasB.index v),
            HEq x y → HEq (subBarAct ρ g u x) (subBarAct ρ g v y) := by
          intro u v e x y hxy; subst e; obtain rfl := eq_of_heq hxy; exact HEq.rfl
        exact h1.trans ((hbarc _ _ (a.1.1.triple_ofFace d) _ _ (cast_heq _ _)).trans
          (h2.symm.trans (cast_heq _ _).symm))
    refine chartHomeo_heq_inj ρ rfl (heq_of_eq hs) hI ?_
    refine (subChartAct_heq ρ g T _ _ _).trans ?_
    have hf1 := ρ.augData_ident_face d s I y
    have hf2 := ρ.pullbackAtlas.chartAct_face g T X d d' hk s
      (I.image (Resolution.incIdx ρ.subAtlasB_index X s)) (ρ.subAtlasB_chartHomeo X s I y)
    have hf3 := ρ.augData_ident_face d' (ρ.pullbackDiagram.strataAct g s)
      (I.image (subLift ρ g X s)) (subChartAct ρ g X s I y)
    have hJ : (I.image (faceIdx ρ.subAtlasB.index d s)).image (Resolution.incIdx ρ.subAtlasB_index T _) =
        (I.image (Resolution.incIdx ρ.subAtlasB_index X s)).image (faceIdx ρ.pullbackAtlas.index d s) := by
      rw [Finset.image_image, Finset.image_image]
      have key : ∀ (u v : FlowTriple _) (e : u = v) (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
          HEq b c → HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val := by
        intro u v e b c hbc; subst e; obtain rfl := eq_of_heq hbc; exact HEq.rfl
      exact Finset.image_congr fun a _ => cornerIndex_ext _ _ rfl
        ((key _ _ (a.1.1.triple_ofFace d) _ _ (cast_heq _ _)).trans (cast_heq _ _).symm)
    let sf := faceStratum ρ.pullbackDiagram.X d s
    let sg := ρ.pullbackDiagram.strataAct g s
    let Xg := ρ.pullbackDiagram.gen.triple g X
    have hact_c : ∀ (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index T sf))
        (eJ : J₁ = J₂) (z₁ : (ρ.pullbackAtlas.atlas T sf).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas T sf).atlas.charts.space J₂), HEq z₁ z₂ →
        HEq (ρ.pullbackAtlas.chartAct g T sf J₁ z₁) (ρ.pullbackAtlas.chartAct g T sf J₂ z₂) := by
      intro J₁ J₂ eJ z₁ z₂ hzz; subst eJ; rw [eq_of_heq hzz]
    have hfc_c : ∀ (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index Xg sg))
        (eJ : J₁ = J₂) (z₁ : (ρ.pullbackAtlas.atlas Xg sg).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas Xg sg).atlas.charts.space J₂), HEq z₁ z₂ →
        HEq (ρ.pullbackAtlas.identification.face d' sg J₁ z₁)
          (ρ.pullbackAtlas.identification.face d' sg J₂ z₂) := by
      intro J₁ J₂ eJ z₁ z₂ hzz; subst eJ; rw [eq_of_heq hzz]
    exact (hact_c _ _ hJ _ _ hf1).trans (hf2.trans
      ((hfc_c _ _ (subLift_img ρ g X s I) _ _ (subChartAct_heq ρ g X s I y).symm).trans hf3.symm))
  chartAct_prod g T A' B' d d' hk hq sA sB I J y := by
    letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    have hs : ρ.pullbackDiagram.strataAct g (prodStratum ρ.pullbackDiagram.X d sA sB) =
        prodStratum ρ.pullbackDiagram.X d' (ρ.pullbackDiagram.strataAct g sA)
          (ρ.pullbackDiagram.strataAct g sB) :=
      pullStrataAct_prod A ρ.toSemiMap.toHom g d d' hk sA sB
    have hI : HEq (((I.disjSum J).image (prodIdx ρ.subAtlasB.index d sA sB)).image (subLift ρ g T _))
        (((I.image (subLift ρ g A' sA)).disjSum (J.image (subLift ρ g B' sB))).image
          (prodIdx ρ.subAtlasB.index d' _ _)) := by
      rw [disjSum_image_map, Finset.image_image, Finset.image_image]
      refine image_heq hs (I.disjSum J) _ _ ?_ ?_
      · rintro (a | b)
        · exact (toTransSlot ρ (subLift_spec ρ g T _ _).1).unique
            ((toTransSlot ρ (subLift_spec ρ g A' sA a).1).ofLeft d d')
        · exact (toTransSlot ρ (subLift_spec ρ g T _ _).1).unique
            ((toTransSlot ρ (subLift_spec ρ g B' sB b).1).ofRight d d' hk)
      · have hbarc : ∀ (u v : FlowTriple _) (e : u = v)
            (x : ρ.subAtlasB.index u) (y' : ρ.subAtlasB.index v),
            HEq x y' → HEq (subBarAct ρ g u x) (subBarAct ρ g v y') := by
          intro u v e x y' hxy; subst e; obtain rfl := eq_of_heq hxy; exact HEq.rfl
        rintro (a | b)
        · exact (subLift_spec ρ g T _ _).2.trans
            ((hbarc _ _ (a.1.1.triple_ofLeft d) _ _ (cast_heq _ _)).trans
              ((subLift_spec ρ g A' sA a).2.symm.trans (cast_heq _ _).symm))
        · exact (subLift_spec ρ g T _ _).2.trans
            ((hbarc _ _ (b.1.1.triple_ofRight d) _ _ (cast_heq _ _)).trans
              ((subLift_spec ρ g B' sB b).2.symm.trans (cast_heq _ _).symm))
    refine chartHomeo_heq_inj ρ rfl (heq_of_eq hs) hI ?_
    refine (subChartAct_heq ρ g T _ _ _).trans ?_
    have hp1 := ρ.augData_ident_prod d sA sB I J y
    have hp2 := ρ.pullbackAtlas.chartAct_prod g T A' B' d d' hk hq sA sB
      (I.image (Resolution.incIdx ρ.subAtlasB_index A' sA))
      (J.image (Resolution.incIdx ρ.subAtlasB_index B' sB))
      (ρ.subAtlasB_chartHomeo A' sA I y.1, ρ.subAtlasB_chartHomeo B' sB J y.2)
    have hp3 := ρ.augData_ident_prod d' (ρ.pullbackDiagram.strataAct g sA)
      (ρ.pullbackDiagram.strataAct g sB) (I.image (subLift ρ g A' sA))
      (J.image (subLift ρ g B' sB)) (subChartAct ρ g A' sA I y.1, subChartAct ρ g B' sB J y.2)
    have hJ : ((I.disjSum J).image (prodIdx ρ.subAtlasB.index d sA sB)).image
          (Resolution.incIdx ρ.subAtlasB_index T _) =
        ((I.image (Resolution.incIdx ρ.subAtlasB_index A' sA)).disjSum
          (J.image (Resolution.incIdx ρ.subAtlasB_index B' sB))).image
          (prodIdx ρ.pullbackAtlas.index d sA sB) := by
      rw [disjSum_image_map, Finset.image_image, Finset.image_image]
      have key : ∀ (u v : FlowTriple _) (e : u = v) (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
          HEq b c → HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val := by
        intro u v e b c hbc; subst e; obtain rfl := eq_of_heq hbc; exact HEq.rfl
      refine Finset.image_congr fun x _ => ?_
      rcases x with a | b
      · exact cornerIndex_ext _ _ rfl
          ((key _ _ (a.1.1.triple_ofLeft d) _ _ (cast_heq _ _)).trans (cast_heq _ _).symm)
      · exact cornerIndex_ext _ _ rfl
          ((key _ _ (b.1.1.triple_ofRight d) _ _ (cast_heq _ _)).trans (cast_heq _ _).symm)
    let sp := prodStratum ρ.pullbackDiagram.X d sA sB
    let Ag := ρ.pullbackDiagram.gen.triple g A'
    let Bg := ρ.pullbackDiagram.gen.triple g B'
    let sAg := ρ.pullbackDiagram.strataAct g sA
    let sBg := ρ.pullbackDiagram.strataAct g sB
    have hact_c : ∀ (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index T sp))
        (eJ : J₁ = J₂) (z₁ : (ρ.pullbackAtlas.atlas T sp).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas T sp).atlas.charts.space J₂), HEq z₁ z₂ →
        HEq (ρ.pullbackAtlas.chartAct g T sp J₁ z₁) (ρ.pullbackAtlas.chartAct g T sp J₂ z₂) := by
      intro J₁ J₂ eJ z₁ z₂ hzz; subst eJ; rw [eq_of_heq hzz]
    have hpr_c : ∀ (I₁ I₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index Ag sAg))
        (eI : I₁ = I₂)
        (J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index Bg sBg))
        (eJ : J₁ = J₂)
        (z₁ : (ρ.pullbackAtlas.atlas Ag sAg).atlas.charts.space I₁ × (ρ.pullbackAtlas.atlas Bg sBg).atlas.charts.space J₁)
        (z₂ : (ρ.pullbackAtlas.atlas Ag sAg).atlas.charts.space I₂ × (ρ.pullbackAtlas.atlas Bg sBg).atlas.charts.space J₂),
        HEq z₁.1 z₂.1 → HEq z₁.2 z₂.2 →
        HEq (ρ.pullbackAtlas.identification.prod d' sAg sBg I₁ J₁ z₁)
          (ρ.pullbackAtlas.identification.prod d' sAg sBg I₂ J₂ z₂) := by
      intro I₁ I₂ eI J₁ J₂ eJ z₁ z₂ h1 h2; subst eI eJ
      obtain rfl : z₁ = z₂ := Prod.ext (eq_of_heq h1) (eq_of_heq h2); exact HEq.rfl
    exact (hact_c _ _ hJ _ _ hp1).trans (hp2.trans
      ((hpr_c _ _ (subLift_img ρ g A' sA I) _ _ (subLift_img ρ g B' sB J) _ _
        (subChartAct_heq ρ g A' sA I y.1).symm (subChartAct_heq ρ g B' sB J y.2).symm).trans hp3.symm))

end SubEqAtlas

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
end
