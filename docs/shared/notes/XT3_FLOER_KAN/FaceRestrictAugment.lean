import ImplicitAtlas.Impl.Full.FA.ResolutionKan.FaceRestrict.Atlas

/-!
# Face restriction of subatlas and augmentation data

Given `ρ : ResolutionChainData E A ω m R` and a face inclusion `δ = faceHom g hg : Δ^k → Δ^m`,
pulls back `subEqAtlas ρ` along `δ` using `ResolutionPullback.atlas`, establishes all subatlas
compatibility fields (`subAtlasB_*`, `augData`, `augData_ident_*`, `obsLabel`, `cycle`), and
proves strict functoriality (`face_comp`) via `ResolutionPullback.Atlas.atlas_comp`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActChart
open scoped Classical

/-- Face restriction of a `SemiMap (stdSimplex m) Z` along `g : Fin (k + 1) → Fin (m + 1)`. -/
def faceSemiMap {Z : SemiBase.{0}} {k m : ℕ} (f : SemiMap (SemiBase.stdSimplex m) Z)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) : SemiMap (SemiBase.stdSimplex k) Z :=
  f.comp (SemiMap.ofHom (faceHom g hg))

theorem faceSemiMap_toHom {Z : SemiBase.{0}} {k m : ℕ} (f : SemiMap (SemiBase.stdSimplex m) Z)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    (faceSemiMap f g hg).toHom = SemiBase.Hom.comp f.toHom (faceHom g hg) := rfl

theorem faceSemiMap_comp {Z : SemiBase.{0}} {k j m : ℕ} (f : SemiMap (SemiBase.stdSimplex m) Z)
    (g : Fin (j + 1) → Fin (m + 1)) (hg : StrictMono g)
    (h : Fin (k + 1) → Fin (j + 1)) (hh : StrictMono h) :
    faceSemiMap (faceSemiMap f g hg) h hh = faceSemiMap f (g ∘ h) (hg.comp hh) := rfl

section RawPullback

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]
  (ρ : ResolutionChainData E A ω m R) (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)

abbrev δHom : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) := faceHom g hg
abbrev rawDiag := diagram ρ.pullbackDiagram (δHom g hg)
abbrev rawFull := atlas ρ.pullbackAtlas (δHom g hg)
abbrev rawSub := atlas (subEqAtlas ρ) (δHom g hg)

/-- The restricted subatlas index sets `B(δσ, p, q) ⊆ (δ*f*A)(σ, p, q)`. -/
def rawB (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P))) :
    Set ((rawFull ρ g hg).index t) :=
  ρ.B (t.along (δHom g hg))

theorem rawB_finite (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) :
    (rawB ρ g hg t).Finite :=
  ρ.B_finite (t.along (δHom g hg))

theorem rawB_invariant (a : H) (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) :
    (rawFull ρ g hg).barAct a t '' rawB ρ g hg t =
      rawB ρ g hg ((rawDiag ρ g hg).gen.triple a t) := by
  ext x
  simp only [Set.mem_image, rawB]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have htr := triple_along ρ.pullbackDiagram (δHom g hg) a t
    have hbh := barAct_heq ρ.pullbackAtlas (δHom g hg) a t y
    have hmem : ρ.pullbackAtlas.barAct a (t.along (δHom g hg)) y ∈
        ρ.B (ρ.pullbackDiagram.gen.triple a (t.along (δHom g hg))) := by
      rw [← ρ.B_invariant a (t.along (δHom g hg))]
      exact Set.mem_image_of_mem _ hy
    have key : ∀ {u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : u = v)
        (b : ρ.pullbackAtlas.index u) (c : ρ.pullbackAtlas.index v),
        HEq b c → c ∈ ρ.B v → b ∈ ρ.B u := by
      intro u v e b c hbc hc; subst e; rw [eq_of_heq hbc]; exact hc
    exact key htr _ _ hbh hmem
  · intro hx
    have htr := triple_along ρ.pullbackDiagram (δHom g hg) a t
    have hx' : cast (congrArg ρ.pullbackAtlas.index htr) x ∈
        ρ.B (ρ.pullbackDiagram.gen.triple a (t.along (δHom g hg))) := by
      have key : ∀ {u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : u = v)
          (b : ρ.pullbackAtlas.index u), b ∈ ρ.B u → cast (congrArg ρ.pullbackAtlas.index e) b ∈ ρ.B v := by
        intro u v e b hb; subst e; exact hb
      exact key htr x hx
    rw [← ρ.B_invariant a (t.along (δHom g hg))] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    refine ⟨y, hy, ?_⟩
    have hbh := barAct_heq ρ.pullbackAtlas (δHom g hg) a t y
    exact eq_of_heq (hbh.trans ((heq_of_eq hyx).trans (cast_heq _ _)))

/-- Bijection between `(rawSub ρ g hg).index t` and `rawB ρ g hg t`. -/
def rawIndex (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) :
    (rawSub ρ g hg).index t ≃ ↥(rawB ρ g hg t) :=
  ρ.subAtlasB_index (t.along (δHom g hg))

theorem rawIdx_comm (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (a : cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s) :
    Resolution.incIdx ρ.subAtlasB_index (t.along (δHom g hg))
        (kappa ρ.pullbackDiagram (δHom g hg) t s)
        (idxEquiv (subEqAtlas ρ) (δHom g hg) t s a) =
      idxEquiv ρ.pullbackAtlas (δHom g hg) t s (Resolution.incIdx (rawIndex ρ g hg) t s a) := by
  apply cornerIndex_ext
  · rfl
  · have h1 := idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t s a
    have h2 := idxEquiv_heq ρ.pullbackAtlas (δHom g hg) t s (Resolution.incIdx (rawIndex ρ g hg) t s a)
    have htr := toSlot_triple (δHom g hg) a.1.1
    have key : ∀ {u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : u = v)
        (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
        HEq b c → HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val := by
      intro u v e b c hbc; subst e; obtain rfl := eq_of_heq hbc; exact HEq.rfl
    exact (key htr _ _ h1).trans h2.symm

theorem rawIdx_img (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s)) :
    (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s)).image
        (Resolution.incIdx ρ.subAtlasB_index (t.along (δHom g hg))
          (kappa ρ.pullbackDiagram (δHom g hg) t s)) =
      (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)).image
        (idxEquiv ρ.pullbackAtlas (δHom g hg) t s) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => rawIdx_comm ρ g hg t s a

/-- Chart homeomorphism identifying `rawSub` with the subatlas `rawB` of `rawFull`. -/
def rawChartHomeo (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s)) :
    ((rawSub ρ g hg).atlas t s).atlas.charts.space I ≃ₜ
      ((rawFull ρ g hg).atlas t s).atlas.charts.space
        (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) :=
  ((chartSpace (subEqAtlas ρ) (δHom g hg) t s I).trans
    (ρ.subAtlasB_chartHomeo (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)
      (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s)))).trans
    ((castSpace ((ρ.pullbackAtlas.atlas (t.along (δHom g hg))
        (kappa ρ.pullbackDiagram (δHom g hg) t s)).atlas.charts) (rawIdx_img ρ g hg t s I)).trans
      (chartSpace ρ.pullbackAtlas (δHom g hg) t s
        (I.image (Resolution.incIdx (rawIndex ρ g hg) t s))).symm)

theorem rawChartHomeo_heq (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s))
    (y : ((rawSub ρ g hg).atlas t s).atlas.charts.space I) :
    HEq (chartSpace ρ.pullbackAtlas (δHom g hg) t s
          (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y))
      (ρ.subAtlasB_chartHomeo (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)
        (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
        (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)) := by
  simp only [rawChartHomeo, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact castSpace_heq _ (rawIdx_img ρ g hg t s I) _

theorem rawChartHomeo_heq_base (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s))
    (y : ((rawSub ρ g hg).atlas t s).atlas.charts.space I) :
    HEq (rawChartHomeo ρ g hg t s I y)
      (ρ.subAtlasB_chartHomeo (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)
        (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
        (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)) :=
  (chartSpace_heq ρ.pullbackAtlas (δHom g hg) t s _ _).symm.trans (rawChartHomeo_heq ρ g hg t s I y)

theorem rawChartHomeo_isRestriction (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t) :
    IsRestriction ((rawSub ρ g hg).atlas t s).atlas.toPre
      ((rawFull ρ g hg).atlas t s).atlas.toPre
      (Resolution.incIdx (rawIndex ρ g hg) t s) (fun x y => x = y)
      (rawChartHomeo ρ g hg t s) := by
  have hr1 := chartSpace_isRestriction (subEqAtlas ρ) (δHom g hg) t s
  have hr2 := ρ.subAtlasB_isRestriction (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)
  have hr3 := chartSpace_isRestriction ρ.pullbackAtlas (δHom g hg) t s
  have hinj : Function.Injective (Resolution.incIdx (rawIndex ρ g hg) t s) := fun a b hab => by
    have h1 : a.1 = b.1 := (Sigma.mk.inj_iff.mp hab).1
    have h2 : HEq (rawIndex ρ g hg a.1.1.triple a.2).val (rawIndex ρ g hg b.1.1.triple b.2).val :=
      (Sigma.mk.inj_iff.mp hab).2
    refine cornerIndex_ext a b (congrArg Subtype.val h1) ?_
    have heq_t : a.1.1.triple = b.1.1.triple := congrArg (fun x : {x : CornerSlot t // _} => x.1.triple) h1
    have key : ∀ {u v : FlowTriple _} (e : u = v) (x : (rawSub ρ g hg).index u)
        (y : (rawSub ρ g hg).index v),
        HEq (rawIndex ρ g hg u x).val (rawIndex ρ g hg v y).val → HEq x y := by
      intro u v e x y hxy; subst e
      exact heq_of_eq ((rawIndex ρ g hg u).injective (Subtype.ext (eq_of_heq hxy)))
    exact key heq_t a.2 b.2 h2
  have hlab : ∀ a, labelAt ((rawFull ρ g hg).atlas t s).atlas.lab
        (Resolution.incIdx (rawIndex ρ g hg) t s a) =
      labelAt ((rawSub ρ g hg).atlas t s).atlas.lab a := fun a => by
    have h3 := hr3.2.1 (Resolution.incIdx (rawIndex ρ g hg) t s a)
    rw [← rawIdx_comm ρ g hg t s a] at h3
    exact h3.symm.trans ((hr2.2.1 _).trans (hr1.2.1 a))
  refine ⟨hinj, hlab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I g₁ g₂ hg' y
    apply (chartSpace ρ.pullbackAtlas (δHom g hg) t s _).injective
    let g₁' := pushGam ((rawSub ρ g hg).atlas t s).atlas.lab
      ((subEqAtlas ρ).atlas _ _).atlas.lab (idxEquiv (subEqAtlas ρ) (δHom g hg) t s) hr1.2.1 I g₁
    let g₂' := pushGam ((rawFull ρ g hg).atlas t s).atlas.lab
      (ρ.pullbackAtlas.atlas _ _).atlas.lab (idxEquiv ρ.pullbackAtlas (δHom g hg) t s) hr3.2.1
      (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) g₂
    have hact1 := hr1.2.2.1 I g₁ g₁' (fun a => pushGam_spec _ _ _ hr1.2.1 hr1.1 I g₁ a _) y
    have hact3 := hr3.2.2.1 _ g₂ g₂' (fun a => pushGam_spec _ _ _ hr3.2.1 hr3.1 _ g₂ a _)
      (rawChartHomeo ρ g hg t s I y)
    dsimp only [rawSub, rawFull, ResolutionPullback.atlas, cornerAtlas, GA.Atlas.toPre] at hact1 hact3 ⊢
    rw [hact3]
    simp only [rawChartHomeo, Homeomorph.coe_trans, Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [hact1]
    let g₂'' : GA.Gamma (ρ.pullbackAtlas.atlas _ _).atlas.lab
        ((I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s)).image
          (Resolution.incIdx ρ.subAtlasB_index _ _)) :=
      fun c => cast (congrArg (ρ.pullbackAtlas.atlas _ _).atlas.lab.Γ rfl)
        (g₂' ⟨c.1, (rawIdx_img ρ g hg t s I) ▸ c.2⟩)
    have hact2 := hr2.2.2.1 (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s)) g₁' g₂''
      (fun ⟨c, hc⟩ => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        have h1 := pushGam_spec _ _ _ hr1.2.1 hr1.1 I g₁ ⟨a, ha⟩ hc
        have h2 := pushGam_spec _ _ _ hr3.2.1 hr3.1 _ g₂
          ⟨Resolution.incIdx (rawIndex ρ g hg) t s a, Finset.mem_image_of_mem _ ha⟩
          (by
            rw [← rawIdx_img, ← rawIdx_comm ρ g hg t s a]
            exact Finset.mem_image_of_mem (Resolution.incIdx ρ.subAtlasB_index _ _) hc)
        have h3 := hg' ⟨a, ha⟩
        refine HEq.trans ?_ (h3.trans h1.symm)
        have hgc : HEq (g₂'' ⟨Resolution.incIdx ρ.subAtlasB_index _ _ (idxEquiv (subEqAtlas ρ) (δHom g hg) t s a),
              Finset.mem_image_of_mem (Resolution.incIdx ρ.subAtlasB_index _ _) hc⟩)
            (g₂' ⟨idxEquiv ρ.pullbackAtlas (δHom g hg) t s (Resolution.incIdx (rawIndex ρ g hg) t s a),
              by rw [← rawIdx_img, ← rawIdx_comm ρ g hg t s a]; exact Finset.mem_image_of_mem (Resolution.incIdx ρ.subAtlasB_index _ _) hc⟩) :=
          (cast_heq _ _).trans (gam_congr _ _ g₂' (rawIdx_comm ρ g hg t s a) _ _)
        exact hgc.trans h2)
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
    dsimp only [GA.Atlas.toPre] at hact2
    rw [hact2]
    exact castSpace_act _ (rawIdx_img ρ g hg t s I) g₂'' g₂'
      (fun c _ _ => (cast_heq _ _).symm) _
  · intro I a y
    have h3 := hr3.2.2.2.1 (I.image (Resolution.incIdx (rawIndex ρ g hg) t s))
      ⟨Resolution.incIdx (rawIndex ρ g hg) t s a.1, Finset.mem_image_of_mem _ a.2⟩
      (rawChartHomeo ρ g hg t s I y)
    have h2 := hr2.2.2.2.1 (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
      ⟨idxEquiv (subEqAtlas ρ) (δHom g hg) t s a.1, Finset.mem_image_of_mem _ a.2⟩
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
    have h1 := hr1.2.2.2.1 I a y
    refine h3.symm.trans (HEq.trans ?_ (h2.trans h1))
    have hc := castSpace_coord (ρ.pullbackAtlas.atlas _ _).atlas.charts (rawIdx_img ρ g hg t s I)
      (Resolution.incIdx ρ.subAtlasB_index _ _ (idxEquiv (subEqAtlas ρ) (δHom g hg) t s a.1))
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ a.2))
      (by rw [← rawIdx_img]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ a.2))
      (ρ.subAtlasB_chartHomeo _ _ _ (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y))
    refine HEq.trans ?_ hc
    have hch_app : chartSpace ρ.pullbackAtlas (δHom g hg) t s
          (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y) =
        castSpace _ (rawIdx_img ρ g hg t s I)
          (ρ.subAtlasB_chartHomeo _ _ _ (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)) :=
      (chartSpace ρ.pullbackAtlas (δHom g hg) t s _).apply_symm_apply _
    dsimp only [GA.Atlas.toPre]
    rw [hch_app]
    exact ActChart.coord_congr _ _ (rawIdx_comm ρ g hg t s a.1).symm _ _ _
  · intro I J hIJ y
    have h1 := hr1.2.2.2.2.1 I J hIJ y
    have h2 := hr2.2.2.2.2.1 _ _ (Finset.image_subset_image hIJ)
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
    have h3 := hr3.2.2.2.2.1 _ _ (Finset.image_subset_image hIJ) (rawChartHomeo ρ g hg t s I y)
    exact h1.trans (h2.trans ((foot_mem_congr _ (rawIdx_img ρ g hg t s I)
      (rawIdx_img ρ g hg t s J) (rawChartHomeo_heq ρ g hg t s I y).symm).trans h3.symm))
  · intro I y
    have h1 := hr1.2.2.2.2.2.1 I y
    have h2 := hr2.2.2.2.2.2.1 _ (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
    have h3 := hr3.2.2.2.2.2.1 _ (rawChartHomeo ρ g hg t s I y)
    exact h1.trans (h2.trans ((reg_mem_congr _ (rawIdx_img ρ g hg t s I)
      (rawChartHomeo_heq ρ g hg t s I y).symm).trans h3.symm))
  · intro I y
    have h1 := hr1.2.2.2.2.2.2.1 I y
    have h2 := hr2.2.2.2.2.2.2.1 _ (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
    have h3 := hr3.2.2.2.2.2.2.1 _ (rawChartHomeo ρ g hg t s I y)
    exact h1.trans (h2.trans ((bd_mem_congr _ (rawIdx_img ρ g hg t s I)
      (rawChartHomeo_heq ρ g hg t s I y).symm).trans h3.symm))
  · intro I J y x
    have h1 := hr1.2.2.2.2.2.2.2.1 I J y x
    have h2 := hr2.2.2.2.2.2.2.2.1 _ _ (chartSpace (subEqAtlas ρ) (δHom g hg) t s J y)
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I x)
    have h3 := hr3.2.2.2.2.2.2.2.1 _ _ (rawChartHomeo ρ g hg t s J y) (rawChartHomeo ρ g hg t s I x)
    exact h1.trans (h2.trans ((graph_congr _ _ (rawIdx_img ρ g hg t s I)
      (rawIdx_img ρ g hg t s J) (rawChartHomeo_heq ρ g hg t s J y).symm
      (rawChartHomeo_heq ρ g hg t s I x).symm).trans h3.symm))
  · intro x; exact ⟨x, rfl⟩
  · intro y; exact ⟨y, rfl⟩
  · intro x y hxy
    subst hxy
    have h1 := hr1.2.2.2.2.2.2.2.2.2.2 x (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s x) rfl
    have h2 := hr2.2.2.2.2.2.2.2.2.2.2 (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s x)
      (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s x) rfl
    have h3 := hr3.2.2.2.2.2.2.2.2.2.2 x (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s x) rfl
    have key : ∀ {J₁ J₂ : Finset _} (hJ : J₁ = J₂)
        (z₁ : ((rawFull ρ g hg).atlas t s).atlas.charts.space J₁)
        (z₂ : ((rawFull ρ g hg).atlas t s).atlas.charts.space J₂),
        HEq (chartSpace ρ.pullbackAtlas (δHom g hg) t s J₁ z₁)
            (chartSpace ρ.pullbackAtlas (δHom g hg) t s J₂ z₂) → HEq z₁ z₂ := by
      intro J₁ J₂ hJ z₁ z₂ hz; subst hJ
      exact heq_of_eq ((chartSpace ρ.pullbackAtlas (δHom g hg) t s J₁).injective (eq_of_heq hz))
    refine key (Finset.image_empty _) _ _ ?_
    refine (rawChartHomeo_heq ρ g hg t s ∅ _).trans ?_
    have hc : HEq (ρ.subAtlasB_chartHomeo _ _
          ((∅ : Finset _).image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
          (chartSpace (subEqAtlas ρ) (δHom g hg) t s ∅ (((rawSub ρ g hg).atlas t s).atlas.base x)))
        (ρ.subAtlasB_chartHomeo _ _ ∅
          ((ρ.subAtlasB.atlas _ _).atlas.base (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s x))) := by
      have key2 : ∀ (J : Finset _) (hJ : J = ∅) (z : (ρ.subAtlasB.atlas _ _).atlas.charts.space J)
          (z' : (ρ.subAtlasB.atlas _ _).atlas.charts.space ∅), HEq z z' →
          HEq (ρ.subAtlasB_chartHomeo _ _ J z) (ρ.subAtlasB_chartHomeo _ _ ∅ z') := by
        intro J hJ z z' hz; subst hJ; rw [eq_of_heq hz]
      exact key2 _ (Finset.image_empty _) _ _ h1
    exact hc.trans (h2.trans h3.symm)

theorem rawChartLevel (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s))
    (y : ((rawSub ρ g hg).atlas t s).atlas.charts.space I) :
    (((rawSub ρ g hg).atlas t s).chartLevel I y).1 =
      (((rawFull ρ g hg).atlas t s).chartLevel _ (rawChartHomeo ρ g hg t s I y)).1 := by
  apply (kappa ρ.pullbackDiagram (δHom g hg) t).injective
  have h1 := chartSpace_level_val (subEqAtlas ρ) (δHom g hg) t s I y
  have h2 := chartSpace_level_val ρ.pullbackAtlas (δHom g hg) t s
    (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y)
  change (kappa ρ.pullbackDiagram (δHom g hg) t)
      (((chartAtlas (subEqAtlas ρ) (δHom g hg) t s).chartLevel I y).1) =
    (kappa ρ.pullbackDiagram (δHom g hg) t)
      (((chartAtlas ρ.pullbackAtlas (δHom g hg) t s).chartLevel _ (rawChartHomeo ρ g hg t s I y)).1)
  rw [← h1, ← h2]
  change ((ρ.subAtlasB.atlas _ _).chartLevel _ _).1 = _
  rw [ρ.subAtlasB_chartLevel]
  exact congrArg Subtype.val (level_congr (ρ.pullbackAtlas.atlas _ _).atlas.charts
    (ρ.pullbackAtlas.atlas _ _).chartLevel (rawIdx_img ρ g hg t s I)
    (rawChartHomeo_heq ρ g hg t s I y).symm)

theorem rawOrientData (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))) (s : (rawDiag ρ g hg).X.Strata t) :
    HEq ((rawSub ρ g hg).atlas t s).orientData ((rawFull ρ g hg).atlas t s).orientData := by
  have hbd := (ρ.subAtlasB.baseStrata_eq (t.along (δHom g hg))
      (kappa ρ.pullbackDiagram (δHom g hg) t s)).trans
    (ρ.pullbackAtlas.baseStrata_eq (t.along (δHom g hg))
      (kappa ρ.pullbackDiagram (δHom g hg) t s)).symm
  have hsub := ρ.subAtlasB_orientData (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)
  have key : ∀ {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
      {S S' ι₁ ι₂ κ₁ κ₂ : Type} [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
      [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] {d d' : ℤ}
      (SA₁ : VA.StratifiedAtlas X' S' ι₁ d') (SA₂ : VA.StratifiedAtlas X' S' ι₂ d')
      (hdim : SA₁.baseStrata.dim = SA₂.baseStrata.dim)
      (hor : HEq SA₁.orientData SA₂.orientData)
      (g' : X ≃ₜ X') (φ : S ≃o S') (r₁ : κ₁ ≃ ι₁) (r₂ : κ₂ ≃ ι₂)
      (J₁ : Finset κ₁ → Finset ι₁) (hJ₁ : J₁ = fun I => I.image r₁)
      (J₂ : Finset κ₂ → Finset ι₂) (hJ₂ : J₂ = fun I => I.image r₂) (hd : d = d'),
      HEq (transportAtlas SA₁ g' φ r₁ J₁ hJ₁ hd).orientData
          (transportAtlas SA₂ g' φ r₂ J₂ hJ₂ hd).orientData := by
    intro X X' _ _ _ _ _ _ S S' ι₁ ι₂ κ₁ κ₂ _ _ _ _ _ _ _ _ d d' SA₁ SA₂ hdim hor
      g' φ r₁ r₂ J₁ hJ₁ J₂ hJ₂ hd
    subst hd
    have hO : ∀ {d₁ d₂ : S' → ℤ} (e : d₁ = d₂)
        (O₁ : VA.StratumOrientationData S' d₁) (O₂ : VA.StratumOrientationData S' d₂),
        HEq O₁ O₂ →
        HEq ({ line := fun s => O₁.line (φ s)
               coboundary := fun {_ _} h => O₁.coboundary (φ.monotone h)
               coboundary_odd := fun {_ _} h => O₁.coboundary_odd (φ.monotone h) } :
              VA.StratumOrientationData S (fun s => d₁ (φ s)))
            ({ line := fun s => O₂.line (φ s)
               coboundary := fun {_ _} h => O₂.coboundary (φ.monotone h)
               coboundary_odd := fun {_ _} h => O₂.coboundary_odd (φ.monotone h) } :
              VA.StratumOrientationData S (fun s => d₂ (φ s))) := by
      intro d₁ d₂ e O₁ O₂ ho; subst e; obtain rfl := eq_of_heq ho; exact HEq.rfl
    exact hO hdim SA₁.orientData SA₂.orientData hor
  exact key (ρ.subAtlasB.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s))
    (ρ.pullbackAtlas.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s))
    (congrArg VA.Stratification.dim hbd) hsub
    (cornerHomeo ρ.pullbackDiagram (δHom g hg) t s)
    (strataEquiv ρ.pullbackDiagram (δHom g hg) t s)
    (idxEquiv (subEqAtlas ρ) (δHom g hg) t s)
    (idxEquiv ρ.pullbackAtlas (δHom g hg) t s)
    _ rfl _ rfl (cornerDim_eq ρ.pullbackDiagram (δHom g hg) t s)

/-- Augmentation data on `rawSub ρ g hg` pulled back from `ρ.augData`. -/
def rawAugData :
    letI : ∀ t, Finite ((rawSub ρ g hg).index t) :=
      Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)
    AugmentedFlow.AugmentationData (rawSub ρ g hg).toCornerAtlas R :=
  letI : ∀ t, Finite ((rawSub ρ g hg).index t) :=
    Resolution.subAtlasBFinite (rawB_finite ρ g hg) (rawIndex ρ g hg)
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  { ident := (rawSub ρ g hg).identification
    valid := fun _ _ s => ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.cl_valid _ s
    units := fun t u i => by
      have hlab := (chartSpace_isRestriction (subEqAtlas ρ) (δHom g hg) t u).2.1 i
      have hu := ρ.augData.units (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t u)
        (idxEquiv (subEqAtlas ρ) (δHom g hg) t u i)
      exact (congrArg (fun l : IndexLabel =>
        letI := l.finiteGroup
        IsUnit (Fintype.card l.Γ : R)) hlab).mp hu
    restrValid := fun t _ u v _ h =>
      ResolutionExistence.closed_range _ _ _
        ((rawSub ρ g hg).identification.restr_isRestriction t v u h)
        (ResolutionExistence.covers_closed _ _ (GA.isSubatlas_univ _))
    faceValid := fun d _ u _ =>
      ResolutionExistence.closed_range _ _ _
        ((rawSub ρ g hg).identification.face_isRestriction d u)
        (GA.isSubatlas_univ _)
    baseLabel := fun t a => ρ.augData.baseLabel (t.along (δHom g hg)) a
    baseLabel_spec := fun t u c => by
      have h1 := (chartSpace_isRestriction (subEqAtlas ρ) (δHom g hg) t u).2.1 c
      have h2 := ρ.augData.baseLabel_spec (t.along (δHom g hg))
        (kappa ρ.pullbackDiagram (δHom g hg) t u) (idxEquiv (subEqAtlas ρ) (δHom g hg) t u c)
      have htr := toSlot_triple (δHom g hg) c.1.1
      have key : ∀ {x y : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : x = y)
          (a : ρ.subAtlasB.index x) (b : ρ.subAtlasB.index y),
          HEq a b → ρ.augData.baseLabel x a = ρ.augData.baseLabel y b := by
        intro x y e a b hab; subst e; rw [eq_of_heq hab]
      exact h1.symm.trans (h2.trans (key htr _ _ (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t u c)))
    seed := fun t a => ρ.augData.seed (t.along (δHom g hg)) a }

theorem rawIdent_restr (t : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P)))
    (s s' : (rawDiag ρ g hg).X.Strata t) (h : s ≤ s')
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s'))
    (y : ((rawSub ρ g hg).atlas t s').atlas.charts.space I)
    (hy : ((rawSub ρ g hg).atlas t s').chartLevel I y ≤ ⟨s, h⟩)
    (hy' : ((rawFull ρ g hg).atlas t s').chartLevel _ (rawChartHomeo ρ g hg t s' I y) ≤ ⟨s, h⟩) :
    HEq (rawChartHomeo ρ g hg t s _ ((rawSub ρ g hg).identification.restr t s s' h I ⟨y, hy⟩))
      ((rawFull ρ g hg).identification.restr t s s' h _ ⟨rawChartHomeo ρ g hg t s' I y, hy'⟩) := by
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have h1 := rawChartHomeo_heq_base ρ g hg t s _ ((rawSub ρ g hg).identification.restr t s s' h I ⟨y, hy⟩)
  have h2 := restrChart_heq (subEqAtlas ρ) (δHom g hg) t s s' h I ⟨y, hy⟩
  have h3 := restrChart_heq ρ.pullbackAtlas (δHom g hg) t s s' h _
    ⟨rawChartHomeo ρ g hg t s' I y, hy'⟩
  have h4 := ρ.augData_ident_restr (t.along (δHom g hg))
    (kappa ρ.pullbackDiagram (δHom g hg) t s) (kappa ρ.pullbackDiagram (δHom g hg) t s')
    ((kappa ρ.pullbackDiagram (δHom g hg) t).monotone h)
    (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s'))
    (chartSpace (subEqAtlas ρ) (δHom g hg) t s' I y)
    (by
      have hl := chartSpace_level_val (subEqAtlas ρ) (δHom g hg) t s' I y
      change (((subEqAtlas ρ).atlas _ _).chartLevel _ _).1 ≤ _
      rw [hl]
      exact (kappa ρ.pullbackDiagram (δHom g hg) t).monotone hy)
    (by
      have hl := chartSpace_level_val (subEqAtlas ρ) (δHom g hg) t s' I y
      change ((ρ.pullbackAtlas.atlas _ _).chartLevel _ _).1 ≤ _
      rw [← ρ.subAtlasB_chartLevel]
      change (((subEqAtlas ρ).atlas _ _).chartLevel _ _).1 ≤ _
      rw [hl]
      exact (kappa ρ.pullbackDiagram (δHom g hg) t).monotone hy)
  have hsub_c : ∀ {J₁ J₂ : Finset _} (hJ : J₁ = J₂)
      (z₁ : (ρ.subAtlasB.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)).atlas.charts.space J₁)
      (z₂ : (ρ.subAtlasB.atlas (t.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) t s)).atlas.charts.space J₂),
      HEq z₁ z₂ → HEq (ρ.subAtlasB_chartHomeo _ _ J₁ z₁) (ρ.subAtlasB_chartHomeo _ _ J₂ z₂) := by
    intro J₁ J₂ hJ z₁ z₂ hz; subst hJ; rw [eq_of_heq hz]
  have hJ1 : (I.image (restrIdx (rawSub ρ g hg).index h)).image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s) =
      (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s')).image
        (restrIdx ρ.subAtlasB.index ((kappa ρ.pullbackDiagram (δHom g hg) t).monotone h)) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => cornerIndex_ext _ _ rfl
      ((idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t s _).trans
        (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) t s' a).symm)
  let td := t.along (δHom g hg)
  let ks := kappa ρ.pullbackDiagram (δHom g hg) t s
  let ks' := kappa ρ.pullbackDiagram (δHom g hg) t s'
  let kh := (kappa ρ.pullbackDiagram (δHom g hg) t).monotone h
  have hres_c : ∀ {J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index td ks')}
      (hJ : J₁ = J₂)
      (z₁ : (ρ.pullbackAtlas.atlas td ks').atlas.charts.space J₁)
      (hz₁ : (ρ.pullbackAtlas.atlas td ks').chartLevel J₁ z₁ ≤ ⟨ks, kh⟩)
      (z₂ : (ρ.pullbackAtlas.atlas td ks').atlas.charts.space J₂)
      (hz₂ : (ρ.pullbackAtlas.atlas td ks').chartLevel J₂ z₂ ≤ ⟨ks, kh⟩),
      HEq z₁ z₂ →
      HEq (ρ.pullbackAtlas.identification.restr td ks ks' kh J₁ ⟨z₁, hz₁⟩)
        (ρ.pullbackAtlas.identification.restr td ks ks' kh J₂ ⟨z₂, hz₂⟩) := by
    intro J₁ J₂ hJ z₁ hz₁ z₂ hz₂ hz; subst hJ; obtain rfl := eq_of_heq hz; exact HEq.rfl
  exact h1.trans ((hsub_c hJ1 _ _ h2).trans (h4.trans ((hres_c (rawIdx_img ρ g hg t s' I)
    (ρ.subAtlasB_chartHomeo td ks' (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s'))
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s' I y)) _
    (chartSpace ρ.pullbackAtlas (δHom g hg) t s'
      (I.image (Resolution.incIdx (rawIndex ρ g hg) t s')) (rawChartHomeo ρ g hg t s' I y)) _
    (rawChartHomeo_heq ρ g hg t s' I y).symm).trans
    (h3.symm.trans (chartSpace_heq ρ.pullbackAtlas (δHom g hg) t s _ _)))))

theorem rawIdent_face {T U : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))}
    (d : FaceDatum T U) (s : (rawDiag ρ g hg).X.Strata U)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index U s))
    (y : ((rawSub ρ g hg).atlas U s).atlas.charts.space I) :
    HEq (rawChartHomeo ρ g hg T (faceStratum (rawDiag ρ g hg).X d s) _
          ((rawSub ρ g hg).identification.face d s I y))
      ((rawFull ρ g hg).identification.face d s _ (rawChartHomeo ρ g hg U s I y)) := by
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have h1 := rawChartHomeo_heq_base ρ g hg T (faceStratum (rawDiag ρ g hg).X d s) _
    ((rawSub ρ g hg).identification.face d s I y)
  have h2 := faceChart_heq' (subEqAtlas ρ) (δHom g hg) d s I y
  have h3 := faceChart_heq' ρ.pullbackAtlas (δHom g hg) d s
    (I.image (Resolution.incIdx (rawIndex ρ g hg) U s)) (rawChartHomeo ρ g hg U s I y)
  have h4 := ρ.augData_ident_face (d.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s)
    (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U s))
    (chartSpace (subEqAtlas ρ) (δHom g hg) U s I y)
  have hks := kappa_faceStratum (E := ρ.pullbackDiagram) (δHom g hg) d s
  have hJ : HEq ((I.image (faceIdx (rawSub ρ g hg).index d s)).image
        (idxEquiv (subEqAtlas ρ) (δHom g hg) T (faceStratum (rawDiag ρ g hg).X d s)))
      ((I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U s)).image
        (faceIdx ρ.subAtlasB.index (d.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s))) := by
    rw [Finset.image_image, Finset.image_image]
    refine image_heq hks I _ _ (fun a => toSlot_ofFace (δHom g hg) d a.1.1) (fun a => ?_)
    exact (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) T _ _).trans
      ((cast_heq _ _).trans ((idxEquiv_heq (subEqAtlas ρ) (δHom g hg) U s a).symm.trans (cast_heq _ _).symm))
  have hsub_c : ∀ {s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))} (hs : s₁ = s₂)
      {J₁ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index _ s₁)}
      {J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index _ s₂)}
      (hJ' : HEq J₁ J₂)
      (z₁ : (ρ.subAtlasB.atlas _ s₁).atlas.charts.space J₁)
      (z₂ : (ρ.subAtlasB.atlas _ s₂).atlas.charts.space J₂),
      HEq z₁ z₂ → HEq (ρ.subAtlasB_chartHomeo _ s₁ J₁ z₁) (ρ.subAtlasB_chartHomeo _ s₂ J₂ z₂) := by
    intro s₁ s₂ hs J₁ J₂ hJ' z₁ z₂ hz; subst hs; obtain rfl := eq_of_heq hJ'; rw [eq_of_heq hz]
  have hfc_c : ∀ {J₁ J₂ : Finset _} (hJ' : J₁ = J₂)
      (z₁ : (ρ.pullbackAtlas.atlas (U.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s)).atlas.charts.space J₁)
      (z₂ : (ρ.pullbackAtlas.atlas (U.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s)).atlas.charts.space J₂),
      HEq z₁ z₂ →
      HEq (ρ.pullbackAtlas.identification.face (d.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s) J₁ z₁)
        (ρ.pullbackAtlas.identification.face (d.along (δHom g hg)) (kappa ρ.pullbackDiagram (δHom g hg) U s) J₂ z₂) := by
    intro J₁ J₂ hJ' z₁ z₂ hz; subst hJ'; rw [eq_of_heq hz]
  exact h1.trans ((hsub_c hks hJ _ _ h2).trans (h4.trans
    ((hfc_c (rawIdx_img ρ g hg U s I) _ _ (rawChartHomeo_heq ρ g hg U s I y).symm).trans
      (h3.symm.trans (chartSpace_heq ρ.pullbackAtlas (δHom g hg) T _ _ _)))))

theorem rawIdent_prod {T U V : FlowTriple (Generators.pullback (δHom g hg)
    (Generators.pullback ρ.toSemiMap.toHom P))}
    (d : ProdDatum T U V)
    (sU : (rawDiag ρ g hg).X.Strata U) (sV : (rawDiag ρ g hg).X.Strata V)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index U sU))
    (J : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index V sV))
    (y : ((rawSub ρ g hg).atlas U sU).atlas.charts.space I ×
      ((rawSub ρ g hg).atlas V sV).atlas.charts.space J) :
    HEq (rawChartHomeo ρ g hg T (prodStratum (rawDiag ρ g hg).X d sU sV) _
          ((rawSub ρ g hg).identification.prod d sU sV I J y))
      ((rawFull ρ g hg).identification.prod d sU sV _ _
        (rawChartHomeo ρ g hg U sU I y.1, rawChartHomeo ρ g hg V sV J y.2)) := by
  letI : ∀ u, Finite (ρ.subAtlasB.index u) := Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have h1 := rawChartHomeo_heq_base ρ g hg T (prodStratum (rawDiag ρ g hg).X d sU sV) _
    ((rawSub ρ g hg).identification.prod d sU sV I J y)
  have h2 := prodChart_heq' (subEqAtlas ρ) (δHom g hg) d sU sV I J y
  have h3 := prodChart_heq' ρ.pullbackAtlas (δHom g hg) d sU sV
    (I.image (Resolution.incIdx (rawIndex ρ g hg) U sU))
    (J.image (Resolution.incIdx (rawIndex ρ g hg) V sV))
    (rawChartHomeo ρ g hg U sU I y.1, rawChartHomeo ρ g hg V sV J y.2)
  have h4 := ρ.augData_ident_prod (d.along (δHom g hg))
    (kappa ρ.pullbackDiagram (δHom g hg) U sU) (kappa ρ.pullbackDiagram (δHom g hg) V sV)
    (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U sU))
    (J.image (idxEquiv (subEqAtlas ρ) (δHom g hg) V sV))
    (chartSpace (subEqAtlas ρ) (δHom g hg) U sU I y.1,
      chartSpace (subEqAtlas ρ) (δHom g hg) V sV J y.2)
  have hks := kappa_prodStratum (E := ρ.pullbackDiagram) (δHom g hg) d sU sV
  have hIJ : HEq (((I.disjSum J).image (prodIdx (rawSub ρ g hg).index d sU sV)).image
        (idxEquiv (subEqAtlas ρ) (δHom g hg) T (prodStratum (rawDiag ρ g hg).X d sU sV)))
      (((I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) U sU)).disjSum
        (J.image (idxEquiv (subEqAtlas ρ) (δHom g hg) V sV))).image
        (prodIdx ρ.subAtlasB.index (d.along (δHom g hg))
          (kappa ρ.pullbackDiagram (δHom g hg) U sU) (kappa ρ.pullbackDiagram (δHom g hg) V sV))) := by
    rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq hks (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact toSlot_ofLeft (δHom g hg) d a.1.1
      · exact toSlot_ofRight (δHom g hg) d b.1.1
    · rintro (a | b)
      · exact (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) T _ _).trans
          ((cast_heq _ _).trans ((idxEquiv_heq (subEqAtlas ρ) (δHom g hg) U sU a).symm.trans (cast_heq _ _).symm))
      · exact (idxEquiv_heq (subEqAtlas ρ) (δHom g hg) T _ _).trans
          ((cast_heq _ _).trans ((idxEquiv_heq (subEqAtlas ρ) (δHom g hg) V sV b).symm.trans (cast_heq _ _).symm))
  have hsub_c : ∀ {s₁ s₂ : ρ.pullbackDiagram.X.Strata (T.along (δHom g hg))} (hs : s₁ = s₂)
      {J₁ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index _ s₁)}
      {J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index _ s₂)}
      (hJ' : HEq J₁ J₂)
      (z₁ : (ρ.subAtlasB.atlas _ s₁).atlas.charts.space J₁)
      (z₂ : (ρ.subAtlasB.atlas _ s₂).atlas.charts.space J₂),
      HEq z₁ z₂ → HEq (ρ.subAtlasB_chartHomeo _ s₁ J₁ z₁) (ρ.subAtlasB_chartHomeo _ s₂ J₂ z₂) := by
    intro s₁ s₂ hs J₁ J₂ hJ' z₁ z₂ hz; subst hs; obtain rfl := eq_of_heq hJ'; rw [eq_of_heq hz]
  let ud := U.along (δHom g hg)
  let vd := V.along (δHom g hg)
  let ksU := kappa ρ.pullbackDiagram (δHom g hg) U sU
  let ksV := kappa ρ.pullbackDiagram (δHom g hg) V sV
  have hpr_c : ∀ {I₁ I₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index ud ksU)}
      (hI' : I₁ = I₂)
      {J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index vd ksV)}
      (hJ' : J₁ = J₂)
      (z₁ : (ρ.pullbackAtlas.atlas ud ksU).atlas.charts.space I₁ × (ρ.pullbackAtlas.atlas vd ksV).atlas.charts.space J₁)
      (z₂ : (ρ.pullbackAtlas.atlas ud ksU).atlas.charts.space I₂ × (ρ.pullbackAtlas.atlas vd ksV).atlas.charts.space J₂),
      HEq z₁.1 z₂.1 → HEq z₁.2 z₂.2 →
      HEq (ρ.pullbackAtlas.identification.prod (d.along (δHom g hg)) ksU ksV I₁ J₁ z₁)
        (ρ.pullbackAtlas.identification.prod (d.along (δHom g hg)) ksU ksV I₂ J₂ z₂) := by
    intro I₁ I₂ hI' J₁ J₂ hJ' z₁ z₂ ha hb; subst hI' hJ'
    obtain rfl : z₁ = z₂ := Prod.ext (eq_of_heq ha) (eq_of_heq hb); exact HEq.rfl
  exact h1.trans ((hsub_c hks hIJ _ _ h2).trans (h4.trans
    ((hpr_c (rawIdx_img ρ g hg U sU I) (rawIdx_img ρ g hg V sV J) _ _
      (rawChartHomeo_heq ρ g hg U sU I y.1).symm (rawChartHomeo_heq ρ g hg V sV J y.2).symm).trans
      (h3.symm.trans (chartSpace_heq ρ.pullbackAtlas (δHom g hg) T _ _ _)))))

end RawPullback

section CastedAtlas

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {m k : ℕ} {R : Type} [CommRing R]

/-- The bundled face-restricted subatlas and augmentation data over `diagram E (faceSemiMap ρ g hg).toHom`,
obtained by casting the `RawPullback` bundle along `diagram_comp` and `atlas_comp`. -/
structure FaceSubAtlasBundle (f' : SemiMap (SemiBase.stdSimplex k) Z) where
  B : ∀ t : FlowTriple (Generators.pullback f'.toHom P),
    Set ((ResolutionPullback.atlas A f'.toHom).index t)
  B_finite : ∀ t, (B t).Finite
  B_invariant : ∀ (a : H) (t : FlowTriple (Generators.pullback f'.toHom P)),
    (ResolutionPullback.atlas A f'.toHom).barAct a t '' B t =
      B ((ResolutionPullback.diagram E f'.toHom).gen.triple a t)
  subEq : EquivariantCornerAtlas (ResolutionPullback.diagram E f'.toHom)
  subIndex : ∀ t, subEq.index t ≃ ↥(B t)
  chartHomeo : ∀ (t : FlowTriple (Generators.pullback f'.toHom P))
    (s : (ResolutionPullback.diagram E f'.toHom).X.Strata t)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E f'.toHom).toFlowCategoryDiagram subEq.index t s)),
    (subEq.atlas t s).atlas.charts.space I ≃ₜ
      ((ResolutionPullback.atlas A f'.toHom).atlas t s).atlas.charts.space
        (I.image (Resolution.incIdx subIndex t s))
  isRestriction : ∀ t s,
    IsRestriction (subEq.atlas t s).atlas.toPre
      ((ResolutionPullback.atlas A f'.toHom).atlas t s).atlas.toPre
      (Resolution.incIdx subIndex t s) (fun x y => x = y) (chartHomeo t s)
  chartLevel : ∀ t s I y,
    ((subEq.atlas t s).chartLevel I y).1 =
      (((ResolutionPullback.atlas A f'.toHom).atlas t s).chartLevel _ (chartHomeo t s I y)).1
  orientData : ∀ t s,
    HEq (subEq.atlas t s).orientData ((ResolutionPullback.atlas A f'.toHom).atlas t s).orientData
  augData :
    letI : ∀ t, Finite (subEq.index t) := Resolution.subAtlasBFinite B_finite subIndex
    AugmentedFlow.AugmentationData subEq.toCornerAtlas R
  augData_ident :
    letI : ∀ t, Finite (subEq.index t) := Resolution.subAtlasBFinite B_finite subIndex
    augData.ident = subEq.identification
  ident_restr :
    letI : ∀ t, Finite (subEq.index t) := Resolution.subAtlasBFinite B_finite subIndex
    ∀ t s s' h I y hy hy',
      HEq (chartHomeo t s _ (augData.ident.restr t s s' h I ⟨y, hy⟩))
        ((ResolutionPullback.atlas A f'.toHom).identification.restr t s s' h _
          ⟨chartHomeo t s' I y, hy'⟩)
  ident_face :
    letI : ∀ t, Finite (subEq.index t) := Resolution.subAtlasBFinite B_finite subIndex
    ∀ {T U} (d : FaceDatum T U) s I y,
      HEq (chartHomeo T (faceStratum (ResolutionPullback.diagram E f'.toHom).X d s) _
            (augData.ident.face d s I y))
        ((ResolutionPullback.atlas A f'.toHom).identification.face d s _ (chartHomeo U s I y))
  ident_prod :
    letI : ∀ t, Finite (subEq.index t) := Resolution.subAtlasBFinite B_finite subIndex
    ∀ {T U V} (d : ProdDatum T U V) sU sV I J y,
      HEq (chartHomeo T (prodStratum (ResolutionPullback.diagram E f'.toHom).X d sU sV) _
            (augData.ident.prod d sU sV I J y))
        ((ResolutionPullback.atlas A f'.toHom).identification.prod d sU sV _ _
          (chartHomeo U sU I y.1, chartHomeo V sV J y.2))

/-- Transport helper converting a raw pullback bundle (over `D₁`, `F₁`) to `(D₂, F₂)` along
equalities `D₁ = D₂` and `HEq F₁ F₂`. -/
private def mkBundleTransport
    {f' : SemiMap (SemiBase.stdSimplex k) Z}
    {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k) (Generators.pullback f'.toHom P) H}
    (hD : D₁ = ResolutionPullback.diagram E f'.toHom)
    {F₁ : EquivariantCornerAtlas D₁}
    (hF : HEq F₁ (ResolutionPullback.atlas A f'.toHom))
    (B₁ : ∀ t, Set (F₁.index t)) (hfin₁ : ∀ t, (B₁ t).Finite)
    (hinv₁ : ∀ a t, F₁.barAct a t '' B₁ t = B₁ (D₁.gen.triple a t))
    (S₁ : EquivariantCornerAtlas D₁) (e₁ : ∀ t, S₁.index t ≃ ↥(B₁ t))
    (hc₁ : ∀ t s I, (S₁.atlas t s).atlas.charts.space I ≃ₜ
      (F₁.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e₁ t s)))
    (hr₁ : ∀ t s, IsRestriction (S₁.atlas t s).atlas.toPre (F₁.atlas t s).atlas.toPre
      (Resolution.incIdx e₁ t s) (fun x y => x = y) (hc₁ t s))
    (hl₁ : ∀ t s I y, ((S₁.atlas t s).chartLevel I y).1 =
      ((F₁.atlas t s).chartLevel _ (hc₁ t s I y)).1)
    (ho₁ : ∀ t s, HEq (S₁.atlas t s).orientData (F₁.atlas t s).orientData)
    (aug₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      AugmentedFlow.AugmentationData S₁.toCornerAtlas R)
    (hid₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      aug₁.ident = S₁.identification)
    (hre₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ t s s' h I y hy hy',
        HEq (hc₁ t s _ (aug₁.ident.restr t s s' h I ⟨y, hy⟩))
          (F₁.identification.restr t s s' h _ ⟨hc₁ t s' I y, hy'⟩))
    (hfa₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ {T U} (d : FaceDatum T U) s I y,
        HEq (hc₁ T (faceStratum D₁.X d s) _ (aug₁.ident.face d s I y))
          (F₁.identification.face d s _ (hc₁ U s I y)))
    (hpr₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ {T U V} (d : ProdDatum T U V) sU sV I J y,
        HEq (hc₁ T (prodStratum D₁.X d sU sV) _ (aug₁.ident.prod d sU sV I J y))
          (F₁.identification.prod d sU sV _ _ (hc₁ U sU I y.1, hc₁ V sV J y.2))) :
    FaceSubAtlasBundle (E := E) (A := A) (R := R) f' := by
  subst hD
  obtain rfl := eq_of_heq hF
  exact ⟨B₁, hfin₁, hinv₁, S₁, e₁, hc₁, hr₁, hl₁, ho₁, aug₁, hid₁, hre₁, hfa₁, hpr₁⟩

private theorem mkBundleTransport_props
    {f' : SemiMap (SemiBase.stdSimplex k) Z}
    {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k) (Generators.pullback f'.toHom P) H}
    (hD : D₁ = ResolutionPullback.diagram E f'.toHom)
    {F₁ : EquivariantCornerAtlas D₁}
    (hF : HEq F₁ (ResolutionPullback.atlas A f'.toHom))
    (B₁ : ∀ t, Set (F₁.index t)) (hfin₁ : ∀ t, (B₁ t).Finite)
    (hinv₁ : ∀ a t, F₁.barAct a t '' B₁ t = B₁ (D₁.gen.triple a t))
    (S₁ : EquivariantCornerAtlas D₁) (e₁ : ∀ t, S₁.index t ≃ ↥(B₁ t))
    (hc₁ : ∀ t s I, (S₁.atlas t s).atlas.charts.space I ≃ₜ
      (F₁.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e₁ t s)))
    (hr₁ : ∀ t s, IsRestriction (S₁.atlas t s).atlas.toPre (F₁.atlas t s).atlas.toPre
      (Resolution.incIdx e₁ t s) (fun x y => x = y) (hc₁ t s))
    (hl₁ : ∀ t s I y, ((S₁.atlas t s).chartLevel I y).1 =
      ((F₁.atlas t s).chartLevel _ (hc₁ t s I y)).1)
    (ho₁ : ∀ t s, HEq (S₁.atlas t s).orientData (F₁.atlas t s).orientData)
    (aug₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      AugmentedFlow.AugmentationData S₁.toCornerAtlas R)
    (hid₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      aug₁.ident = S₁.identification)
    (hre₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ t s s' h I y hy hy',
        HEq (hc₁ t s _ (aug₁.ident.restr t s s' h I ⟨y, hy⟩))
          (F₁.identification.restr t s s' h _ ⟨hc₁ t s' I y, hy'⟩))
    (hfa₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ {T U} (d : FaceDatum T U) s I y,
        HEq (hc₁ T (faceStratum D₁.X d s) _ (aug₁.ident.face d s I y))
          (F₁.identification.face d s _ (hc₁ U s I y)))
    (hpr₁ : letI : ∀ t, Finite (S₁.index t) := Resolution.subAtlasBFinite hfin₁ e₁
      ∀ {T U V} (d : ProdDatum T U V) sU sV I J y,
        HEq (hc₁ T (prodStratum D₁.X d sU sV) _ (aug₁.ident.prod d sU sV I J y))
          (F₁.identification.prod d sU sV _ _ (hc₁ U sU I y.1, hc₁ V sV J y.2))) :
    let bdl := mkBundleTransport (E := E) (A := A) (R := R)
      hD hF B₁ hfin₁ hinv₁ S₁ e₁ hc₁ hr₁ hl₁ ho₁ aug₁ hid₁ hre₁ hfa₁ hpr₁
    HEq bdl.subEq S₁ ∧ HEq bdl.B B₁ ∧ HEq bdl.subIndex e₁ ∧ HEq bdl.chartHomeo hc₁ ∧
      HEq bdl.augData aug₁ := by
  subst hD
  obtain rfl := eq_of_heq hF
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

attribute [irreducible] mkBundleTransport

/-- The canonical face-restricted subatlas and augmentation bundle for `ρ` along `g`. -/
def faceSubAtlasBundle (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    FaceSubAtlasBundle (E := E) (A := A) (R := R) (faceSemiMap ρ.toSemiMap g hg) :=
  mkBundleTransport
    (diagram_comp E ρ.toSemiMap.toHom g hg)
    (atlas_comp A ρ.toSemiMap.toHom g hg)
    (rawB ρ g hg) (rawB_finite ρ g hg) (rawB_invariant ρ g hg)
    (rawSub ρ g hg) (rawIndex ρ g hg) (rawChartHomeo ρ g hg)
    (rawChartHomeo_isRestriction ρ g hg) (rawChartLevel ρ g hg) (rawOrientData ρ g hg)
    (rawAugData ρ g hg) rfl
    (rawIdent_restr ρ g hg) (rawIdent_face ρ g hg) (rawIdent_prod ρ g hg)

theorem faceSubAtlasBundle_props (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    HEq (faceSubAtlasBundle ρ g hg).subEq (rawSub ρ g hg) ∧
    HEq (faceSubAtlasBundle ρ g hg).B (rawB ρ g hg) ∧
    HEq (faceSubAtlasBundle ρ g hg).subIndex (rawIndex ρ g hg) ∧
    HEq (faceSubAtlasBundle ρ g hg).chartHomeo (rawChartHomeo ρ g hg) ∧
    HEq (faceSubAtlasBundle ρ g hg).augData (rawAugData ρ g hg) := by
  unfold faceSubAtlasBundle
  exact mkBundleTransport_props (f' := faceSemiMap ρ.toSemiMap g hg)
    (diagram_comp E ρ.toSemiMap.toHom g hg)
    (atlas_comp A ρ.toSemiMap.toHom g hg)
    (rawB ρ g hg) (rawB_finite ρ g hg) (rawB_invariant ρ g hg)
    (rawSub ρ g hg) (rawIndex ρ g hg) (rawChartHomeo ρ g hg)
    (rawChartHomeo_isRestriction ρ g hg) (rawChartLevel ρ g hg) (rawOrientData ρ g hg)
    (rawAugData ρ g hg) rfl
    (rawIdent_restr ρ g hg) (rawIdent_face ρ g hg) (rawIdent_prod ρ g hg)

theorem faceSubAtlasBundle_subEq_heq (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    HEq (faceSubAtlasBundle ρ g hg).subEq (rawSub ρ g hg) :=
  (faceSubAtlasBundle_props ρ g hg).1

theorem faceSubAtlasBundle_B_heq (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P)) :
    HEq ((faceSubAtlasBundle ρ g hg).B t)
      (ρ.B (FlowTriple.along (P := Generators.pullback ρ.toSemiMap.toHom P) (δHom g hg) t)) := by
  have hB := (faceSubAtlasBundle_props ρ g hg).2.1
  have hD := diagram_comp E ρ.toSemiMap.toHom g hg
  have hF := atlas_comp A ρ.toSemiMap.toHom g hg
  have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
        (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
      (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
      {F₁ : EquivariantCornerAtlas D₁}
      (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom))
      (B₁ : ∀ u, Set (F₁.index u))
      (B₂ : ∀ u, Set ((ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).index u)),
      HEq B₂ B₁ → HEq (B₂ t) (B₁ t) := by
    intro D₁ eD F₁ eF B₁ B₂ h
    subst eD; obtain rfl := eq_of_heq eF; obtain rfl := eq_of_heq h; exact HEq.rfl
  exact key hD hF (rawB ρ g hg) (faceSubAtlasBundle ρ g hg).B hB

/-- `obsLabel` restricted along `g`, using `faceSubAtlasBundle_B_heq`. -/
def faceObsLabel (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (α : Σ t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P),
      ↥((faceSubAtlasBundle ρ g hg).B t)) : IndexLabel :=
  let t' : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)) := α.1
  ρ.obsLabel ⟨t'.along (δHom g hg),
    cast (by
      have hD := diagram_comp E ρ.toSemiMap.toHom g hg
      have hF := atlas_comp A ρ.toSemiMap.toHom g hg
      have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
            (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
          (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
          {F₁ : EquivariantCornerAtlas D₁}
          (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom)),
          (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).index α.1 = F₁.index α.1 := by
        intro D₁ eD F₁ eF; subst eD; obtain rfl := eq_of_heq eF; rfl
      exact key hD hF) α.2.1,
    by
      have hB := faceSubAtlasBundle_B_heq ρ g hg α.1
      have hD := diagram_comp E ρ.toSemiMap.toHom g hg
      have hF := atlas_comp A ρ.toSemiMap.toHom g hg
      have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
            (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
          (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
          {F₁ : EquivariantCornerAtlas D₁}
          (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom))
          (S₁ : Set (F₁.index α.1))
          (S₂ : Set ((ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).index α.1)),
          HEq S₂ S₁ → ∀ x (hx : x ∈ S₂), cast (by subst eD; obtain rfl := eq_of_heq eF; rfl) x ∈ S₁ := by
        intro D₁ eD F₁ eF S₁ S₂ h x hx
        subst eD; obtain rfl := eq_of_heq eF; obtain rfl := eq_of_heq h; exact hx
      exact key hD hF (rawB ρ g hg α.1) ((faceSubAtlasBundle ρ g hg).B α.1) hB α.2.1 α.2.2⟩

/-- `cycle` restricted along `g`. -/
def faceCycle (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    (α : Σ t : FlowTriple (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P),
      ↥((faceSubAtlasBundle ρ g hg).B t)) :
    AugmentedFlow.VectorCycle R (Resolution.unitLabels (faceObsLabel ρ g hg α)) Finset.univ :=
  let t' : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)) := α.1
  ρ.cycle ⟨t'.along (δHom g hg),
    cast (by
      have hD := diagram_comp E ρ.toSemiMap.toHom g hg
      have hF := atlas_comp A ρ.toSemiMap.toHom g hg
      have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
            (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
          (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
          {F₁ : EquivariantCornerAtlas D₁}
          (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom)),
          (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).index α.1 = F₁.index α.1 := by
        intro D₁ eD F₁ eF; subst eD; obtain rfl := eq_of_heq eF; rfl
      exact key hD hF) α.2.1,
    by
      have hB := faceSubAtlasBundle_B_heq ρ g hg α.1
      have hD := diagram_comp E ρ.toSemiMap.toHom g hg
      have hF := atlas_comp A ρ.toSemiMap.toHom g hg
      have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
            (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
          (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
          {F₁ : EquivariantCornerAtlas D₁}
          (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom))
          (S₁ : Set (F₁.index α.1))
          (S₂ : Set ((ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).index α.1)),
          HEq S₂ S₁ → ∀ x (hx : x ∈ S₂), cast (by subst eD; obtain rfl := eq_of_heq eF; rfl) x ∈ S₁ := by
        intro D₁ eD F₁ eF S₁ S₂ h x hx
        subst eD; obtain rfl := eq_of_heq eF; obtain rfl := eq_of_heq h; exact hx
      exact key hD hF (rawB ρ g hg α.1) ((faceSubAtlasBundle ρ g hg).B α.1) hB α.2.1 α.2.2⟩

private def toTransSlotA {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {D : EquivariantFlowCategoryDiagram Y Q H}
    {g : H} {t : FlowTriple Q} {x : CornerSlot t} {y : CornerSlot (D.gen.triple g t)}
    (h : IsTranslateSlot D.gen g x y) :
    TransSlot (fun z p => D.gen.act z g p) x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem equivariantCornerAtlas_heq_of_fields
    {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
    (S₁ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₁.toHom))
    (S₂ : EquivariantCornerAtlas (ResolutionPullback.diagram E f₂.toHom))
    (hCA : HEq S₁.toCornerAtlas S₂.toCornerAtlas)
    (hId : HEq S₁.identification S₂.identification)
    (hBar : ∀ (a : H) t₁ t₂, HEq t₁ t₂ →
      ∀ (x₁ : S₁.index t₁) (x₂ : S₂.index t₂), HEq x₁ x₂ → HEq (S₁.barAct a t₁ x₁) (S₂.barAct a t₂ x₂))
    (hCh : ∀ (a : H) t₁ t₂, HEq t₁ t₂ →
      ∀ (s₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁)
        (s₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂), HEq s₁ s₂ →
      ∀ (I₁ : Finset _) (I₂ : Finset _), HEq I₁ I₂ →
      ∀ (y₁ : (S₁.atlas t₁ s₁).atlas.charts.space I₁)
        (y₂ : (S₂.atlas t₂ s₂).atlas.charts.space I₂), HEq y₁ y₂ →
        HEq (S₁.chartAct a t₁ s₁ I₁ y₁) (S₂.chartAct a t₂ s₂ I₂ y₂)) :
    HEq S₁ S₂ := by
  subst ef
  obtain ⟨tc1, id1, ba1, ba1_1, bam1, sat1, lf1, lfs1, ca1, car1, cal1, ca1_1, cam1, care1, cafa1, capr1⟩ := S₁
  obtain ⟨tc2, id2, ba2, ba2_1, bam2, sat2, lf2, lfs2, ca2, car2, cal2, ca2_1, cam2, care2, cafa2, capr2⟩ := S₂
  dsimp only at hCA hId hBar hCh
  obtain rfl := eq_of_heq hCA
  obtain rfl := eq_of_heq hId
  have hba : ba1 = ba2 := funext fun a => funext fun t => funext fun x =>
    eq_of_heq (hBar a t t HEq.rfl x x HEq.rfl)
  subst hba
  have hlf : lf1 = lf2 := funext fun a => funext fun t => funext fun s => funext fun x =>
    cornerIndex_ext _ _ ((toTransSlotA (lfs1 a t s x).1).unique (toTransSlotA (lfs2 a t s x).1))
      ((lfs1 a t s x).2.trans (lfs2 a t s x).2.symm)
  subst hlf
  have hca : ca1 = ca2 := funext fun a => funext fun t => funext fun s => funext fun I =>
    Homeomorph.ext fun y => eq_of_heq (hCh a t t HEq.rfl s s HEq.rfl I I HEq.rfl y y HEq.rfl)
  subst hca
  rfl

private theorem rawSub_barAct_spec (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) (a : H)
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    (x : (rawSub ρ g hg).index t) :
    HEq ((rawSub ρ g hg).barAct a t x)
      ((rawIndex ρ g hg _).symm ⟨(rawFull ρ g hg).barAct a t (rawIndex ρ g hg t x).val,
        by rw [← rawB_invariant ρ g hg a t]; exact Set.mem_image_of_mem _ (rawIndex ρ g hg t x).2⟩) := by
  have htr := triple_along ρ.pullbackDiagram (δHom g hg) a t
  have hba1 := barAct_heq (subEqAtlas ρ) (δHom g hg) a t x
  have hba2 := barAct_heq ρ.pullbackAtlas (δHom g hg) a t (rawIndex ρ g hg t x).val
  have key : ∀ {u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : u = v)
      (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
      HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val → HEq b c := by
    intro u v e b c hbc; subst e
    exact heq_of_eq ((ρ.subAtlasB_index u).injective (Subtype.ext (eq_of_heq hbc)))
  refine key htr.symm _ _ ?_
  change HEq (ρ.subAtlasB_index _ ((rawSub ρ g hg).barAct a t x)).val
    (ρ.subAtlasB_index _ ((ρ.subAtlasB_index _).symm _)).val
  rw [Equiv.apply_symm_apply]
  have key2 : ∀ {u v : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (e : u = v)
      (b : ρ.subAtlasB.index u) (c : ρ.subAtlasB.index v),
      HEq b c → HEq (ρ.subAtlasB_index u b).val (ρ.subAtlasB_index v c).val := by
    intro u v e b c hbc; subst e; obtain rfl := eq_of_heq hbc; exact HEq.rfl
  refine (key2 htr _ _ hba1).trans ?_
  change HEq (ρ.subAtlasB_index _ (subBarAct ρ a (t.along (δHom g hg)) x)).val _
  rw [subBarAct_val]
  exact hba2.symm

private theorem rawSub_chartAct_spec (ρ : ResolutionChainData E A ω m R)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) (a : H)
    (t : FlowTriple (Generators.pullback (δHom g hg) (Generators.pullback ρ.toSemiMap.toHom P)))
    (s : (rawDiag ρ g hg).X.Strata t)
    (I : Finset (cornerIndex (rawDiag ρ g hg).toFlowCategoryDiagram (rawSub ρ g hg).index t s))
    (y : ((rawSub ρ g hg).atlas t s).atlas.charts.space I) :
    HEq (rawChartHomeo ρ g hg ((rawDiag ρ g hg).gen.triple a t) ((rawDiag ρ g hg).strataAct a s)
          (I.image ((rawSub ρ g hg).lift a t s)) ((rawSub ρ g hg).chartAct a t s I y))
      ((rawFull ρ g hg).chartAct a t s
        (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y)) := by
  let td := t.along (δHom g hg)
  let ks := kappa ρ.pullbackDiagram (δHom g hg) t s
  let at_ := (rawDiag ρ g hg).gen.triple a t
  let as_ := (rawDiag ρ g hg).strataAct a s
  have h1' := rawChartHomeo_heq_base ρ g hg at_ as_ (I.image ((rawSub ρ g hg).lift a t s))
    ((rawSub ρ g hg).chartAct a t s I y)
  have h2' := chartAct_heq (subEqAtlas ρ) (δHom g hg) a t s I y
  have h3' := chartAct_heq ρ.pullbackAtlas (δHom g hg) a t s
    (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y)
  have h4' := subChartAct_heq ρ a td ks (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
    (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y)
  have htr := triple_along ρ.pullbackDiagram (δHom g hg) a t
  have hks := kappa_pullStrataAct ρ.pullbackDiagram (δHom g hg) a s
  have hsub_c : ∀ {t₁ t₂ : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)} (ht' : t₁ = t₂)
      {s₁ : ρ.pullbackDiagram.X.Strata t₁} {s₂ : ρ.pullbackDiagram.X.Strata t₂} (hs' : HEq s₁ s₂)
      {J₁ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₁ s₁)}
      {J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t₂ s₂)}
      (hJ' : HEq J₁ J₂)
      (z₁ : (ρ.subAtlasB.atlas t₁ s₁).atlas.charts.space J₁)
      (z₂ : (ρ.subAtlasB.atlas t₂ s₂).atlas.charts.space J₂),
      HEq z₁ z₂ → HEq (ρ.subAtlasB_chartHomeo t₁ s₁ J₁ z₁) (ρ.subAtlasB_chartHomeo t₂ s₂ J₂ z₂) := by
    intro t₁ t₂ ht' s₁ s₂ hs' J₁ J₂ hJ' z₁ z₂ hz
    subst ht'; obtain rfl := eq_of_heq hs'; obtain rfl := eq_of_heq hJ'; rw [eq_of_heq hz]
  have hca_c : ∀ {J₁ J₂ : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index td ks)}
      (hJ' : J₁ = J₂)
      (z₁ : (ρ.pullbackAtlas.atlas td ks).atlas.charts.space J₁)
      (z₂ : (ρ.pullbackAtlas.atlas td ks).atlas.charts.space J₂),
      HEq z₁ z₂ →
      HEq (ρ.pullbackAtlas.chartAct a td ks J₁ z₁) (ρ.pullbackAtlas.chartAct a td ks J₂ z₂) := by
    intro J₁ J₂ hJ' z₁ z₂ hz; subst hJ'; rw [eq_of_heq hz]
  have hch_back := chartSpace_heq ρ.pullbackAtlas (δHom g hg) at_ as_
    ((I.image (Resolution.incIdx (rawIndex ρ g hg) t s)).image ((rawFull ρ g hg).lift a t s))
    ((rawFull ρ g hg).chartAct a t s (I.image (Resolution.incIdx (rawIndex ρ g hg) t s))
      (rawChartHomeo ρ g hg t s I y))
  have h5' := hsub_c htr hks (lift_image_heq (subEqAtlas ρ) (δHom g hg) a t s I).symm
    (chartSpace (subEqAtlas ρ) (δHom g hg) at_ as_ (I.image ((rawSub ρ g hg).lift a t s))
      ((rawSub ρ g hg).chartAct a t s I y))
    ((subEqAtlas ρ).chartAct a td ks (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y))
    h2'
  have h6' := hca_c (rawIdx_img ρ g hg t s I)
    (ρ.subAtlasB_chartHomeo td ks (I.image (idxEquiv (subEqAtlas ρ) (δHom g hg) t s))
      (chartSpace (subEqAtlas ρ) (δHom g hg) t s I y))
    (chartSpace ρ.pullbackAtlas (δHom g hg) t s
      (I.image (Resolution.incIdx (rawIndex ρ g hg) t s)) (rawChartHomeo ρ g hg t s I y))
    (rawChartHomeo_heq ρ g hg t s I y).symm
  exact h1'.trans (h5'.trans (h4'.trans (h6'.trans (h3'.symm.trans hch_back))))

/-- If `ρ'` has its subatlas fields given by `faceSubAtlasBundle ρ g hg`, then `subEqAtlas ρ'`
equals `(faceSubAtlasBundle ρ g hg).subEq` literally. -/
theorem subEqAtlas_eq_of_bundle {ρ : ResolutionChainData E A ω m R}
    {g : Fin (k + 1) → Fin (m + 1)} {hg : StrictMono g}
    (ρ' : ResolutionChainData E A ω k R)
    (hf : ρ'.toSemiMap = faceSemiMap ρ.toSemiMap g hg)
    (hB : HEq ρ'.B (faceSubAtlasBundle ρ g hg).B)
    (hsub : HEq ρ'.subAtlasB (faceSubAtlasBundle ρ g hg).subEq.toCornerAtlas)
    (hidx : HEq ρ'.subAtlasB_index (faceSubAtlasBundle ρ g hg).subIndex)
    (hch : HEq ρ'.subAtlasB_chartHomeo (faceSubAtlasBundle ρ g hg).chartHomeo)
    (haug : HEq ρ'.augData (faceSubAtlasBundle ρ g hg).augData) :
    HEq (subEqAtlas ρ') (faceSubAtlasBundle ρ g hg).subEq := by
  let bdl := faceSubAtlasBundle ρ g hg
  have hbp := faceSubAtlasBundle_props ρ g hg
  have hbar_raw := rawSub_barAct_spec ρ g hg
  have hchart_raw := rawSub_chartAct_spec ρ g hg
  -- Transfer `hbar_raw` and `hchart_raw` along `diagram_comp`, `atlas_comp`, and `faceSubAtlasBundle_props`
  have hbar_bdl : ∀ (a : H) t x,
      HEq (bdl.subEq.barAct a t x)
        ((bdl.subIndex _).symm ⟨(ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).barAct a t
          (bdl.subIndex t x).val,
          by rw [← bdl.B_invariant a t]; exact Set.mem_image_of_mem _ (bdl.subIndex t x).2⟩) := by
    have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
          (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
        (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
        {F₁ : EquivariantCornerAtlas D₁}
        (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom))
        {B₁ : ∀ t, Set (F₁.index t)} (eB : HEq bdl.B B₁)
        {hinv₁ : ∀ a t, F₁.barAct a t '' B₁ t = B₁ (D₁.gen.triple a t)}
        {S₁ : EquivariantCornerAtlas D₁} (eS : HEq bdl.subEq S₁)
        {idx₁ : ∀ t, S₁.index t ≃ ↥(B₁ t)} (eIdx : HEq bdl.subIndex idx₁),
        (∀ a t x, HEq (S₁.barAct a t x)
          ((idx₁ _).symm ⟨F₁.barAct a t (idx₁ t x).val,
            by rw [← hinv₁ a t]; exact Set.mem_image_of_mem _ (idx₁ t x).2⟩)) →
        ∀ a t x, HEq (bdl.subEq.barAct a t x)
          ((bdl.subIndex _).symm ⟨(ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).barAct a t
            (bdl.subIndex t x).val,
            by rw [← bdl.B_invariant a t]; exact Set.mem_image_of_mem _ (bdl.subIndex t x).2⟩) := by
      intro D₁ eD F₁ eF B₁ eB hinv₁ S₁ eS idx₁ eIdx h
      subst eD; obtain rfl := eq_of_heq eF; obtain rfl := eq_of_heq eB
      obtain rfl := eq_of_heq eS; obtain rfl := eq_of_heq eIdx; exact h
    exact key (diagram_comp E ρ.toSemiMap.toHom g hg) (atlas_comp A ρ.toSemiMap.toHom g hg)
      hbp.2.1 (hinv₁ := rawB_invariant ρ g hg) hbp.1 hbp.2.2.1 hbar_raw
  have hchart_bdl : ∀ (a : H) t s I y,
      HEq (bdl.chartHomeo _ _ _ (bdl.subEq.chartAct a t s I y))
        ((ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).chartAct a t s
          (I.image (Resolution.incIdx bdl.subIndex t s)) (bdl.chartHomeo t s I y)) := by
    have key : ∀ {D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex k)
          (Generators.pullback (faceSemiMap ρ.toSemiMap g hg).toHom P) H}
        (eD : D₁ = ResolutionPullback.diagram E (faceSemiMap ρ.toSemiMap g hg).toHom)
        {F₁ : EquivariantCornerAtlas D₁}
        (eF : HEq F₁ (ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom))
        {B₁ : ∀ t, Set (F₁.index t)} (eB : HEq bdl.B B₁)
        {S₁ : EquivariantCornerAtlas D₁} (eS : HEq bdl.subEq S₁)
        {idx₁ : ∀ t, S₁.index t ≃ ↥(B₁ t)} (eIdx : HEq bdl.subIndex idx₁)
        {hc₁ : ∀ t s I, (S₁.atlas t s).atlas.charts.space I ≃ₜ
          (F₁.atlas t s).atlas.charts.space (I.image (Resolution.incIdx idx₁ t s))}
        (eCh : HEq bdl.chartHomeo hc₁),
        (∀ a t s I y, HEq (hc₁ _ _ _ (S₁.chartAct a t s I y))
          (F₁.chartAct a t s (I.image (Resolution.incIdx idx₁ t s)) (hc₁ t s I y))) →
        ∀ a t s I y, HEq (bdl.chartHomeo _ _ _ (bdl.subEq.chartAct a t s I y))
          ((ResolutionPullback.atlas A (faceSemiMap ρ.toSemiMap g hg).toHom).chartAct a t s
            (I.image (Resolution.incIdx bdl.subIndex t s)) (bdl.chartHomeo t s I y)) := by
      intro D₁ eD F₁ eF B₁ eB S₁ eS idx₁ eIdx hc₁ eCh h
      subst eD; obtain rfl := eq_of_heq eF; obtain rfl := eq_of_heq eB
      obtain rfl := eq_of_heq eS; obtain rfl := eq_of_heq eIdx; obtain rfl := eq_of_heq eCh; exact h
    exact key (diagram_comp E ρ.toSemiMap.toHom g hg) (atlas_comp A ρ.toSemiMap.toHom g hg)
      hbp.2.1 hbp.1 hbp.2.2.1 hbp.2.2.2.1 hchart_raw
  have hId : HEq (subEqAtlas ρ').identification bdl.subEq.identification := by
    letI : ∀ t, Finite (ρ'.subAtlasB.index t) := Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index
    letI : ∀ t, Finite (bdl.subEq.index t) := Resolution.subAtlasBFinite bdl.B_finite bdl.subIndex
    have h1 : (subEqAtlas ρ').identification = ρ'.augData.ident := rfl
    have h2 : bdl.augData.ident = bdl.subEq.identification := bdl.augData_ident
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram}
        (hC : HEq C₁ C₂) (hF₁ : ∀ t, Finite (C₁.index t)) (hF₂ : ∀ t, Finite (C₂.index t))
        (A₁ : @AugmentedFlow.AugmentationData _ _ _ C₁ hF₁ R _)
        (A₂ : @AugmentedFlow.AugmentationData _ _ _ C₂ hF₂ R _),
        HEq A₁ A₂ → HEq A₁.ident A₂.ident := by
      intro f₁ f₂ ef C₁ C₂ hC hF₁ hF₂ A₁ A₂ hA
      subst ef; obtain rfl := eq_of_heq hC; obtain rfl := Subsingleton.elim hF₁ hF₂
      obtain rfl := eq_of_heq hA; exact HEq.rfl
    exact (heq_of_eq h1).trans ((aux hf hsub
      (Resolution.subAtlasBFinite ρ'.B_finite ρ'.subAtlasB_index)
      (Resolution.subAtlasBFinite bdl.B_finite bdl.subIndex)
      ρ'.augData bdl.augData haug).trans (heq_of_eq h2))
  -- Compare `barAct` and `chartAct` without any casts!
  have hbar_cmp : ∀ (a : H) t₁ t₂, HEq t₁ t₂ →
      ∀ (x₁ : (subEqAtlas ρ').index t₁) (x₂ : bdl.subEq.index t₂), HEq x₁ x₂ →
        HEq ((subEqAtlas ρ').barAct a t₁ x₁) (bdl.subEq.barAct a t₂ x₂) := by
    have key : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {B₁ : ∀ t, Set ((ResolutionPullback.atlas A f₁.toHom).index t)}
        {B₂ : ∀ t, Set ((ResolutionPullback.atlas A f₂.toHom).index t)} (eB : HEq B₁ B₂)
        {hinv₁ : ∀ a t, (ResolutionPullback.atlas A f₁.toHom).barAct a t '' B₁ t = B₁ _}
        {hinv₂ : ∀ a t, (ResolutionPullback.atlas A f₂.toHom).barAct a t '' B₂ t = B₂ _}
        {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eC : HEq C₁ C₂)
        (idx₁ : ∀ t, C₁.index t ≃ ↥(B₁ t)) (idx₂ : ∀ t, C₂.index t ≃ ↥(B₂ t)) (eIdx : HEq idx₁ idx₂)
        (a : H) t₁ t₂ (ht : HEq t₁ t₂) (x₁ : C₁.index t₁) (x₂ : C₂.index t₂) (hx : HEq x₁ x₂),
        HEq ((idx₁ _).symm ⟨(ResolutionPullback.atlas A f₁.toHom).barAct a t₁ (idx₁ t₁ x₁).val,
              by rw [← hinv₁ a t₁]; exact Set.mem_image_of_mem _ (idx₁ t₁ x₁).2⟩)
            ((idx₂ _).symm ⟨(ResolutionPullback.atlas A f₂.toHom).barAct a t₂ (idx₂ t₂ x₂).val,
              by rw [← hinv₂ a t₂]; exact Set.mem_image_of_mem _ (idx₂ t₂ x₂).2⟩) := by
      intro f₁ f₂ ef B₁ B₂ eB hinv₁ hinv₂ C₁ C₂ eC idx₁ idx₂ eIdx a t₁ t₂ ht x₁ x₂ hx
      subst ef; obtain rfl := eq_of_heq eB; obtain rfl := eq_of_heq eC; obtain rfl := eq_of_heq eIdx
      obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq hx; exact HEq.rfl
    intro a t₁ t₂ ht x₁ x₂ hx
    exact (key hf hB hsub ρ'.subAtlasB_index bdl.subIndex hidx a t₁ t₂ ht x₁ x₂ hx).trans
      (hbar_bdl a t₂ x₂).symm
  refine equivariantCornerAtlas_heq_of_fields hf (subEqAtlas ρ') bdl.subEq hsub hId hbar_cmp
    (fun a t₁ t₂ ht s₁ s₂ hs I₁ I₂ hI y₁ y₂ hy => ?_)
  have h1 := subChartAct_heq ρ' a t₁ s₁ I₁ y₁
  have h2 := hchart_bdl a t₂ s₂ I₂ y₂
  have hImg : HEq (I₁.image (subLift ρ' a t₁ s₁)) (I₂.image (bdl.subEq.lift a t₂ s₂)) := by
    have aux : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eC : HEq C₁ C₂)
        {t₁ : FlowTriple _} {t₂ : FlowTriple _} (ht : HEq t₁ t₂)
        {s₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁}
        {s₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂} (hs : HEq s₁ s₂)
        {I₁ : Finset _} {I₂ : Finset _} (hI : HEq I₁ I₂)
        (l₁ : cornerIndex _ C₁.index t₁ s₁ → cornerIndex _ C₁.index _ _)
        (l₂ : cornerIndex _ C₂.index t₂ s₂ → cornerIndex _ C₂.index _ _),
        (∀ c₁ c₂, HEq c₁ c₂ → HEq (l₁ c₁) (l₂ c₂)) →
        HEq (I₁.image l₁) (I₂.image l₂) := by
      intro f₁ f₂ ef C₁ C₂ eC t₁ t₂ ht s₁ s₂ hs I₁ I₂ hI l₁ l₂ hl
      subst ef; obtain rfl := eq_of_heq eC; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq hs
      obtain rfl := eq_of_heq hI
      have el : l₁ = l₂ := funext fun c => eq_of_heq (hl c c HEq.rfl)
      subst el; exact HEq.rfl
    refine aux hf hsub ht hs hI _ _ fun c₁ c₂ hc => ?_
    have h1s := subLift_spec ρ' a t₁ s₁ c₁
    have h2s := bdl.subEq.lift_spec a t₂ s₂ c₂
    have hce : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
        {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
        {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eC : HEq C₁ C₂)
        {t₁ : FlowTriple _} {t₂ : FlowTriple _} (ht : HEq t₁ t₂)
        {s₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁}
        {s₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂} (hs : HEq s₁ s₂)
        (c₁ : cornerIndex _ C₁.index t₁ s₁) (c₂ : cornerIndex _ C₂.index t₂ s₂) (hc : HEq c₁ c₂)
        (w₁ : cornerIndex _ C₁.index ((ResolutionPullback.diagram E f₁.toHom).gen.triple a t₁)
          ((ResolutionPullback.diagram E f₁.toHom).strataAct a s₁))
        (w₂ : cornerIndex _ C₂.index ((ResolutionPullback.diagram E f₂.toHom).gen.triple a t₂)
          ((ResolutionPullback.diagram E f₂.toHom).strataAct a s₂)),
        IsTranslateSlot _ a c₁.1.1 w₁.1.1 → IsTranslateSlot _ a c₂.1.1 w₂.1.1 →
        HEq w₁.2 w₂.2 → HEq w₁ w₂ := by
      intro f₁ f₂ ef C₁ C₂ eC t₁ t₂ ht s₁ s₂ hs c₁ c₂ hc w₁ w₂ ht1 ht2 h2'
      subst ef; obtain rfl := eq_of_heq eC; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq hs
      obtain rfl := eq_of_heq hc
      exact heq_of_eq (cornerIndex_ext _ _ ((toTransSlotA ht1).unique (toTransSlotA ht2)) h2')
    have htr_c : HEq c₁.1.1.triple c₂.1.1.triple ∧ HEq c₁.2 c₂.2 := by
      have auxc : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
          {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
          {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eC : HEq C₁ C₂)
          {t₁ : FlowTriple _} {t₂ : FlowTriple _} (ht : HEq t₁ t₂)
          {s₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁}
          {s₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂} (hs : HEq s₁ s₂)
          (c₁ : cornerIndex _ C₁.index t₁ s₁) (c₂ : cornerIndex _ C₂.index t₂ s₂) (hc : HEq c₁ c₂),
          HEq c₁.1.1.triple c₂.1.1.triple ∧ HEq c₁.2 c₂.2 := by
        intro f₁ f₂ ef C₁ C₂ eC t₁ t₂ ht s₁ s₂ hs c₁ c₂ hc
        subst ef; obtain rfl := eq_of_heq eC; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq hs
        obtain rfl := eq_of_heq hc; exact ⟨HEq.rfl, HEq.rfl⟩
      exact auxc hf hsub ht hs c₁ c₂ hc
    exact hce hf hsub ht hs c₁ c₂ hc _ _ h1s.1 h2s.1
      (h1s.2.trans ((hbar_cmp a _ _ htr_c.1 c₁.2 c₂.2 htr_c.2).trans h2s.2.symm))
  have hfin : ∀ {f₁ f₂ : SemiMap (SemiBase.stdSimplex k) Z} (ef : f₁ = f₂)
      {B₁ : ∀ t, Set ((ResolutionPullback.atlas A f₁.toHom).index t)}
      {B₂ : ∀ t, Set ((ResolutionPullback.atlas A f₂.toHom).index t)} (eB : HEq B₁ B₂)
      {C₁ : CornerAtlas (ResolutionPullback.diagram E f₁.toHom).toFlowCategoryDiagram}
      {C₂ : CornerAtlas (ResolutionPullback.diagram E f₂.toHom).toFlowCategoryDiagram} (eC : HEq C₁ C₂)
      (idx₁ : ∀ t, C₁.index t ≃ ↥(B₁ t)) (idx₂ : ∀ t, C₂.index t ≃ ↥(B₂ t)) (eIdx : HEq idx₁ idx₂)
      (ch₁ : ∀ t s I, (C₁.atlas t s).atlas.charts.space I ≃ₜ
        ((ResolutionPullback.atlas A f₁.toHom).atlas t s).atlas.charts.space (I.image (Resolution.incIdx idx₁ t s)))
      (ch₂ : ∀ t s I, (C₂.atlas t s).atlas.charts.space I ≃ₜ
        ((ResolutionPullback.atlas A f₂.toHom).atlas t s).atlas.charts.space (I.image (Resolution.incIdx idx₂ t s)))
      (eCh : HEq ch₁ ch₂)
      {t₁ : FlowTriple _} {t₂ : FlowTriple _} (ht : HEq t₁ t₂)
      {s₁ : (ResolutionPullback.diagram E f₁.toHom).X.Strata t₁}
      {s₂ : (ResolutionPullback.diagram E f₂.toHom).X.Strata t₂} (hs : HEq s₁ s₂)
      {I₁ : Finset _} {I₂ : Finset _} (hI : HEq I₁ I₂)
      (y₁ : (C₁.atlas t₁ s₁).atlas.charts.space I₁)
      (y₂ : (C₂.atlas t₂ s₂).atlas.charts.space I₂) (hy : HEq y₁ y₂)
      {J₁ : Finset _} {J₂ : Finset _} (hJ : HEq J₁ J₂)
      (z₁ : (C₁.atlas _ _).atlas.charts.space J₁)
      (z₂ : (C₂.atlas _ _).atlas.charts.space J₂),
      HEq (ch₁ _ _ J₁ z₁) ((ResolutionPullback.atlas A f₁.toHom).chartAct a t₁ s₁ (I₁.image (Resolution.incIdx idx₁ t₁ s₁)) (ch₁ t₁ s₁ I₁ y₁)) →
      HEq (ch₂ _ _ J₂ z₂) ((ResolutionPullback.atlas A f₂.toHom).chartAct a t₂ s₂ (I₂.image (Resolution.incIdx idx₂ t₂ s₂)) (ch₂ t₂ s₂ I₂ y₂)) →
      HEq z₁ z₂ := by
    intro f₁ f₂ ef B₁ B₂ eB C₁ C₂ eC idx₁ idx₂ eIdx ch₁ ch₂ eCh t₁ t₂ ht s₁ s₂ hs I₁ I₂ hI y₁ y₂ hy J₁ J₂ hJ z₁ z₂ hz1 hz2
    subst ef; obtain rfl := eq_of_heq eB; obtain rfl := eq_of_heq eC; obtain rfl := eq_of_heq eIdx
    obtain rfl := eq_of_heq eCh; obtain rfl := eq_of_heq ht; obtain rfl := eq_of_heq hs
    obtain rfl := eq_of_heq hI; obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hJ
    exact heq_of_eq ((ch₁ _ _ J₁).injective (eq_of_heq (hz1.trans hz2.symm)))
  exact hfin hf hB hsub ρ'.subAtlasB_index bdl.subIndex hidx ρ'.subAtlasB_chartHomeo bdl.chartHomeo hch
    ht hs hI y₁ y₂ hy hImg _ _ h1 h2

/-- Strict `HEq` composition law for `faceSubAtlasBundle`. -/
theorem faceSubAtlasBundle_comp {j : ℕ}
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
    HEq (faceSubAtlasBundle ρ' h hh).subEq (faceSubAtlasBundle ρ (g ∘ h) (hg.comp hh)).subEq := by
  have h1 := faceSubAtlasBundle_subEq_heq ρ' h hh
  have h2 := faceSubAtlasBundle_subEq_heq ρ (g ∘ h) (hg.comp hh)
  have hsubEq := subEqAtlas_eq_of_bundle ρ' hf hB hsub hidx hch haug
  have hraw := faceSubAtlasBundle_subEq_heq ρ g hg
  have hcomb : HEq (subEqAtlas ρ') (rawSub ρ g hg) := hsubEq.trans hraw
  have hD1 : HEq ρ'.pullbackDiagram (rawDiag ρ g hg) := by
    have keyD : ∀ {f₁ f₂ : SemiBase.Hom (SemiBase.stdSimplex j) Z}, f₁ = f₂ →
        HEq (ResolutionPullback.diagram E f₁) (ResolutionPullback.diagram E f₂) := by
      intro f₁ f₂ ef; subst ef; exact HEq.rfl
    exact (keyD (congrArg SemiMap.toHom hf)).trans
      (heq_of_eq (diagram_comp E ρ.toSemiMap.toHom g hg).symm)
  have hatl_eq : HEq (atlas (subEqAtlas ρ') (faceHom h hh))
      (atlas (rawSub ρ g hg) (faceHom h hh)) := by
    have key2 : ∀ {f₁ f₂ : SemiBase.Hom (SemiBase.stdSimplex j) Z} (ef : f₁ = f₂)
        (D₁ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex j) (Generators.pullback f₁ P) H)
        (D₂ : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex j) (Generators.pullback f₂ P) H)
        (eD : HEq D₁ D₂) (C₁ : EquivariantCornerAtlas D₁) (C₂ : EquivariantCornerAtlas D₂),
        HEq C₁ C₂ → HEq (atlas C₁ (faceHom h hh)) (atlas C₂ (faceHom h hh)) := by
      intro f₁ f₂ ef D₁ D₂ eD C₁ C₂ hC; subst ef; obtain rfl := eq_of_heq eD; obtain rfl := eq_of_heq hC; exact HEq.rfl
    exact key2 (congrArg SemiMap.toHom hf) _ _ hD1 _ _ hcomb
  have hcomp := atlas_comp (subEqAtlas ρ) (faceHom g hg) h hh
  have hfac : SemiBase.Hom.comp (faceHom g hg) (faceHom h hh) = faceHom (g ∘ h) (hg.comp hh) := rfl
  rw [hfac] at hcomp
  exact h1.trans (hatl_eq.trans (hcomp.trans h2.symm))

end CastedAtlas

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
end
