/-
Proof of `XT3_FLOER_AUG_BDRY_CORNER_TRANSPORT_INST`:
1. `geomReference`: the closed-stratum atlas of a `GeomContext` is identified with a subatlas of
   `c.Atl.atlas t s` via `c.hc`.
2. `extendMapValue`: specialization of `FaceComponentValueStatement` to `extendMap` (single
   reference `pA` on `X_{≤ s}`, value `sx` unchanged).
3. `faceVirtualValue`: specialization of `FaceComponentValueStatement` to `faceVirtual`
   (references `pA` on `X` and `pB` on the face of `T`, using `faceSignValue = 1`).
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

/-! ### Auxiliary lemmas on `spaceCast`, `closedA`, and `IsRestriction` -/

section Aux

private def spaceCastHomeo {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) : C.space I ≃ₜ C.space J := by
  subst e
  exact Homeomorph.refl _

private theorem spaceCastHomeo_apply {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (y : C.space I) :
    spaceCastHomeo C e y = spaceCast C e y := by
  subst e
  rfl

private theorem spaceCast_heq {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (y : C.space I) :
    HEq (spaceCast C e y) y := by
  subst e
  exact HEq.rfl

private theorem map_spaceCast_heq {ι μ : Type} [DecidableEq ι] [DecidableEq μ]
    {L : GA.Labels.{0, 0} ι} {C : GA.Charts.{0, 0, 0} L}
    {L' : GA.Labels.{0, 0} μ} {C' : GA.Charts.{0, 0, 0} L'}
    {f : ι → μ} {P : ∀ I : Finset ι, C.space I → Prop}
    (m : ∀ I : Finset ι, {y : C.space I // P I y} → C'.space (I.image f))
    {I J : Finset ι} (e : I = J) (y : C.space I)
    (hy1 : P I y) (hy2 : P J (spaceCast C e y)) :
    HEq (m I ⟨y, hy1⟩) (m J ⟨spaceCast C e y, hy2⟩) := by
  subst e
  exact HEq.rfl

private theorem spaceCast_foot_mem {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I I' J J' : Finset ι} (eI : I = I') (eJ : J = J')
    (y : C.space I) :
    spaceCast C eI y ∈ C.foot I' J' ↔ y ∈ C.foot I J := by
  subst eI eJ
  rfl

private theorem spaceCast_bd_mem {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (y : C.space I) :
    spaceCast C e y ∈ C.bd J ↔ y ∈ C.bd I := by
  subst e
  rfl

private theorem spaceCast_foot_iff {ι : Type} {L : GA.Labels.{0, 0} ι}
    {C : GA.Charts.{0, 0, 0} L} (P : GA.Footprints C) {I I' J J' : Finset ι}
    (eI : I = I') (eJ : J = J') (y : C.space J) (x : C.space I) :
    GA.Foot P I' J' (spaceCast C eJ y) (spaceCast C eI x) ↔ GA.Foot P I J y x := by
  subst eI eJ
  rfl

private def closedTopHomeo {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {D : FlowCategoryDiagram Y Q} {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
    {R : Type} [CommRing R] (data : AugmentationData subB R)
    (t : FlowTriple Q) (s : D.X.Strata t) (I : Finset (cornerIndex D subB.index t s)) :
    (closedA data t (le_refl s)).charts.space I ≃ₜ (subB.atlas t s).atlas.charts.space I where
  toFun y := y.val
  invFun y := ⟨y, ((subB.atlas t s).chartLevel I y).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private theorem bd_closedTop_iff {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {D : FlowCategoryDiagram Y Q} {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
    {R : Type} [CommRing R] (data : AugmentationData subB R)
    (t : FlowTriple Q) (s : D.X.Strata t) (I : Finset (cornerIndex D subB.index t s))
    (y : (closedA data t (le_refl s)).charts.space I) :
    y ∈ (closedA data t (le_refl s)).charts.bd I ↔
      y.val ∈ (subB.atlas t s).atlas.charts.bd I := by
  rw [← (subB.atlas t s).chart_bd I, Set.mem_preimage]
  have hb : (subB.atlas t s).baseStrata.boundary = {v : CornerStrata D t s | v.1 < s} := by
    rw [subB.baseStrata_eq t s]
    rfl
  rw [hb]
  rfl

private theorem image_image_eq {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (f : ι → κ) (g : κ → μ) (fg : ι → μ) (hfg : ∀ a, fg a = g (f a)) (I : Finset ι) :
    (I.image f).image g = I.image fg := by
  ext c
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, hfg a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, (hfg a).symm⟩

private theorem isRestriction_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    {labP : GA.Labels.{0, 0} ι} {labQ : GA.Labels.{0, 0} κ} {labT : GA.Labels.{0, 0} μ}
    {P : GA.PreAtlas X labP} {Q : GA.PreAtlas Y labQ} {T : GA.PreAtlas Z labT}
    {f : ι → κ} {g : κ → μ} {fg : ι → μ} (hfg : ∀ a, fg a = g (f a))
    {r1 : X → Y → Prop} {r2 : Y → Z → Prop} {r12 : X → Z → Prop}
    (hr12 : ∀ x z, r12 x z ↔ ∃ y, r1 x y ∧ r2 y z)
    {h1 : ∀ I : Finset ι, P.charts.space I ≃ₜ Q.charts.space (I.image f)}
    {h2 : ∀ J : Finset κ, Q.charts.space J ≃ₜ T.charts.space (J.image g)}
    (R1 : IsRestriction P Q f r1 h1) (R2 : IsRestriction Q T g r2 h2) :
    IsRestriction P T fg r12 (fun I =>
      (h1 I).trans ((h2 (I.image f)).trans (spaceCastHomeo T.charts (image_image_eq f g fg hfg I)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [hfg a, hfg b] at hab
    exact R1.1 (R2.1 hab)
  · intro a
    rw [hfg a]
    exact (R2.2.1 (f a)).trans (R1.2.1 a)
  · intro I gP gT hheq y
    have eI := image_image_eq f g fg hfg I
    let gT' : GA.Gamma labT ((I.image f).image g) := fun c => gT ⟨c.1, eI ▸ c.2⟩
    let gQ : GA.Gamma labQ (I.image f) := fun b =>
      cast (congrArg IndexLabel.Γ (R2.2.1 b.1))
        (gT' ⟨g b.1, Finset.mem_image_of_mem g b.2⟩)
    have hheq2 : ∀ b : ↥(I.image f),
        HEq (gT' ⟨g b.1, Finset.mem_image_of_mem g b.2⟩) (gQ b) := by
      intro b
      exact (cast_heq (congrArg IndexLabel.Γ (R2.2.1 b.1)) _).symm
    have hheq1 : ∀ a : ↥I, HEq (gQ ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (gP a) := by
      intro a
      have hcast := cast_heq (congrArg IndexLabel.Γ (R2.2.1 (f a.1)))
        (gT' ⟨g (f a.1), Finset.mem_image_of_mem g (Finset.mem_image_of_mem f a.2)⟩)
      have hidx : HEq (gT' ⟨g (f a.1), Finset.mem_image_of_mem g (Finset.mem_image_of_mem f a.2)⟩)
          (gT ⟨fg a.1, Finset.mem_image_of_mem fg a.2⟩) := by
        change HEq (gT ⟨g (f a.1), _⟩) (gT ⟨fg a.1, _⟩)
        have hfga := hfg a.1
        congr 1
        exact Subtype.ext hfga.symm
      exact hcast.trans (hidx.trans (hheq a))
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    rw [R1.2.2.1 I gP gQ hheq1 y, R2.2.2.1 (I.image f) gQ gT' hheq2 (h1 I y)]
    refine (spaceCast_act T.charts eI gT' _).trans ?_
    congr 1
  · intro I a y
    have eI := image_image_eq f g fg hfg I
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    have h1c := R1.2.2.2.1 I a y
    have h2c := R2.2.2.2.1 (I.image f) ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ (h1 I y)
    have hsc := spaceCast_coord T.charts eI (fg a.1) (Finset.mem_image_of_mem fg a.2)
      (h2 (I.image f) (h1 I y))
    have hcoord_eq : HEq (T.charts.coord ((I.image f).image g)
        ⟨fg a.1, eI.symm ▸ Finset.mem_image_of_mem fg a.2⟩ (h2 (I.image f) (h1 I y)))
        (T.charts.coord ((I.image f).image g)
          ⟨g (f a.1), Finset.mem_image_of_mem g (Finset.mem_image_of_mem f a.2)⟩
          (h2 (I.image f) (h1 I y))) := by
      have hfga := hfg a.1
      congr 1
      exact Subtype.ext hfga
    exact (heq_of_eq hsc).trans (hcoord_eq.trans (h2c.trans h1c))
  · intro I J hIJ y
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    rw [spaceCast_foot_mem T.charts (image_image_eq f g fg hfg I) (image_image_eq f g fg hfg J)]
    exact (R1.2.2.2.2.1 I J hIJ y).trans
      (R2.2.2.2.2.1 (I.image f) (J.image f) (Finset.image_subset_image hIJ) (h1 I y))
  · intro I y
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    rw [spaceCast_reg T.charts (image_image_eq f g fg hfg I)]
    exact (R1.2.2.2.2.2.1 I y).trans (R2.2.2.2.2.2.1 (I.image f) (h1 I y))
  · intro I y
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    rw [spaceCast_bd_mem T.charts (image_image_eq f g fg hfg I)]
    exact (R1.2.2.2.2.2.2.1 I y).trans (R2.2.2.2.2.2.2.1 (I.image f) (h1 I y))
  · intro I J y x
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    rw [spaceCast_foot_iff T.transitions (image_image_eq f g fg hfg I) (image_image_eq f g fg hfg J)]
    exact (R1.2.2.2.2.2.2.2.1 I J y x).trans
      (R2.2.2.2.2.2.2.2.1 (I.image f) (J.image f) (h1 J y) (h1 I x))
  · intro x
    obtain ⟨y, hy⟩ := R1.2.2.2.2.2.2.2.2.1 x
    obtain ⟨z, hz⟩ := R2.2.2.2.2.2.2.2.2.1 y
    exact ⟨z, (hr12 x z).2 ⟨y, hy, hz⟩⟩
  · intro z
    obtain ⟨y, hy⟩ := R2.2.2.2.2.2.2.2.2.2.1 z
    obtain ⟨x, hx⟩ := R1.2.2.2.2.2.2.2.2.2.1 y
    exact ⟨x, (hr12 x z).2 ⟨y, hx, hy⟩⟩
  · intro x z hxz
    obtain ⟨y, hy1, hy2⟩ := (hr12 x z).1 hxz
    simp only [Homeomorph.trans_apply, spaceCastHomeo_apply]
    have hsc := spaceCast_heq T.charts (image_image_eq f g fg hfg (∅ : Finset ι))
      (h2 ((∅ : Finset ι).image f) (h1 ∅ (P.base x)))
    have hb1 : h1 ∅ (P.base x) = Q.base y := eq_of_heq (R1.2.2.2.2.2.2.2.2.2.2 x y hy1)
    have hb2 := R2.2.2.2.2.2.2.2.2.2.2 y z hy2
    exact hsc.trans ((heq_of_eq (congrArg (h2 ((∅ : Finset ι).image f)) hb1)).trans hb2)

end Aux

/-! ### 1. `GeomReferenceStatement` -/

theorem geomReference : GeomReferenceStatement := by
  intro c t s
  refine ⟨fun I => (closedTopHomeo c.data t s I).trans (c.hc t s I), fun _ _ => rfl, ?_⟩
  have R := c.restriction t s
  refine ⟨R.1, R.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I g g' hheq y
    exact R.2.2.1 I g g' hheq y.val
  · intro I a y
    exact R.2.2.2.1 I a y.val
  · intro I J hIJ y
    exact R.2.2.2.2.1 I J hIJ y.val
  · intro I y
    exact R.2.2.2.2.2.1 I y.val
  · intro I y
    exact (bd_closedTop_iff c.data t s I y).trans (R.2.2.2.2.2.2.1 I y.val)
  · intro I J y x
    exact (foot_closed (c.subB.atlas t s) (c.data.valid t s) ⟨s, le_refl s⟩ I J y x).trans
      (R.2.2.2.2.2.2.2.1 I J y.val x.val)
  · intro x
    exact ⟨x.val, rfl⟩
  · intro z
    exact ⟨⟨z, ((c.subB.atlas t s).baseStrata.level z).property⟩, rfl⟩
  · rintro x z rfl
    exact R.2.2.2.2.2.2.2.2.2.2 x.val x.val rfl

/-! ### 2. `ExtendMapValueStatement` -/

theorem extendMapValue (H : FaceComponentValueStatement) : ExtendMapValueStatement := by
  intro Y Q D subB _ R _ data t s u h μ _ d' pA O eA hcomp hloc f m href fu mu hfu hmu
    x x' hxx' hlevel sx uP uQ y0 hy0
  -- Base map `iA : (X_{≤ s} in A_{≥ u}) → CornerSpace D t s`.
  have hlev_eq : ∀ w : CornerSpace D t u,
      ((subB.atlas t u).baseStrata.level w).1 = (D.stratification t).level w.val := by
    intro w
    rw [subB.baseStrata_eq t u]
    rfl
  let iA : ↥(closedStratum (subB.atlas t u).baseStrata ⟨s, h⟩) → CornerSpace D t s := fun z =>
    ⟨z.val.val, by
      have hz : ((subB.atlas t u).baseStrata.level z.val).1 ≤ s := z.property
      rw [hlev_eq z.val] at hz
      exact hz⟩
  have hiA_x : iA x = x'.val := Subtype.ext hxx'.symm
  -- Build `IsReference (closedA data t h) pA fu mu iA`.
  obtain ⟨hQ, hmQ, hRQ⟩ := href
  have hQ_from_s : IsRestriction (subB.atlas t s).atlas.toPre pA.toPre f (fun z w => w = z)
      (fun J => (closedTopHomeo data t s J).symm.trans (hQ J)) := by
    refine ⟨hRQ.1, hRQ.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro J g g' hheq y
      exact hRQ.2.2.1 J g g' hheq ((closedTopHomeo data t s J).symm y)
    · intro J a y
      exact hRQ.2.2.2.1 J a ((closedTopHomeo data t s J).symm y)
    · intro J J' hJJ' y
      exact hRQ.2.2.2.2.1 J J' hJJ' ((closedTopHomeo data t s J).symm y)
    · intro J y
      exact hRQ.2.2.2.2.2.1 J ((closedTopHomeo data t s J).symm y)
    · intro J y
      exact (bd_closedTop_iff data t s J ((closedTopHomeo data t s J).symm y)).symm.trans
        (hRQ.2.2.2.2.2.2.1 J ((closedTopHomeo data t s J).symm y))
    · intro J J' y x0
      exact (foot_closed (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ J J'
        ((closedTopHomeo data t s J').symm y) ((closedTopHomeo data t s J).symm x0)).symm.trans
        (hRQ.2.2.2.2.2.2.2.1 J J' ((closedTopHomeo data t s J').symm y)
          ((closedTopHomeo data t s J).symm x0))
    · intro z
      exact ⟨z, rfl⟩
    · intro w
      exact ⟨w, rfl⟩
    · intro z w hzw
      subst hzw
      exact hRQ.2.2.2.2.2.2.2.2.2.2 ⟨w, ((subB.atlas t s).baseStrata.level w).property⟩ w rfl
  have hP_isRestr := isRestriction_comp (f := restrIdx subB.index h) (g := f) (fg := fu) hfu
    (r1 := fun x y => y.1 = x.1.1) (r2 := fun y w => w = y) (r12 := fun z w => w = iA z)
    (fun z w => ⟨fun hzw => ⟨iA z, rfl, hzw⟩,
      fun ⟨y, hy1, hy2⟩ => by rw [hy2]; exact Subtype.ext hy1⟩)
    (data.ident.restr_isRestriction t s u h) hQ_from_s
  have hrefP : IsReference (closedA data t h) pA fu mu iA := by
    refine ⟨_, ?_, hP_isRestr⟩
    intro I y
    have h1 := hmu I y
    refine eq_of_heq (h1.trans ?_)
    have hm1 := hmQ (I.image (restrIdx subB.index h))
      ⟨data.ident.restr t s u h I ⟨y.val, y.property⟩,
        ((subB.atlas t s).chartLevel _ _).property⟩
    have hrhs :
        ((data.ident.restr t s u h I).trans
          (((closedTopHomeo data t s (I.image (restrIdx subB.index h))).symm.trans
            (hQ (I.image (restrIdx subB.index h)))).trans
          (spaceCastHomeo pA.toPre.charts
            (image_image_eq (restrIdx subB.index h) f fu hfu I)))) y =
        spaceCast pA.charts (image_image_eq (restrIdx subB.index h) f fu hfu I)
          (hQ (I.image (restrIdx subB.index h))
            ⟨data.ident.restr t s u h I ⟨y.val, y.property⟩,
              ((subB.atlas t s).chartLevel _ _).property⟩) := by
      simp only [Homeomorph.trans_apply]
      exact spaceCastHomeo_apply pA.toPre.charts
        (image_image_eq (restrIdx subB.index h) f fu hfu I) _
    rw [hm1]
    exact (spaceCast_heq pA.charts (image_image_eq (restrIdx subB.index h) f fu hfu I) _).symm.trans
      (heq_of_eq hrhs.symm)
  -- Homeomorphism and boundary preservation for `restrMap data t (le_refl s) h`.
  let φ := restrMap data t (le_refl s) h
  have hφ_homeo : ∀ (I : Finset (cornerIndex D subB.index t u))
      (K : Finset ↥(Set.range (restrIdx subB.index h)))
      (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K),
      IsHomeomorph (φ.chart I K hIK) ∧
        ∀ y, y ∈ (closedA data t h).charts.bd I ↔
          φ.chart I K hIK y ∈ ((closedA data t (le_refl s)).restrict
            (Set.range (restrIdx subB.index h)) (data.restrValid t s u s (le_refl s) h)).charts.bd K := by
    intro I K hIK
    have eIK : I.image (restrIdx subB.index h) =
        GA.upSet (Set.range (restrIdx subB.index h)) K :=
      upSet_image_eq (subB.atlas t u) (subB.atlas t s) ((subB.atlas t u).closedStratumPre ⟨s, h⟩)
        (restrIdx subB.index h) (fun x y => y.1 = x.1.1) (data.ident.restr t s u h)
        (data.ident.restr_isRestriction t s u h) I K hIK
    let eHomeo : (closedA data t h).charts.space I ≃ₜ
        ((closedA data t (le_refl s)).restrict (Set.range (restrIdx subB.index h))
          (data.restrValid t s u s (le_refl s) h)).charts.space K :=
      (data.ident.restr t s u h I).trans
        ((spaceCastHomeo (subB.atlas t s).atlas.charts eIK).trans
          (closedTopHomeo data t s (GA.upSet (Set.range (restrIdx subB.index h)) K)).symm)
    have hfun : (φ.chart I K hIK : _ → _) = eHomeo := by
      ext y
      simp only [eHomeo, Homeomorph.trans_apply, spaceCastHomeo_apply]
      rfl
    refine ⟨hfun ▸ eHomeo.isHomeomorph, fun y => ?_⟩
    show ((subB.atlas t u).chartLevel I y.val).1 < s ↔
      ((subB.atlas t s).chartLevel (GA.upSet (Set.range (restrIdx subB.index h)) K)
        (spaceCast (subB.atlas t s).atlas.charts eIK
          (data.ident.restr t s u h I ⟨y.val, y.property⟩))).1 < s
    rw [chartLevel_spaceCast (subB.atlas t s) eIK, data.ident.restr_level t s u h I ⟨y.val, y.property⟩]
  -- Fundamental cycle property.
  have hz : CycleProduct.IsFund R (closedA data t (le_refl s)).lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx subB.index h)) Finset.univ)
      (data.restrCycle t s u h).val :=
    ((CycleProduct.proved.2 R).1 _ _ _ _).2
      ⟨(data.restrCycle t s u h).closed, (data.restrCycle t s u h).fundamental⟩
  -- Compatibility of `mu` with `m ∘ φ.chart`.
  have hmu_compat : ∀ (I : Finset (cornerIndex D subB.index t u))
      (K : Finset ↥(Set.range (restrIdx subB.index h)))
      (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
      (y : (closedA data t h).charts.space I),
      HEq (mu I y) (m (GA.upSet (Set.range (restrIdx subB.index h)) K) (φ.chart I K hIK y)) := by
    intro I K hIK y
    refine (hmu I y).trans ?_
    have eIK : I.image (restrIdx subB.index h) =
        GA.upSet (Set.range (restrIdx subB.index h)) K :=
      upSet_image_eq (subB.atlas t u) (subB.atlas t s) ((subB.atlas t u).closedStratumPre ⟨s, h⟩)
        (restrIdx subB.index h) (fun x y => y.1 = x.1.1) (data.ident.restr t s u h)
        (data.ident.restr_isRestriction t s u h) I K hIK
    change HEq
      (m (I.image (restrIdx subB.index h))
        ⟨data.ident.restr t s u h I ⟨y.val, y.property⟩, _⟩)
      (m (GA.upSet (Set.range (restrIdx subB.index h)) K)
        ⟨spaceCast (subB.atlas t s).atlas.charts eIK
          (data.ident.restr t s u h I ⟨y.val, y.property⟩), _⟩)
    have hstep : ∀ (J : Finset (cornerIndex D subB.index t s))
        (e : I.image (restrIdx subB.index h) = J)
        (z : (subB.atlas t s).atlas.charts.space (I.image (restrIdx subB.index h)))
        (hz1 : (subB.atlas t s).chartLevel (I.image (restrIdx subB.index h)) z ≤ ⟨s, le_refl s⟩)
        (hz2 : (subB.atlas t s).chartLevel J (spaceCast (subB.atlas t s).atlas.charts e z) ≤ ⟨s, le_refl s⟩),
        HEq (m (I.image (restrIdx subB.index h)) ⟨z, hz1⟩)
          (m J ⟨spaceCast (subB.atlas t s).atlas.charts e z, hz2⟩) := by
      intro J e z hz1 hz2
      cases e
      exact HEq.rfl
    exact hstep _ eIK _ _ _
  -- Base compatibility `φ.chart ∅ ∅ h0 (P.base x) ≍ Q.base x'`.
  have hbase : ∀ h0 : ∀ a : cornerIndex D subB.index t u,
      a ∈ (∅ : Finset (cornerIndex D subB.index t u)) ↔
        φ.idx a ∈ (∅ : Finset ↥(Set.range (restrIdx subB.index h))),
      HEq (φ.chart ∅ ∅ h0 ((closedA data t h).base x))
        ((closedA data t (le_refl s)).base x') := by
    intro h0
    have hb := (data.ident.restr_isRestriction t s u h).2.2.2.2.2.2.2.2.2.2 x x'.val hxx'
    have hb_eq : data.ident.restr t s u h ∅ ((closedA data t h).base x) =
        (subB.atlas t s).atlas.base x'.val := eq_of_heq hb
    exact heq_of_eq (Subtype.ext hb_eq)
  -- Existence of an interior regular point over `x`.
  have hex_reg : ∃ (I : Finset (cornerIndex D subB.index t u))
      (y : (closedA data t h).Regular I)
      (_ : GA.Foot (closedA data t h).transitions ∅ I y.val ((closedA data t h).base x))
      (hy : y.val ∉ (closedA data t h).charts.bd I),
      ∀ (w : GA.ObsLine (closedA data t h).lab I R)
        (c : GA.interiorLine (closedA data t h) I y R),
        RefValue (closedA data t h) R pA O eA fu mu (iA x) (hiA_x.symm ▸ sx) I y hy w c ↔
          RefValue (closedA data t h) R pA O eA fu mu x'.val sx I y hy w c := by
    obtain ⟨I, y, hyreg, hfoot⟩ := (closedA data t h).covering x
    have hfoot' := (foot_closed (subB.atlas t u) (data.valid t u) ⟨s, h⟩ ∅ I y
      ((closedA data t h).base x)).1 hfoot
    have hlev : (subB.atlas t u).chartLevel I y.val = ⟨s, h⟩ := by
      rw [(subB.atlas t u).agree.2.2 ∅ I y.val _ hfoot']
      change (subB.atlas t u).chartLevel ∅ ((subB.atlas t u).atlas.base x.val) = ⟨s, h⟩
      rw [(subB.atlas t u).agree.2.1 x.val, hlevel]
    have hybd : y ∉ (closedA data t h).charts.bd I := by
      intro hlt
      change (subB.atlas t u).chartLevel I y.val < ⟨s, h⟩ at hlt
      rw [hlev] at hlt
      exact lt_irrefl _ hlt
    refine ⟨I, ⟨y, hyreg⟩, hfoot, hybd, fun w c => ?_⟩
    have hEq : ∀ (z : CornerSpace D t s) (hz : iA x = z) (sz : R ⊗[ℤ] (O.fiber z)),
        RefValue (closedA data t h) R pA O eA fu mu (iA x) (hz.symm ▸ sz) I ⟨y, hyreg⟩ hybd w c ↔
          RefValue (closedA data t h) R pA O eA fu mu z sz I ⟨y, hyreg⟩ hybd w c := by
      rintro z rfl sz; exact Iff.rfl
    exact hEq x'.val hiA_x sx
  -- Apply `H`.
  have hy0' : HasRefValueAt (closedA data t h) R (data.units t u) uP pA O eA fu mu x (iA x)
      (hiA_x.symm ▸ sx) y0 := by
    have hEq : ∀ (z : CornerSpace D t s) (hz : iA x = z) (sz : R ⊗[ℤ] (O.fiber z)),
        HasRefValueAt (closedA data t h) R (data.units t u) uP pA O eA fu mu x z sz y0 →
        HasRefValueAt (closedA data t h) R (data.units t u) uP pA O eA fu mu x (iA x) (hz.symm ▸ sz) y0 := by
      rintro z rfl sz h0; exact h0
    exact hEq x'.val hiA_x sx hy0
  exact H R (closedA data t h) (closedA data t (le_refl s)) (data.units t u) (data.units t s)
    (Set.range (restrIdx subB.index h)) (data.restrValid t s u s (le_refl s) h)
    (fun a => data.units t s a.val) φ hφ_homeo
    (fun a v => (Classical.choose_spec (Classical.choose_spec
      (indexLabel_iso ((data.ident.restr_isRestriction t s u h).2.1 a).symm))).2.1 v)
    (data.restrCycle t s u h).val hz
    pA O eA hcomp hloc fu mu iA hrefP
    pA O eA hcomp hloc f m Subtype.val ⟨hQ, hmQ, hRQ⟩
    fu mu hfu hmu_compat x x' hbase (hiA_x.symm ▸ sx) sx hex_reg uP uQ y0 hy0'

/-! ### 3. `FaceVirtualValueStatement` -/

theorem faceVirtualValue (H : FaceComponentValueStatement) : FaceVirtualValueStatement := by
  intro Y Q D subB _ R _ data T X d s μ μ' _ _ d' e'
    pA O eA hcompA hlocA fA mA hrefA
    pB O' eB hcompB hlocB fB mB hrefB
    fP mP hfP hmP x _ x' hxx' sA sB hex_reg uP uQ y0 hy0
  let φ := faceRestrMap data d (le_refl s)
  have hφ_homeo : ∀ (I : Finset (cornerIndex D subB.index X s))
      (K : Finset ↥(Set.range (faceIdx subB.index d s)))
      (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K),
      IsHomeomorph (φ.chart I K hIK) ∧
        ∀ y, y ∈ (closedA data X (le_refl s)).charts.bd I ↔
          φ.chart I K hIK y ∈ ((closedA data T (le_refl (faceStratum D.X d s))).restrict
            (Set.range (faceIdx subB.index d s)) (data.faceValid d s s (le_refl s))).charts.bd K := by
    intro I K hIK
    have eIK : I.image (faceIdx subB.index d s) =
        GA.upSet (Set.range (faceIdx subB.index d s)) K :=
      upSet_image_eq (subB.atlas X s) (subB.atlas T (faceStratum D.X d s))
        (subB.atlas X s).atlas.toPre (faceIdx subB.index d s)
        (fun x y => y.1 = D.X.toFModuleData.faceMap d x.1) (data.ident.face d s)
        (data.ident.face_isRestriction d s) I K hIK
    let eHomeo : (closedA data X (le_refl s)).charts.space I ≃ₜ
        ((closedA data T (le_refl (faceStratum D.X d s))).restrict
          (Set.range (faceIdx subB.index d s)) (data.faceValid d s s (le_refl s))).charts.space K :=
      (closedTopHomeo data X s I).trans
        ((data.ident.face d s I).trans
          ((spaceCastHomeo (subB.atlas T (faceStratum D.X d s)).atlas.charts eIK).trans
            (closedTopHomeo data T (faceStratum D.X d s)
              (GA.upSet (Set.range (faceIdx subB.index d s)) K)).symm))
    have hfun : (φ.chart I K hIK : _ → _) = eHomeo := by
      ext y
      simp only [eHomeo, Homeomorph.trans_apply, spaceCastHomeo_apply]
      rfl
    refine ⟨hfun ▸ eHomeo.isHomeomorph, fun y => ?_⟩
    refine (bd_closedTop_iff data X s I y).trans ?_
    refine ((data.ident.face_isRestriction d s).2.2.2.2.2.2.1 I y.val).trans ?_
    refine (spaceCast_bd_mem (subB.atlas T (faceStratum D.X d s)).atlas.charts eIK
      (data.ident.face d s I y.val)).symm.trans ?_
    exact (bd_closedTop_iff data T (faceStratum D.X d s)
      (GA.upSet (Set.range (faceIdx subB.index d s)) K) (φ.chart I K hIK y)).symm
  have hz : CycleProduct.IsFund R (closedA data T (le_refl (faceStratum D.X d s))).lab
      (Finset.univ \ GA.upSet (Set.range (faceIdx subB.index d s)) Finset.univ)
      (data.faceCycle d s).val :=
    ((CycleProduct.proved.2 R).1 _ _ _ _).2
      ⟨(data.faceCycle d s).closed, (data.faceCycle d s).fundamental⟩
  have hmP_compat : ∀ (I : Finset (cornerIndex D subB.index X s))
      (K : Finset ↥(Set.range (faceIdx subB.index d s)))
      (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
      (y : (closedA data X (le_refl s)).charts.space I),
      HEq (mP I y) (mB (GA.upSet (Set.range (faceIdx subB.index d s)) K) (φ.chart I K hIK y)) := by
    intro I K hIK y
    refine (hmP I y).trans ?_
    have eIK : I.image (faceIdx subB.index d s) =
        GA.upSet (Set.range (faceIdx subB.index d s)) K :=
      upSet_image_eq (subB.atlas X s) (subB.atlas T (faceStratum D.X d s))
        (subB.atlas X s).atlas.toPre (faceIdx subB.index d s)
        (fun x y => y.1 = D.X.toFModuleData.faceMap d x.1) (data.ident.face d s)
        (data.ident.face_isRestriction d s) I K hIK
    exact map_spaceCast_heq (fun K z => mB K z) eIK (data.ident.face d s I y.val) _ _
  have hbase : ∀ h0 : ∀ a : cornerIndex D subB.index X s,
      a ∈ (∅ : Finset (cornerIndex D subB.index X s)) ↔
        φ.idx a ∈ (∅ : Finset ↥(Set.range (faceIdx subB.index d s))),
      HEq (φ.chart ∅ ∅ h0 ((closedA data X (le_refl s)).base x))
        ((closedA data T (le_refl (faceStratum D.X d s))).base x') := by
    intro h0
    have hb := (data.ident.face_isRestriction d s).2.2.2.2.2.2.2.2.2.2 x.val x'.val hxx'
    have hb_eq : data.ident.face d s ∅ ((subB.atlas X s).atlas.base x.val) =
        (subB.atlas T (faceStratum D.X d s)).atlas.base x'.val := eq_of_heq hb
    exact heq_of_eq (Subtype.ext hb_eq)
  have hres := H R (closedA data X (le_refl s)) (closedA data T (le_refl (faceStratum D.X d s)))
    (data.units X s) (data.units T (faceStratum D.X d s))
    (Set.range (faceIdx subB.index d s)) (data.faceValid d s s (le_refl s))
    (fun a => data.units T (faceStratum D.X d s) a.val) φ hφ_homeo
    (fun a v => (Classical.choose_spec (Classical.choose_spec
      (indexLabel_iso ((data.ident.face_isRestriction d s).2.1 a).symm))).2.1 v)
    (data.faceCycle d s).val hz
    pA O eA hcompA hlocA fA mA Subtype.val hrefA
    pB O' eB hcompB hlocB fB mB Subtype.val hrefB
    fP mP hfP hmP_compat x x' hbase sA sB hex_reg uP uQ y0 hy0
  -- `faceVirtual data d (le_refl s) = (1 : ℤ) • faceComponent ... = faceComponent ...`.
  have hfv : (((faceVirtual data d (le_refl s)).f 0).hom y0) =
      (((faceComponent (closedA data X (le_refl s))
        (closedA data T (le_refl (faceStratum D.X d s)))
        (data.units X s) (data.units T (faceStratum D.X d s))
        (Set.range (faceIdx subB.index d s)) (data.faceValid d s s (le_refl s))
        (fun a => data.units T (faceStratum D.X d s) a.val) φ
        (data.faceCycle d s).val (data.faceCycle d s).closed).f 0).hom y0) := by
    change (((1 : ℤ) • faceComponent _ _ _ _ _ _ _ _ _ _).f 0).hom y0 = _
    rw [one_zsmul]
  rw [hfv]
  exact hres

/-! ### Main theorem -/

theorem proved :
    FaceComponentValueStatement →
    ExtendMapValueStatement ∧ FaceVirtualValueStatement ∧ GeomReferenceStatement :=
  fun H => ⟨extendMapValue H, faceVirtualValue H, geomReference⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst

end
