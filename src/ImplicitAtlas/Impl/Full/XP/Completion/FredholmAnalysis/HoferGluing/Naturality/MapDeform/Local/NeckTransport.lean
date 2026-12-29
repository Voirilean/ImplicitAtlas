import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local.StabilizePad
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.GramContinuity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic

/-!
# Pointwise stabilizable neck-length transport along a pregluing family

Given a pregluing family `d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂` whose glued operators
are each stabilizable at auxiliary dimension `N`, constructs a `FloerTransport` joining
`(d ⟨Lmin, ...⟩).glued` to `(d ⟨Lmax, ...⟩).glued` satisfying `FloerPathPointwiseStabilizable t N`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

section NeckTransport

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private def mkConjugation {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (hD : fredholmCondition D) :
    Conjugation D e f :=
  let kerEquiv : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f) :=
    { toFun := fun a => ⟨e a.1, by
        have ha : D a.1 = 0 := a.2
        change f (D (e.symm (e a.1))) = 0
        rw [e.symm_apply_apply, ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.1, by
        have hb : f (D (e.symm b.1)) = 0 := b.2
        exact f.injective (hb.trans (map_zero f).symm)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun c a => Subtype.ext (_root_.map_smul e c a.1) }
  let cokerEquiv : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f) :=
    Submodule.Quotient.equiv (LinearMap.range D.toLinearMap)
      (LinearMap.range (conjugated D e f).toLinearMap) f.toLinearEquiv (by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          refine ⟨e w, ?_⟩
          change f (D (e.symm (e w))) = f (D w)
          rw [e.symm_apply_apply]
        · rintro ⟨w, rfl⟩
          exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩)
  { ker := kerEquiv
    ker_apply := fun _ => rfl
    coker := cokerEquiv
    coker_apply := fun _ => rfl
    fredholm := by
      have hclosed : IsClosed (LinearMap.range (conjugated D e f).toLinearMap : Set Y) := by
        have hrange : (LinearMap.range (conjugated D e f).toLinearMap : Set Y) =
            f '' (LinearMap.range D.toLinearMap : Set Y₁) := by
          ext y
          simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_image]
          constructor
          · rintro ⟨w, rfl⟩
            exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
            refine ⟨e w, ?_⟩
            change f (D (e.symm (e w))) = f (D w)
            rw [e.symm_apply_apply]
        rw [hrange]
        exact f.toHomeomorph.isClosed_image.mpr hD.1
      letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
      letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
      exact ⟨hclosed, LinearEquiv.finiteDimensional kerEquiv, LinearEquiv.finiteDimensional cokerEquiv⟩ }

private theorem pulledOp_eq {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {V : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData V)
    (hγV : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ V)
    (D : ∀ x : V, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x : V, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
      (g.toTrivialization.tgtModel x) (D x))
    (L : Set.Icc Lmin Lmax) :
    conjugated (d L).glued.op (pulledSrcEquiv d hd L₀ g hγV L) (pulledTgtEquiv d hd L₀ g hγV L) =
      g.toTrivialization.pull D ⟨(preglueStage d hd L).includeData, hγV L⟩ := by
  let x : V := ⟨(preglueStage d hd L).includeData, hγV L⟩
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let eW := Classical.choose (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
    (g.toTrivialization.Ws x) (d L).glued.src (g.toTrivialization.srcModel x))
  let eY := Classical.choose (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
    (g.toTrivialization.Ys x) (d L).glued.tgt (g.toTrivialization.tgtModel x))
  have heW := (Classical.choose_spec (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
    (g.toTrivialization.Ws x) (d L).glued.src (g.toTrivialization.srcModel x))).1
  have heY := (Classical.choose_spec (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
    (g.toTrivialization.Ys x) (d L).glued.tgt (g.toTrivialization.tgtModel x))).1
  have hcomm := (d L).glued.models.commutes (hD x) heW heY
  ext w
  change (g.toTrivialization.tgtIso x).symm (eY ((d L).glued.op
    (eW.symm (g.toTrivialization.srcIso x w)))) =
    (g.toTrivialization.tgtIso x).symm (D x (g.toTrivialization.srcIso x w))
  congr 1
  rw [hcomm, eW.apply_symm_apply]

private theorem continuousAt_preglue_chartJ {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (α : unitInterval → Set.Icc Lmin Lmax) (hα : Continuous α)
    (b : T.M) (τ₀ : unitInterval) (s₀ : ℝ) (w₀ : T.E)
    (hw₀ : w₀ ∈ (extChartAt T.I b).target) :
    ContinuousAt (fun z : unitInterval × ℝ × T.E =>
      floerChartJ ((d (α z.1)).glued.stage.path.J z.2.1) b z.2.2) (τ₀, s₀, w₀) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  rcases lt_trichotomy s₀ 0 with hlt | heq | hgt
  · have hc_m2 : ContinuousAt (fun z : unitInterval × ℝ × T.E =>
        floerChartJ (m₂.stage.path.J (z.2.1 + (α z.1).1)) b z.2.2) (τ₀, s₀, w₀) :=
      ((chartJ_smooth m₂.stage.path b).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_extChartAt_target b)).mem_nhds ⟨mem_univ _, hw₀⟩)).comp
        (f := fun z : unitInterval × ℝ × T.E => (z.2.1 + (α z.1).1, z.2.2))
        (((continuous_fst.comp continuous_snd).add (continuous_subtype_val.comp (hα.comp continuous_fst))).prod_mk
          (continuous_snd.comp continuous_snd)).continuousAt
    refine hc_m2.congr ?_
    have hev : ∀ᶠ z : unitInterval × ℝ × T.E in 𝓝 (τ₀, s₀, w₀), z.2.1 < 0 :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds hlt)
    filter_upwards [hev] with z hz
    rw [((hd (α z.1)).2.2.2.2.1 z.2.1 hz.le).2]
  · have hq_cont : ContinuousAt (fun z : unitInterval × ℝ × T.E =>
        floerChartJ m₁.stage.path.minus b z.2.2) (τ₀, s₀, w₀) := by
      have hconst : m₁.stage.path.minus = m₁.stage.path.J (-(m₁.R : ℝ) - 1) :=
        ((m₁.stage.left (-(m₁.R : ℝ) - 1) (by linarith)).2).symm
      rw [hconst]
      exact ((chartJ_smooth m₁.stage.path b).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_extChartAt_target b)).mem_nhds ⟨mem_univ _, hw₀⟩)).comp
        (f := fun z : unitInterval × ℝ × T.E => (-(m₁.R : ℝ) - 1, z.2.2))
        (continuous_const.prod_mk (continuous_snd.comp continuous_snd)).continuousAt
    refine hq_cont.congr ?_
    have hev : ∀ᶠ z : unitInterval × ℝ × T.E in 𝓝 (τ₀, s₀, w₀), |z.2.1| < 1 / 2 := by
      have hc : Continuous (fun z : unitInterval × ℝ × T.E => |z.2.1|) :=
        continuous_abs.comp (continuous_fst.comp continuous_snd)
      have h0 : |s₀| < 1 / 2 := by rw [heq]; norm_num
      exact hc.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hev] with z hz
    have h1 := (abs_lt.1 hz).1
    have h2 := (abs_lt.1 hz).2
    have hJ_q : (d (α z.1)).glued.stage.path.J z.2.1 = m₁.stage.path.minus := by
      rcases le_total 0 z.2.1 with hge | hle
      · rw [((hd (α z.1)).2.2.2.1 z.2.1 hge).2]
        have hL := (hd (α z.1)).2.1
        exact (m₁.stage.left (z.2.1 - (α z.1).1) (by linarith)).2
      · rw [((hd (α z.1)).2.2.2.2.1 z.2.1 hle).2]
        have hL := (hd (α z.1)).2.2.1
        have hright := (m₂.stage.right (z.2.1 + (α z.1).1) (by linarith)).2
        rw [hright, ← hm]
    rw [hJ_q]
  · have hc_m1 : ContinuousAt (fun z : unitInterval × ℝ × T.E =>
        floerChartJ (m₁.stage.path.J (z.2.1 - (α z.1).1)) b z.2.2) (τ₀, s₀, w₀) :=
      ((chartJ_smooth m₁.stage.path b).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_extChartAt_target b)).mem_nhds ⟨mem_univ _, hw₀⟩)).comp
        (f := fun z : unitInterval × ℝ × T.E => (z.2.1 - (α z.1).1, z.2.2))
        (((continuous_fst.comp continuous_snd).sub (continuous_subtype_val.comp (hα.comp continuous_fst))).prod_mk
          (continuous_snd.comp continuous_snd)).continuousAt
    refine hc_m1.congr ?_
    have hev : ∀ᶠ z : unitInterval × ℝ × T.E in 𝓝 (τ₀, s₀, w₀), 0 < z.2.1 :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hgt)
    filter_upwards [hev] with z hz
    rw [((hd (α z.1)).2.2.2.1 z.2.1 hz.le).2]

private def preglueSegmentTransport {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {V : Set (FloerParameterFiber T p r k δ)}
    (hVopen : @IsOpen (FloerParameterFiber T p r k δ) (FloerOperatorTopology T p r k δ) V)
    (hx₀V : (preglueStage d hd L₀).includeData ∈ V)
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData V)
    (hγV : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ V)
    (D : ∀ x : V, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x : V, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
      (g.toTrivialization.tgtModel x) (D x))
    (hFred : ∀ x : V, fredholmCondition (D x))
    (L : Set.Icc Lmin Lmax) :
    FloerTransport (d L₀).glued (d L).glued := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  haveI : CompleteSpace g.W := g.completeW
  haveI : CompleteSpace g.Y := g.completeY
  have hα_mem : ∀ τ : unitInterval, (1 - (τ : ℝ)) * L₀.1 + (τ : ℝ) * L.1 ∈ Set.Icc Lmin Lmax := by
    intro τ
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
    exact ⟨by nlinarith [L₀.2.1, L.2.1], by nlinarith [L₀.2.2, L.2.2]⟩
  let α : unitInterval → Set.Icc Lmin Lmax := fun τ =>
    ⟨(1 - (τ : ℝ)) * L₀.1 + (τ : ℝ) * L.1, hα_mem τ⟩
  have hα_cont : Continuous α := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  have hα_zero : α 0 = L₀ := Subtype.ext (by simp [α])
  have hα_one : α 1 = L := Subtype.ext (by simp [α])
  letI : TopologicalSpace (FloerParameterFiber T p r k δ) := FloerOperatorTopology T p r k δ
  have hstage_cont : @Continuous (Set.Icc Lmin Lmax)
      (FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax)) inferInstance
      (FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)) (preglueStage d hd) :=
    continuous_preglueStage hm hLmin htube d hd
  have hγ_fib : Continuous (fun s : Set.Icc Lmin Lmax => (preglueStage d hd s).includeData) := by
    letI := FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)
    exact FloerStage.continuous_includeData.comp hstage_cont
  let β : unitInterval → V := fun τ => ⟨(preglueStage d hd (α τ)).includeData, hγV (α τ)⟩
  have hβ_cont : Continuous β := Continuous.subtype_mk (hγ_fib.comp hα_cont) _
  have hDcont : Continuous (fun x : V => g.toTrivialization.pull D x) :=
    Operator.proved T p r k δ (preglueStage d hd L₀).includeData V hVopen hx₀V g D hD
  let eW₀ := pulledSrcEquiv d hd L₀ g hγV L₀
  let eY₀ := pulledTgtEquiv d hd L₀ g hγV L₀
  let eW₁ := pulledSrcEquiv d hd L₀ g hγV L
  let eY₁ := pulledTgtEquiv d hd L₀ g hγV L
  let conj₀ := mkConjugation (d L₀).glued.op eW₀ eY₀ (d L₀).glued.fredholm
  let conj₁ := mkConjugation (d L).glued.op eW₁ eY₁ (d L).glued.fredholm
  have hP0 : g.toTrivialization.pull D (β 0) = conjugated (d L₀).glued.op eW₀ eY₀ := by
    have h1 := (pulledOp_eq d hd L₀ g hγV D hD L₀).symm
    have hβ0 : β 0 = ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩ := by
      apply Subtype.ext; dsimp only [β]; rw [hα_zero]
    rw [hβ0]; exact h1
  have hP1 : g.toTrivialization.pull D (β 1) = conjugated (d L).glued.op eW₁ eY₁ := by
    have h1 := (pulledOp_eq d hd L₀ g hγV D hD L).symm
    have hβ1 : β 1 = ⟨(preglueStage d hd L).includeData, hγV L⟩ := by
      apply Subtype.ext; dsimp only [β]; rw [hα_one]
    rw [hβ1]; exact h1
  let pathOp : Path (⟨conjugated (d L₀).glued.op eW₀ eY₀, conj₀.fredholm⟩ : Locus g.W g.Y)
      (⟨conjugated (d L).glued.op eW₁ eY₁, conj₁.fredholm⟩ : Locus g.W g.Y) :=
    { toFun := fun τ => ⟨g.toTrivialization.pull D (β τ),
        (mkConjugation (D (β τ)) (g.toTrivialization.srcIso (β τ)).symm
          (g.toTrivialization.tgtIso (β τ)).symm (hFred (β τ))).fredholm⟩
      continuous_toFun := (hDcont.comp hβ_cont).subtype_mk _
      source' := Subtype.ext hP0
      target' := Subtype.ext hP1 }
  have hcont_out_seg : Continuous (fun z : unitInterval × PlaneCoord =>
      floerPoint (preglueStage d hd (α z.1)).map z.2) :=
    (continuous_preglue_outward htube d hd).comp (hα_cont.prodMap continuous_id)
  have hu0_cont : Continuous (fun y : PlaneCoord => floerPoint (preglueStage d hd L₀).map y) :=
    Tube.outward_cont (preglueStage d hd L₀).map true
  have hcont_src : FloerFibreContinuous (fun τ => (preglueStage d hd (α τ)).map)
      (fun τ y => g.toTrivialization.srcTransport (β τ) y) := by
    intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    have h0_src : floerPoint (preglueStage d hd L₀).map y₀ ∈ (extChartAt T.I x₁).source := by
      have := hz₀.1; dsimp only at this; rwa [hα_zero] at this
    have hτ_src : floerPoint (preglueStage d hd (α τ₀)).map y₀ ∈ (extChartAt T.I x₂).source := hz₀.2
    obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hPsm⟩ :=
      g.transport.smooth_in_charts _ _ (g.inDiagNbhd (β τ₀) y₀) x₁ x₂ h0_src hτ_src
    let P_chart : T.E × T.E → (T.E →L[ℝ] T.E) := fun p =>
      (T.toCoords x₂ ((extChartAt T.I x₂).symm p.2)).comp
        ((g.transport.map ((extChartAt T.I x₁).symm p.1) ((extChartAt T.I x₂).symm p.2)).comp
          (T.fromCoords x₁ ((extChartAt T.I x₁).symm p.1)))
    have hc1 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp
        ((continuousOn_extChartAt x₁).continuousAt ((isOpen_extChartAt_source x₁).mem_nhds h0_src))
        ((hu0_cont.comp continuous_snd).continuousAt (x := (τ₀, y₀)))
    have hc2 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp
        ((continuousOn_extChartAt x₂).continuousAt ((isOpen_extChartAt_source x₂).mem_nhds hτ_src))
        (hcont_out_seg.continuousAt (x := (τ₀, y₀)))
    have hP_at : ContinuousAt P_chart
        (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map y₀),
          extChartAt T.I x₂ (floerPoint (preglueStage d hd (α τ₀)).map y₀)) :=
      hPsm.continuousOn.continuousAt ((hV₁.prod hV₂).mem_nhds ⟨hm₁, hm₂⟩)
    have hsm_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        P_chart (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2),
          extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2))) (τ₀, y₀) :=
      ContinuousAt.comp (g := P_chart)
        (f := fun z : unitInterval × PlaneCoord =>
          (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2),
            extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)))
        hP_at (hc1.prod hc2)
    refine hsm_at.congr ?_
    have hev1 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
        floerPoint (preglueStage d hd L₀).map z.2 ∈ (extChartAt T.I x₁).source :=
      ((isOpen_extChartAt_source x₁).preimage (hu0_cont.comp continuous_snd)).mem_nhds h0_src
    have hev2 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
        floerPoint (preglueStage d hd (α z.1)).map z.2 ∈ (extChartAt T.I x₂).source :=
      ((isOpen_extChartAt_source x₂).preimage hcont_out_seg).mem_nhds hτ_src
    filter_upwards [hev1, hev2] with z h1 h2
    dsimp only [Function.comp_apply, P_chart, floerFibreCoord]
    rw [(extChartAt T.I x₁).left_inv h1, (extChartAt T.I x₂).left_inv h2, hα_zero]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hst := g.srcTransport_eq (β z.1) z.2 (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v)
    change g.toTrivialization.srcTransport (β z.1) z.2
        (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v) =
      g.transport.map (floerPoint (preglueStage d hd L₀).map z.2)
        (floerPoint (preglueStage d hd (α z.1)).map z.2)
        (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v) at hst
    exact congrArg (T.toCoords x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)) hst.symm
  have hcont_tgt : FloerFibreContinuous (fun τ => (preglueStage d hd (α τ)).map)
      (fun τ y => g.toTrivialization.tgtTransport (β τ) y) := by
    intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    have h0_src : floerPoint (preglueStage d hd L₀).map y₀ ∈ (extChartAt T.I x₁).source := by
      have := hz₀.1; dsimp only at this; rwa [hα_zero] at this
    have hτ_src : floerPoint (preglueStage d hd (α τ₀)).map y₀ ∈ (extChartAt T.I x₂).source := hz₀.2
    obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hPsm⟩ :=
      g.transport.smooth_in_charts _ _ (g.inDiagNbhd (β τ₀) y₀) x₁ x₂ h0_src hτ_src
    let P_chart : T.E × T.E → (T.E →L[ℝ] T.E) := fun p =>
      (T.toCoords x₂ ((extChartAt T.I x₂).symm p.2)).comp
        ((g.transport.map ((extChartAt T.I x₁).symm p.1) ((extChartAt T.I x₂).symm p.2)).comp
          (T.fromCoords x₁ ((extChartAt T.I x₁).symm p.1)))
    have hc1 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp
        ((continuousOn_extChartAt x₁).continuousAt ((isOpen_extChartAt_source x₁).mem_nhds h0_src))
        ((hu0_cont.comp continuous_snd).continuousAt (x := (τ₀, y₀)))
    have hc2 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp
        ((continuousOn_extChartAt x₂).continuousAt ((isOpen_extChartAt_source x₂).mem_nhds hτ_src))
        (hcont_out_seg.continuousAt (x := (τ₀, y₀)))
    have hs1 : ContinuousAt (fun z : unitInterval × PlaneCoord => z.2 1) (τ₀, y₀) :=
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt
    have hP_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        P_chart (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2),
          extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2))) (τ₀, y₀) :=
      ContinuousAt.comp (g := P_chart)
        (f := fun z : unitInterval × PlaneCoord =>
          (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2),
            extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)))
        (hPsm.continuousOn.continuousAt ((hV₁.prod hV₂).mem_nhds ⟨hm₁, hm₂⟩)) (hc1.prod hc2)
    have hJ1_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        floerChartJ ((d L₀).glued.stage.path.J (z.2 1)) x₁
          (extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2))) (τ₀, y₀) :=
      ContinuousAt.comp
        (g := fun p : ℝ × T.E => floerChartJ ((d L₀).glued.stage.path.J p.1) x₁ p.2)
        (f := fun z : unitInterval × PlaneCoord =>
          (z.2 1, extChartAt T.I x₁ (floerPoint (preglueStage d hd L₀).map z.2)))
        ((chartJ_smooth (d L₀).glued.stage.path x₁).continuousOn.continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target x₁)).mem_nhds
            ⟨mem_univ _, (extChartAt T.I x₁).map_source h0_src⟩)) (hs1.prod hc1)
    have hJ2_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        floerChartJ ((d (α z.1)).glued.stage.path.J (z.2 1)) x₂
          (extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2))) (τ₀, y₀) :=
      ContinuousAt.comp
        (g := fun p : unitInterval × ℝ × T.E => floerChartJ ((d (α p.1)).glued.stage.path.J p.2.1) x₂ p.2.2)
        (f := fun z : unitInterval × PlaneCoord =>
          (z.1, z.2 1, extChartAt T.I x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)))
        (continuousAt_preglue_chartJ hm d hd α hα_cont x₂ τ₀ (y₀ 1) _
          ((extChartAt T.I x₂).map_source hτ_src))
        (continuous_fst.continuousAt.prod (hs1.prod hc2))
    let compE := (ContinuousLinearMap.compL ℝ T.E T.E T.E).isBoundedBilinearMap.continuous
    have hPJ1_at := compE.continuousAt.comp (hP_at.prod hJ1_at)
    have htot_at := (hP_at.sub (compE.continuousAt.comp (hJ2_at.prod hPJ1_at))).const_smul (1 / 2 : ℝ)
    refine htot_at.congr ?_
    have hev1 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
        floerPoint (preglueStage d hd L₀).map z.2 ∈ (extChartAt T.I x₁).source :=
      ((isOpen_extChartAt_source x₁).preimage (hu0_cont.comp continuous_snd)).mem_nhds h0_src
    have hev2 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
        floerPoint (preglueStage d hd (α z.1)).map z.2 ∈ (extChartAt T.I x₂).source :=
      ((isOpen_extChartAt_source x₂).preimage hcont_out_seg).mem_nhds hτ_src
    filter_upwards [hev1, hev2] with z h1 h2
    dsimp only [Function.comp_apply, P_chart, floerFibreCoord]
    rw [hα_zero]
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [(extChartAt T.I x₁).left_inv h1, (extChartAt T.I x₂).left_inv h2]
    have htt := g.tgtTransport_eq (β z.1) z.2 (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v)
    change g.toTrivialization.tgtTransport (β z.1) z.2
        (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v) =
      g.transport.complexMap
        ((d L₀).glued.stage.path.J (z.2 1)) ((d (α z.1)).glued.stage.path.J (z.2 1))
        (floerPoint (preglueStage d hd L₀).map z.2)
        (floerPoint (preglueStage d hd (α z.1)).map z.2)
        (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v) at htt
    change _ = T.toCoords x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)
      (g.toTrivialization.tgtTransport (β z.1) z.2
        (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v))
    rw [htt]
    unfold FloerRealTransport.complexMap
    simp only [floerChartJ_apply]
    rw [(extChartAt T.I x₁).left_inv h1, (extChartAt T.I x₂).left_inv h2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, _root_.map_smul, map_sub]
    have hft1 : T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2)
        (T.toCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2)
          (((d L₀).glued.stage.path.J (z.2 1)).endo (floerPoint (preglueStage d hd L₀).map z.2)
            (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v))) =
        ((d L₀).glued.stage.path.J (z.2 1)).endo (floerPoint (preglueStage d hd L₀).map z.2)
          (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v) :=
      DFunLike.congr_fun (fromCoords_comp_toCoords x₁ _ h1) _
    have hft2 : T.fromCoords x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)
        (T.toCoords x₂ (floerPoint (preglueStage d hd (α z.1)).map z.2)
          (g.transport.map (floerPoint (preglueStage d hd L₀).map z.2)
            (floerPoint (preglueStage d hd (α z.1)).map z.2)
            (((d L₀).glued.stage.path.J (z.2 1)).endo (floerPoint (preglueStage d hd L₀).map z.2)
              (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v)))) =
        g.transport.map (floerPoint (preglueStage d hd L₀).map z.2)
          (floerPoint (preglueStage d hd (α z.1)).map z.2)
          (((d L₀).glued.stage.path.J (z.2 1)).endo (floerPoint (preglueStage d hd L₀).map z.2)
            (T.fromCoords x₁ (floerPoint (preglueStage d hd L₀).map z.2) v)) :=
      DFunLike.congr_fun (fromCoords_comp_toCoords x₂ _ h2) _
    rw [hft1, hft2]; rfl
  let hfam : FloerDataFamily (d L₀).glued (d L).glued g.W g.Y eW₀ eY₀ eW₁ eY₁ (fun τ => (pathOp τ).1) :=
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := preglueRadius m₁ m₂ Lmax
      stage := fun τ => preglueStage d hd (α τ)
      path_zero := by dsimp only; rw [hα_zero]; rfl
      map_zero := by dsimp only; rw [hα_zero]; rfl
      path_one := by dsimp only; rw [hα_one]; rfl
      map_one := by dsimp only; rw [hα_one]; rfl
      minWeight := δ
      minWeight_pos := (d L₀).glued.stage.small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI := FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)
        letI : TopologicalSpace (FloerPair T p r) :=
          TopologicalSpace.generateFrom
            {s | FloerBasic (T := T) (p := p) (q := r) k δ (fun _ => Set.univ) 0 s}
        exact (continuous_induced_dom.comp hstage_cont).comp hα_cont
      Ws := fun τ => g.toTrivialization.Ws (β τ)
      normedWs := fun τ => g.toTrivialization.normedWs (β τ)
      spaceWs := fun τ => g.toTrivialization.spaceWs (β τ)
      Ys := fun τ => g.toTrivialization.Ys (β τ)
      normedYs := fun τ => g.toTrivialization.normedYs (β τ)
      spaceYs := fun τ => g.toTrivialization.spaceYs (β τ)
      src := fun τ => g.toTrivialization.srcModel (β τ)
      tgt := fun τ => g.toTrivialization.tgtModel (β τ)
      op := fun τ => D (β τ)
      models := fun τ => hD (β τ)
      Φ := fun τ => g.toTrivialization.srcIso (β τ)
      Ψ := fun τ => g.toTrivialization.tgtIso (β τ)
      srcTransport := fun τ y => g.toTrivialization.srcTransport (β τ) y
      tgtTransport := fun τ y => g.toTrivialization.tgtTransport (β τ) y
      srcTransport_zero := fun y => by
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            g.toTrivialization.srcTransport ⟨(preglueStage d hd s).includeData, hγV s⟩ y =
              ContinuousLinearEquiv.refl ℝ T.E := by
          intro s hs; subst s; exact geom_srcTransport_ref g (hγV L₀) y
        exact h (α 0) hα_zero
      tgtTransport_zero := fun y => by
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            g.toTrivialization.tgtTransport ⟨(preglueStage d hd s).includeData, hγV s⟩ y =
              ContinuousLinearEquiv.refl ℝ T.E := by
          intro s hs; subst s; exact geom_tgtTransport_ref g (hγV L₀) y
        exact h (α 0) hα_zero
      continuous_srcTransport := hcont_src
      continuous_tgtTransport := hcont_tgt
      src_rep := fun τ w ξ hξ => by
        obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.src_rep (β 0) w ξ_ref hξ_ref
        have hτ := g.toTrivialization.src_rep (β τ) w ξ_ref hξ_ref
        have hae := source_rel_ae_eq' (g.toTrivialization.srcModel (β 0)) h0 hξ
        refine source_rel_congr_ae' (g.toTrivialization.srcModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        have h_id : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            ∀ v : T.E, g.toTrivialization.srcTransport ⟨(preglueStage d hd s).includeData, hγV s⟩ y v = v := by
          intro s hs v; subst s; rw [geom_srcTransport_ref g (hγV L₀) y]; rfl
        have hy' : ξ_ref y = ξ y := (h_id (α 0) hα_zero (ξ_ref y)).symm.trans hy
        exact congrArg (g.toTrivialization.srcTransport (β τ) y) hy'
      tgt_rep := fun τ w η hη => by
        obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.tgt_rep (β 0) w η_ref hη_ref
        have hτ := g.toTrivialization.tgt_rep (β τ) w η_ref hη_ref
        have hae := target_rel_ae_eq' (g.toTrivialization.tgtModel (β 0)) h0 hη
        refine target_rel_congr_ae' (g.toTrivialization.tgtModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        ext v
        have h_id : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            ∀ u : T.E, g.toTrivialization.tgtTransport ⟨(preglueStage d hd s).includeData, hγV s⟩ y u = u := by
          intro s hs u; subst s; rw [geom_tgtTransport_ref g (hγV L₀) y]; rfl
        have hyv := DFunLike.congr_fun hy v
        dsimp only [floerTransportForm] at hyv ⊢
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hyv ⊢
        have hyv' : η_ref y v = η y v := (h_id (α 0) hα_zero (η_ref y v)).symm.trans hyv
        rw [hyv']; rfl
      entry_rep := fun w ξ hξ => by
        let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
        have hspec := Classical.choose_spec (hsec.2.2.2.1 (d L₀).glued.stage.includeData.1 (d L₀).glued.W
          (g.toTrivialization.Ws ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩) (d L₀).glued.src
          (g.toTrivialization.srcModel ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩))
        have heq : g.toTrivialization.srcIso ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩ (eW₀ w) =
            Classical.choose (hsec.2.2.2.1 (d L₀).glued.stage.includeData.1 (d L₀).glued.W
              (g.toTrivialization.Ws ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩) (d L₀).glued.src
              (g.toTrivialization.srcModel ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩)) w :=
          (g.toTrivialization.srcIso _).apply_symm_apply _
        dsimp only
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            (g.toTrivialization.srcModel ⟨(preglueStage d hd s).includeData, hγV s⟩).rel
              (g.toTrivialization.srcIso ⟨(preglueStage d hd s).includeData, hγV s⟩ (eW₀ w)) ξ := by
          intro s hs; subst hs; rw [heq]; exact hspec.1 w ξ hξ
        exact h (α 0) hα_zero
      exit_rep := fun w η hη => by
        let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
        have hspec := Classical.choose_spec (hsec.2.2.2.2.1 (d L₀).glued.stage.includeData.1 (d L₀).glued.Y
          (g.toTrivialization.Ys ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩) (d L₀).glued.tgt
          (g.toTrivialization.tgtModel ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩))
        have heq : g.toTrivialization.tgtIso ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩ (eY₀ w) =
            Classical.choose (hsec.2.2.2.2.1 (d L₀).glued.stage.includeData.1 (d L₀).glued.Y
              (g.toTrivialization.Ys ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩) (d L₀).glued.tgt
              (g.toTrivialization.tgtModel ⟨(preglueStage d hd L₀).includeData, hγV L₀⟩)) w :=
          (g.toTrivialization.tgtIso _).apply_symm_apply _
        dsimp only
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L₀ →
            (g.toTrivialization.tgtModel ⟨(preglueStage d hd s).includeData, hγV s⟩).rel
              (g.toTrivialization.tgtIso ⟨(preglueStage d hd s).includeData, hγV s⟩ (eY₀ w)) η := by
          intro s hs; subst hs; rw [heq]; exact hspec.1 w η hη
        exact h (α 0) hα_zero
      entry_rep' := fun w ξ hξ => by
        let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
        have hspec := Classical.choose_spec (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
          (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγV L⟩) (d L).glued.src
          (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγV L⟩))
        have heq : g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγV L⟩ (eW₁ w) =
            Classical.choose (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
              (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγV L⟩) (d L).glued.src
              (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγV L⟩)) w :=
          (g.toTrivialization.srcIso _).apply_symm_apply _
        dsimp only
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L →
            (g.toTrivialization.srcModel ⟨(preglueStage d hd s).includeData, hγV s⟩).rel
              (g.toTrivialization.srcIso ⟨(preglueStage d hd s).includeData, hγV s⟩ (eW₁ w)) ξ := by
          intro s hs; subst hs; rw [heq]; exact hspec.1 w ξ hξ
        exact h (α 1) hα_one
      exit_rep' := fun w η hη => by
        let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
        have hspec := Classical.choose_spec (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
          (g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγV L⟩) (d L).glued.tgt
          (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγV L⟩))
        have heq : g.toTrivialization.tgtIso ⟨(preglueStage d hd L).includeData, hγV L⟩ (eY₁ w) =
            Classical.choose (hsec.2.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.Y
              (g.toTrivialization.Ys ⟨(preglueStage d hd L).includeData, hγV L⟩) (d L).glued.tgt
              (g.toTrivialization.tgtModel ⟨(preglueStage d hd L).includeData, hγV L⟩)) w :=
          (g.toTrivialization.tgtIso _).apply_symm_apply _
        dsimp only
        have h : ∀ (s : Set.Icc Lmin Lmax), s = L →
            (g.toTrivialization.tgtModel ⟨(preglueStage d hd s).includeData, hγV s⟩).rel
              (g.toTrivialization.tgtIso ⟨(preglueStage d hd s).includeData, hγV s⟩ (eY₁ w)) η := by
          intro s hs; subst hs; rw [heq]; exact hspec.1 w η hη
        exact h (α 1) hα_one
      path_eq := fun _ => by ext w; rfl }
  exact
    { W := g.W
      Y := g.Y
      entry := eW₀
      exit := eY₀
      entry' := eW₁
      exit' := eY₁
      conj := conj₀
      conj' := conj₁
      path := pathOp
      geometric := ⟨hfam⟩ }

private theorem preglueSegmentTransport_pointwiseStabilizable {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {V : Set (FloerParameterFiber T p r k δ)}
    (hVopen : @IsOpen (FloerParameterFiber T p r k δ) (FloerOperatorTopology T p r k δ) V)
    (hx₀V : (preglueStage d hd L₀).includeData ∈ V)
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData V)
    (hγV : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ V)
    (D : ∀ x : V, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x : V, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
      (g.toTrivialization.tgtModel x) (D x))
    (hFred : ∀ x : V, fredholmCondition (D x))
    (L : Set.Icc Lmin Lmax) (N : ℕ)
    (hstab : ∀ s : Set.Icc Lmin Lmax, ∃ ℓ : Aux N →ₗ[ℝ] (d s).glued.Y,
      Function.Surjective (stabilizedValue (d s).glued.op ℓ)) :
    FloerPathPointwiseStabilizable
      (preglueSegmentTransport hm hLmin htube d hd L₀ hVopen hx₀V g hγV D hD hFred L) N := by
  intro τ
  let ατ : Set.Icc Lmin Lmax :=
    ⟨(1 - (τ : ℝ)) * L₀.1 + (τ : ℝ) * L.1, by
      have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
      have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      exact ⟨by nlinarith [L₀.2.1, L.2.1], by nlinarith [L₀.2.2, L.2.2]⟩⟩
  obtain ⟨ℓ, hℓ⟩ := hstab ατ
  have heq : ((preglueSegmentTransport hm hLmin htube d hd L₀ hVopen hx₀V g hγV D hD hFred L).path τ).1 =
      conjugated (d ατ).glued.op (pulledSrcEquiv d hd L₀ g hγV ατ) (pulledTgtEquiv d hd L₀ g hγV ατ) :=
    (pulledOp_eq d hd L₀ g hγV D hD ατ).symm
  rw [heq]
  exact ⟨(pulledTgtEquiv d hd L₀ g hγV ατ).toLinearMap.comp ℓ,
    surjective_stabilizedValue_conj _ _ ℓ hℓ⟩

private theorem preglueTubeCondition_mono {A : FloerTube q} {L₁ L₂ : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A L₁) (hle : L₁ ≤ L₂) :
    PreglueTubeCondition m₁ m₂ A L₂ := by
  rcases htube with ⟨rA, hrA, hdom, hcond⟩
  exact ⟨rA, hrA, hdom, fun L y hL hy => hcond L y (hle.trans hL) hy⟩

/-- Global neck-length transport on `[Lmin, Lmax]` preserving pointwise stabilizability at `N`. -/
theorem neck_transport_pointwiseStabilizable
    (hm : m₁.stage.path.matches m₂.stage.path)
    {A : FloerTube q} {Lmin Lmax : ℝ} (hLle : Lmin ≤ Lmax)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (N : ℕ)
    (hstab : ∀ L : Set.Icc Lmin Lmax, ∃ ℓ : Aux N →ₗ[ℝ] (d L).glued.Y,
      Function.Surjective (stabilizedValue (d L).glued.op ℓ)) :
    ∃ t : FloerTransport (d ⟨Lmin, le_rfl, hLle⟩).glued (d ⟨Lmax, hLle, le_rfl⟩).glued,
      FloerPathPointwiseStabilizable t N := by
  let γ : unitInterval → Set.Icc Lmin Lmax := fun u =>
    ⟨(1 - (u : ℝ)) * Lmin + (u : ℝ) * Lmax, by
      have h0 : 0 ≤ (u : ℝ) := u.2.1
      have h1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.2.2
      exact ⟨by nlinarith, by nlinarith⟩⟩
  have hγ0 : γ 0 = ⟨Lmin, le_rfl, hLle⟩ := Subtype.ext (by simp [γ])
  have hγ1 : γ 1 = ⟨Lmax, hLle, le_rfl⟩ := Subtype.ext (by simp [γ])
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  let rel : unitInterval → unitInterval → Prop := fun u v =>
    ∃ t : FloerTransport (d (γ u)).glued (d (γ v)).glued, FloerPathPointwiseStabilizable t N
  have htrans : ∀ u v w, rel u v → rel v w → rel u w := by
    rintro u v w ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    exact ⟨transportConcat t₁ t₂, pointwiseStabilizable_concat h₁ h₂⟩
  have hlocal : ∀ a : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
      ∀ u ∈ U, ∀ v ∈ U, rel u v := by
    intro a
    letI : TopologicalSpace (FloerParameterFiber T p r k δ) := FloerOperatorTopology T p r k δ
    obtain ⟨V, hVopen, hx₀V, ⟨g⟩⟩ :=
      FloerLinearization.Continuity.Trivialization.proved T p r k δ (preglueStage d hd (γ a)).includeData
    have hstage_cont : @Continuous (Set.Icc Lmin Lmax)
        (FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax)) inferInstance
        (FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)) (preglueStage d hd) :=
      continuous_preglueStage hm hLmin htube d hd
    have hfib_cont : Continuous (fun x : Set.Icc Lmin Lmax => (preglueStage d hd x).includeData) := by
      letI := FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)
      exact FloerStage.continuous_includeData.comp hstage_cont
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 (hVopen.preimage hfib_cont) (γ a) hx₀V
    set ρ' : ℝ := ρ / 2
    have hρ'_pos : 0 < ρ' := half_pos hρ_pos
    let Lmin' : ℝ := max Lmin ((γ a).1 - ρ')
    let Lmax' : ℝ := min Lmax ((γ a).1 + ρ')
    have hLmin_le' : Lmin ≤ Lmin' := le_max_left _ _
    have hLmax_le' : Lmax' ≤ Lmax := min_le_left _ _
    have hsub : Set.Icc Lmin' Lmax' ⊆ Set.Icc Lmin Lmax := fun x hx =>
      ⟨hLmin_le'.trans hx.1, hx.2.trans hLmax_le'⟩
    let incl : Set.Icc Lmin' Lmax' → Set.Icc Lmin Lmax := fun x => ⟨x.1, hsub x.2⟩
    let d' : Set.Icc Lmin' Lmax' → FloerGluingDiagram m₁ m₂ := fun x => d (incl x)
    have hd' : ∀ x, (d' x).IsPregluing A x.1 := fun x => hd (incl x)
    let a' : Set.Icc Lmin' Lmax' := ⟨(γ a).1,
      max_le (γ a).2.1 (by linarith), le_min (γ a).2.2 (by linarith)⟩
    have hγV' : ∀ x : Set.Icc Lmin' Lmax', (preglueStage d' hd' x).includeData ∈ V := fun x => by
      have hdist : dist (incl x) (γ a) < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hlo : (γ a).1 - ρ' ≤ x.1 := (le_max_right _ _).trans x.2.1
        have hhi : x.1 ≤ (γ a).1 + ρ' := x.2.2.trans (min_le_right _ _)
        have habs : |x.1 - (γ a).1| ≤ ρ' := abs_le.2 ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt habs (half_lt_self hρ_pos)
      exact hρ_sub hdist
    have hEx : ∀ x : V, ∃ Op : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
        IsFloerLinearizationOn (g.toTrivialization.srcModel x)
          (g.toTrivialization.tgtModel x) Op ∧ fredholmCondition Op := by
      intro x
      obtain ⟨_, _, Op, hOp, hFr⟩ :=
        FloerDerivative.onModels x.1.1 (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
          (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
      exact ⟨Op, hOp, hFr⟩
    choose D hD hFred using hEx
    have hLmin'_rad : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin' := hLmin.trans hLmin_le'
    have htube' : PreglueTubeCondition m₁ m₂ A Lmin' := preglueTubeCondition_mono htube hLmin_le'
    let U : Set unitInterval := γ ⁻¹' Metric.ball (γ a) ρ'
    have hU_open : IsOpen U := isOpen_ball.preimage hγ_cont
    have haU : a ∈ U := mem_ball_self hρ'_pos
    refine ⟨U, hU_open, haU, fun u hu v hv => ?_⟩
    have hu_mem : (γ u).1 ∈ Set.Icc Lmin' Lmax' := by
      have hd_u : |(γ u).1 - (γ a).1| < ρ' := by
        simpa [U, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hu
      have hlu := abs_lt.1 hd_u
      exact ⟨max_le (γ u).2.1 (by linarith), le_min (γ u).2.2 (by linarith)⟩
    have hv_mem : (γ v).1 ∈ Set.Icc Lmin' Lmax' := by
      have hd_v : |(γ v).1 - (γ a).1| < ρ' := by
        simpa [U, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hv
      have hlv := abs_lt.1 hd_v
      exact ⟨max_le (γ v).2.1 (by linarith), le_min (γ v).2.2 (by linarith)⟩
    let u' : Set.Icc Lmin' Lmax' := ⟨(γ u).1, hu_mem⟩
    let v' : Set.Icc Lmin' Lmax' := ⟨(γ v).1, hv_mem⟩
    have hstab' : ∀ s : Set.Icc Lmin' Lmax', ∃ ℓ : Aux N →ₗ[ℝ] (d' s).glued.Y,
        Function.Surjective (stabilizedValue (d' s).glued.op ℓ) := fun s => hstab (incl s)
    let tau := preglueSegmentTransport hm hLmin'_rad htube' d' hd' a' hVopen hx₀V g hγV' D hD hFred u'
    let tav := preglueSegmentTransport hm hLmin'_rad htube' d' hd' a' hVopen hx₀V g hγV' D hD hFred v'
    have htau : FloerPathPointwiseStabilizable tau N :=
      preglueSegmentTransport_pointwiseStabilizable hm hLmin'_rad htube' d' hd' a' hVopen hx₀V g hγV' D hD hFred u' N hstab'
    have htav : FloerPathPointwiseStabilizable tav N :=
      preglueSegmentTransport_pointwiseStabilizable hm hLmin'_rad htube' d' hd' a' hVopen hx₀V g hγV' D hD hFred v' N hstab'
    exact ⟨transportConcat (transportRev tau) tav,
      pointwiseStabilizable_concat (pointwiseStabilizable_rev htau) htav⟩
  have hrel01 : rel 0 1 :=
    HoferLocal.Existence.PathConnected.Basic.proved rel htrans hlocal
  dsimp only [rel] at hrel01
  rwa [hγ0, hγ1] at hrel01

end NeckTransport

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local
end
