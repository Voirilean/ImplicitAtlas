import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.GramContinuity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Diagram.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic

/-!
# C.13.5: neck-length invariance of Floer–Hofer gluing orientations

Proves `FloerGluingNeckIndep` (Pardon §C.13.5, (C.13.21)–(C.13.24); [FH93, Theorem 10]):
for a fixed matching pair `(m₁, m₂)`, intermediate-orbit tube `A`, compactly supported surjective
stabilizations `(C₁, C₂)`, and auxiliary positive-definite inner product `I`, above a threshold
`L_thresh`, the gluing orientation isomorphism `Φ` for any pregluing diagram `d` with
`d.IsPregluing A L` and `d.L2Sub = ⊤` is independent of the neck length `L` under every
`FloerTransport`.

The proof combines:
1. `StageContinuity`: continuity of the pregluing family `L ↦ preglueStage d hd L` in
   `FloerStage.standard` and `FloerOperatorTopology`.
2. `StabContinuity`: continuity of the pulled-back stabilization `M(L) : Aux (n₁ + n₂) →L[ℝ] g.Y`.
3. `AuxHomotopy`: positivity of the stabilization-chart ratio along the affine homotopy from
   `M(L₀)` to `M(L)` at the fixed Fredholm operator `P(L)`.
4. `MetricContinuity` + `GramContinuity`: continuity of the pulled-back `L²` inner product and
   preglued sections, giving `0 < LinearMap.det T(L)` for the kernel transition via `G(L) C(L) = R(L)`.
5. Local transport construction (`preglueSegmentTransport`) + `TransportLaws` + `chartNaturality_spec`
   + `Diagram.proved` + `HoferLocal.Coherence` + `HoferLocal.PathIndependence.proved` +
   connectedness of `Set.Ici L_thresh`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open scoped TensorProduct ContDiff Manifold
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
  (coord_frameChange)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
  (chartNaturality_spec)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

/-! ### Section 1: Conjugation, operator pullback, and local pregluing transport -/

section LocalTransport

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

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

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

/-- Continuity of `floerChartJ` along the affine pregluing neck segment `α : unitInterval → Icc`. -/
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
  · -- Near `s₀ = 0`, `(d (α τ)).glued.stage.path.J s = m₁.stage.path.minus` identically!
    have hq_cont : ContinuousAt (fun z : unitInterval × ℝ × T.E =>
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

/-- Explicit `FloerTransport (d L₀).glued (d L).glued` inside `(g.W, g.Y)` along the straight neck
segment `τ ↦ (1 - τ) L₀ + τ L`. -/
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

end LocalTransport

/-! ### Section 2: Orientation evaluation & local constancy around `L₀` -/

section LocalConstancy

private def canonicalAddAux (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p := Fin.addCases p.1 p.2
  invFun a := (fun i => a (Fin.castAdd n₂ i), fun j => a (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv a := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]
  map_add' p q := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]
  map_smul' c p := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]

private def castStabKer {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) {n₁ n₂ : ℕ} {L₁ : Aux n₁ →ₗ[ℝ] Y} {L₂ : Aux n₂ →ₗ[ℝ] Y}
    (hn : n₁ = n₂) (hL : HEq L₁ L₂) :
    stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel D L₂ := by
  subst hn
  have hLeq : L₁ = L₂ := eq_of_heq hL
  subst hLeq
  exact LinearEquiv.refl ℝ _

private theorem push_joinedFrame' {A₁ B₁ A₂ B₂ C₁ C₂ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup B₁] [Module ℝ B₁]
    [AddCommGroup A₂] [Module ℝ A₂] [AddCommGroup B₂] [Module ℝ B₂]
    [AddCommGroup C₁] [Module ℝ C₁] [AddCommGroup C₂] [Module ℝ C₂]
    [FiniteDimensional ℝ A₁] [FiniteDimensional ℝ B₁]
    [FiniteDimensional ℝ A₂] [FiniteDimensional ℝ B₂]
    [FiniteDimensional ℝ C₁] [FiniteDimensional ℝ C₂]
    (eA : A₁ ≃ₗ[ℝ] A₂) (eB : B₁ ≃ₗ[ℝ] B₂) (v : C₁ ≃ₗ[ℝ] C₂)
    (κ₁ : (A₁ × B₁) ≃ₗ[ℝ] C₁) (κ₂ : (A₂ × B₂) ≃ₗ[ℝ] C₂)
    (hcompat : ∀ a b, v (κ₁ (a, b)) = κ₂ (eA a, eB b))
    (a : DetFrame.Frame A₁) (b : DetFrame.Frame B₁) :
    DetFrame.push (joinedFrame κ₁ a b) v =
      joinedFrame κ₂ (DetFrame.push a eA) (DetFrame.push b eB) := by
  have hcard : Module.finrank ℝ C₁ = Module.finrank ℝ C₂ := v.finrank_eq
  have hcardA : Module.finrank ℝ A₁ = Module.finrank ℝ A₂ := eA.finrank_eq
  have hcardB : Module.finrank ℝ B₁ = Module.finrank ℝ B₂ := eB.finrank_eq
  have hdim1 : Module.finrank ℝ C₁ = Module.finrank ℝ A₁ + Module.finrank ℝ B₁ := by
    rw [← κ₁.finrank_eq, Module.finrank_prod]
  have hdim2 : Module.finrank ℝ C₂ = Module.finrank ℝ A₂ + Module.finrank ℝ B₂ := by
    rw [← κ₂.finrank_eq, Module.finrank_prod]
  ext idx
  simp only [DetFrame.push, joinedFrame, Basis.reindex_apply, Basis.map_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  set s : Fin (Module.finrank ℝ A₁) ⊕ Fin (Module.finrank ℝ B₁) :=
    finSumFinEquiv.symm (Fin.cast (by omega) idx)
  cases hs : s with
  | inl i =>
    have hi : finSumFinEquiv.symm (Fin.cast hdim2 idx) = Sum.inl (Fin.cast hcardA i) := by
      apply finSumFinEquiv.injective
      ext
      have h1 := congrArg (fun x => (finSumFinEquiv x).val) hs
      simpa [s] using h1
    have hlhs : ((a.prod b) (Sum.inl i)) = (a i, 0) := by simp [Basis.prod_apply]
    have hrhs : ((DetFrame.push a eA).prod (DetFrame.push b eB)) (Sum.inl (Fin.cast hcardA i)) =
        (eA (a i), 0) := by
      simp [Basis.prod_apply, DetFrame.push]
    change v (κ₁ ((a.prod b) s)) = κ₂ (((DetFrame.push a eA).prod (DetFrame.push b eB))
      (finSumFinEquiv.symm (Fin.cast hdim2 idx)))
    rw [hs, hi, hlhs, hrhs, hcompat, map_zero]
  | inr j =>
    have hj : finSumFinEquiv.symm (Fin.cast hdim2 idx) = Sum.inr (Fin.cast hcardB j) := by
      apply finSumFinEquiv.injective
      ext
      have h1 := congrArg (fun x => (finSumFinEquiv x).val) hs
      simpa [s, hcardA] using h1
    have hlhs : ((a.prod b) (Sum.inr j)) = (0, b j) := by simp [Basis.prod_apply]
    have hrhs : ((DetFrame.push a eA).prod (DetFrame.push b eB)) (Sum.inr (Fin.cast hcardB j)) =
        (0, eB (b j)) := by
      simp [Basis.prod_apply, DetFrame.push]
    change v (κ₁ ((a.prod b) s)) = κ₂ (((DetFrame.push a eA).prod (DetFrame.push b eB))
      (finSumFinEquiv.symm (Fin.cast hdim2 idx)))
    rw [hs, hj, hlhs, hrhs, hcompat, map_zero]

private theorem det_push_self' {A : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (b : DetFrame.Frame A) (e : A ≃ₗ[ℝ] A) :
    b.det (DetFrame.push b e) = LinearMap.det e.toLinearMap := by
  have hpush : (DetFrame.push b e : Fin (Module.finrank ℝ A) → A) = fun i => e (b i) := by
    funext i; simp [DetFrame.push]
  rw [hpush, Basis.det_apply]
  rw [← LinearMap.det_toMatrix b e.toLinearMap]
  congr 1; ext i j; simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]

private theorem push_push_frame {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    (a : DetFrame.Frame A) (e₁ : A ≃ₗ[ℝ] B) (e₂ : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a e₁) e₂ = DetFrame.push a (e₁.trans e₂) := by
  ext i; simp [DetFrame.push]

private theorem conj_stabilizationScalar_eq {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n₁ n₂ : ℕ}
    (D₁ : W₁ →L[ℝ] Y₁) (hD₁ : fredholmCondition D₁)
    (eW : W₁ ≃L[ℝ] W) (eY : Y₁ ≃L[ℝ] Y)
    (c : Conjugation D₁ eW eY)
    (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (hs₁ : Function.Surjective (stabilizedValue D₁ L₁))
    (L₂ : Aux n₂ →ₗ[ℝ] Y) (hs₂ : Function.Surjective (stabilizedValue (conjugated D₁ eW eY) L₂))
    (wAux : Aux n₁ ≃ₗ[ℝ] Aux n₂)
    (hL_eq : ∀ a : Aux n₁, eY (L₁ a) = L₂ (wAux a))
    (v : stabilizedKernel D₁ L₁ ≃ₗ[ℝ] stabilizedKernel (conjugated D₁ eW eY) L₂)
    (hv_fst : ∀ x, (v x).1.1 = wAux x.1.1)
    (hv_snd : ∀ x, (v x).1.2 = eW x.1.2)
    (k₁ : DetFrame.Frame (stabilizedKernel D₁ L₁)) (f₁ : DetFrame.Frame (Aux n₁))
    (y : fredholmOrientation D₁) :
    (c.orientation D₁ eW eY hD₁ y).val
      ((stabilizationScalar (conjugated D₁ eW eY) c.fredholm L₂ hs₂
        (DetFrame.push k₁ v) (DetFrame.push f₁ wAux)).symm 1) =
    y.val ((stabilizationScalar D₁ hD₁ L₁ hs₁ k₁ f₁).symm 1) := by
  letI : FiniteDimensional ℝ (operatorKernel D₁) := hD₁.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D₁) := hD₁.2.2
  haveI : Module.Free ℝ (operatorKernel D₁) := Module.Free.of_divisionRing ℝ _
  haveI : Module.Free ℝ (operatorCokernel D₁) := Module.Free.of_divisionRing ℝ _
  let a₀ : DetFrame.Frame (operatorKernel D₁) := Module.finBasis ℝ _
  let b₀ : DetFrame.Frame (operatorCokernel D₁) := Module.finBasis ℝ _
  let τ : determinantModel D₁ ≃ₗ[ℝ] determinantModel (conjugated D₁ eW eY) :=
    DetFrame.transport a₀ b₀ c.ker c.coker
  have hnat := chartNaturality_spec D₁ L₁ hD₁ hs₁ (conjugated D₁ eW eY) L₂ c.fredholm hs₂
    c.ker v wAux c.coker
    (fun a => Subtype.ext (Prod.ext
      ((hv_fst _).trans (map_zero wAux))
      ((hv_snd _).trans (c.ker_apply a).symm)))
    (fun x => (hv_fst x).symm)
    (fun f => by
      change c.coker ((LinearMap.range D₁.toLinearMap).mkQ (L₁ f)) =
        (LinearMap.range (conjugated D₁ eW eY).toLinearMap).mkQ (L₂ (wAux f))
      rw [c.coker_apply, hL_eq])
    a₀ k₁ f₁ b₀
  have hvec :
      τ.symm ((stabilizationScalar (conjugated D₁ eW eY) c.fredholm L₂ hs₂
        (DetFrame.push k₁ v) (DetFrame.push f₁ wAux)).symm 1) =
      (stabilizationScalar D₁ hD₁ L₁ hs₁ k₁ f₁).symm 1 := by
    rw [LinearEquiv.symm_apply_eq]
    apply (stabilizationScalar (conjugated D₁ eW eY) c.fredholm L₂ hs₂
      (DetFrame.push k₁ v) (DetFrame.push f₁ wAux)).injective
    rw [LinearEquiv.apply_symm_apply]
    unfold stabilizationScalar
    rw [LinearEquiv.trans_apply, hnat]
    simp only [τ, DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact ((stabilizationScalar D₁ hD₁ L₁ hs₁ k₁ f₁).apply_symm_apply 1).symm
  change y.val (τ.symm _) = _
  rw [hvec]

private theorem stabilizationScalar_cast_eq {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n₁ n₂ : ℕ}
    {L₁ : Aux n₁ →ₗ[ℝ] Y} {L₂ : Aux n₂ →ₗ[ℝ] Y}
    (hn : n₁ = n₂) (hL : HEq L₁ L₂)
    (hs₁ : Function.Surjective (stabilizedValue D L₁))
    (hs₂ : Function.Surjective (stabilizedValue D L₂))
    (k₁ : DetFrame.Frame (stabilizedKernel D L₁)) (f₁ : DetFrame.Frame (Aux n₁)) :
    (stabilizationScalar D hD L₂ hs₂
        (DetFrame.push k₁ (castStabKer D hn hL)) (DetFrame.push f₁ (castAuxEquiv hn))).symm 1 =
      (stabilizationScalar D hD L₁ hs₁ k₁ f₁).symm 1 := by
  subst hn
  have hLeq : L₁ = L₂ := eq_of_heq hL
  subst hLeq
  have h1 : castStabKer D (rfl : n₁ = n₁) (HEq.rfl : HEq L₁ L₁) =
      LinearEquiv.refl ℝ (stabilizedKernel D L₁) :=
    LinearEquiv.ext fun x => Subtype.ext (Prod.ext (by ext i; simp [castStabKer, castAuxEquiv]) rfl)
  have h2 : castAuxEquiv (rfl : n₁ = n₁) = LinearEquiv.refl ℝ _ := by
    ext a i; simp [castAuxEquiv]
  rw [h1, h2, push_refl_frame, push_refl_frame]

private theorem centre_integer_cast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₀ D₁ D₂ : W →L[ℝ] Y} (c : Centre D₀) (hD : D₁ = D₂)
    (h1 : D₁ ∈ c.domain) (hf1 : fredholmCondition D₁)
    (h2 : D₂ ∈ c.domain) (hf2 : fredholmCondition D₂) (u : fredholmOrientation D₁) :
    c.integer h1 hf1 u = (orientCast hD u).val ((c.scale h2 hf2).symm 1) := by
  subst hD; rfl

private theorem orientCast_conj_eval {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n₁ n₂ : ℕ}
    (D₁ : W₁ →L[ℝ] Y₁) (hD₁ : fredholmCondition D₁)
    (eW : W₁ ≃L[ℝ] W) (eY : Y₁ ≃L[ℝ] Y) (c' : Conjugation D₁ eW eY)
    {D₂ : W →L[ℝ] Y} (hDeq : conjugated D₁ eW eY = D₂) (hF₂ : fredholmCondition D₂)
    (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (hs₁ : Function.Surjective (stabilizedValue D₁ L₁))
    (L₂ : Aux n₂ →ₗ[ℝ] Y) (hs₂ : Function.Surjective (stabilizedValue D₂ L₂))
    [FiniteDimensional ℝ (stabilizedKernel D₁ L₁)]
    [FiniteDimensional ℝ (stabilizedKernel D₂ L₂)]
    (wAux : Aux n₁ ≃ₗ[ℝ] Aux n₂) (hL_eq : ∀ a, eY (L₁ a) = L₂ (wAux a))
    (v' : stabilizedKernel D₁ L₁ ≃ₗ[ℝ] stabilizedKernel D₂ L₂)
    (hv1 : ∀ x, (v' x).1.1 = wAux x.1.1) (hv2 : ∀ x, (v' x).1.2 = eW x.1.2)
    (k_orig : DetFrame.Frame (stabilizedKernel D₁ L₁)) (f_orig : DetFrame.Frame (Aux n₁))
    (y : fredholmOrientation D₁) :
    (orientCast hDeq (c'.orientation D₁ eW eY hD₁ y)).val
      ((stabilizationScalar D₂ hF₂ L₂ hs₂ (DetFrame.push k_orig v') (DetFrame.push f_orig wAux)).symm 1) =
    y.val ((stabilizationScalar D₁ hD₁ L₁ hs₁ k_orig f_orig).symm 1) := by
  subst hDeq
  exact conj_stabilizationScalar_eq D₁ hD₁ eW eY c' L₁ hs₁ L₂ hs₂ wAux hL_eq v' hv1 hv2 k_orig f_orig y

private theorem stabScalar_eq_of_eq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) (Q : Y →L[ℝ] Aux n × W)
    {M' M₀ : Aux n →L[ℝ] Y} (hM : M' = M₀)
    [FiniteDimensional ℝ (stabilizedKernel D M'.toLinearMap)]
    [FiniteDimensional ℝ (stabilizedKernel D M₀.toLinearMap)]
    (hcan' : CanCorrect (augmented D M'.toLinearMap) Q)
    (hcan₀ : CanCorrect (augmented D M₀.toLinearMap) Q)
    (k₀ : DetFrame.Frame (stabilizedKernel D M₀.toLinearMap))
    (f₀ : DetFrame.Frame (Aux n)) :
    (stabilizationScalar D hD M'.toLinearMap hcan'.split.onto (hM.symm ▸ k₀) f₀).symm 1 =
      (stabilizationScalar D hD M₀.toLinearMap hcan₀.split.onto k₀ f₀).symm 1 := by
  subst hM; rfl

private theorem stabScalar_push_eq_of_eq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) (Q : Y →L[ℝ] Aux n × W)
    {M0 M0' M1 M1' : Aux n →L[ℝ] Y} (h0 : M0 = M0') (h1 : M1 = M1')
    [FiniteDimensional ℝ (stabilizedKernel D M0.toLinearMap)]
    [FiniteDimensional ℝ (stabilizedKernel D M0'.toLinearMap)]
    [FiniteDimensional ℝ (stabilizedKernel D M1.toLinearMap)]
    [FiniteDimensional ℝ (stabilizedKernel D M1'.toLinearMap)]
    (hc0 : CanCorrect (augmented D M0.toLinearMap) Q)
    (hc1 : CanCorrect (augmented D M1.toLinearMap) Q)
    (hc0' : CanCorrect (augmented D M0'.toLinearMap) Q)
    (hc1' : CanCorrect (augmented D M1'.toLinearMap) Q)
    (k₀ : DetFrame.Frame (stabilizedKernel D M0'.toLinearMap))
    (f₀ : DetFrame.Frame (Aux n)) (v : determinantModel D) :
    stabilizationScalar D hD M1.toLinearMap hc1.split.onto
      (DetFrame.push (h0.symm ▸ k₀) (auxKernelMove D M0.toLinearMap M1.toLinearMap Q hc0 hc1)) f₀ v =
    stabilizationScalar D hD M1'.toLinearMap hc1'.split.onto
      (DetFrame.push k₀ (auxKernelMove D M0'.toLinearMap M1'.toLinearMap Q hc0' hc1')) f₀ v := by
  subst h0; subst h1; rfl

/-- Abstract Banach-space transport agreement: if `path` from `D₀ = P₀` to `D₁ = P₁` stays inside
`c.patch`, the affine stabilization homotopy from `M₀` to `M₁` stays `CanCorrect · Q`, the kernel
frame transition has positive determinant, and `y₀`, `y₁` have equal stabilization-chart values,
then `pathTransport h' path y₀ = y₁`. -/
private theorem orientation_agree_at_L {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ} {h' : PathLifting} {g' : CompactAnalysis} (hLaws : TransportLaws h' g')
    {D₀ D₁ P₀ P₁ : W →L[ℝ] Y}
    (hD0_fred : fredholmCondition D₀) (hD1_fred : fredholmCondition D₁)
    (hP0_fred : fredholmCondition P₀) (hP1_fred : fredholmCondition P₁)
    (hD0_eq : D₀ = P₀) (hD1_eq : D₁ = P₁)
    (path : Path (⟨D₀, hD0_fred⟩ : Locus W Y) (⟨D₁, hD1_fred⟩ : Locus W Y))
    (M₀ M₁ : Aux n →L[ℝ] Y)
    (hsurj₀ : Function.Surjective (stabilizedValue P₀ M₀.toLinearMap))
    (hsurj₁ : Function.Surjective (stabilizedValue P₁ M₁.toLinearMap))
    (Q : Y →L[ℝ] Aux n × W) (hQ_split : SplitBy (augmented P₀ M₀.toLinearMap) Q)
    [hfin0 : FiniteDimensional ℝ (stabilizedKernel P₀ M₀.toLinearMap)]
    (K₀ : DetFrame.Frame (stabilizedKernel P₀ M₀.toLinearMap))
    (K₁ : DetFrame.Frame (stabilizedKernel P₁ M₁.toLinearMap))
    (F_aux : DetFrame.Frame (Aux n))
    (hP1_dom : CanCorrect (augmented P₁ M₀.toLinearMap) Q)
    (hpath_in : ∀ τ : unitInterval, CanCorrect (augmented (path τ).1 M₀.toLinearMap) Q)
    (hLhom : ∀ s : unitInterval,
      CanCorrect (augmented P₁ (((1 - (s : ℝ)) • M₀ + (s : ℝ) • M₁).toLinearMap)) Q)
    (hK_push : ∀ (hLL : CanCorrect (augmented P₁ M₁.toLinearMap) Q),
      ∃ E_L : stabilizedKernel P₁ M₁.toLinearMap ≃ₗ[ℝ] stabilizedKernel P₁ M₁.toLinearMap,
        0 < LinearMap.det E_L.toLinearMap ∧
        DetFrame.push K₀ (kernelChange hQ_split.canCorrect hLL) = DetFrame.push K₁ E_L)
    (y₀ : fredholmOrientation D₀) (y₁ : fredholmOrientation D₁)
    (heval_eq :
      (orientCast hD0_eq y₀).val ((stabilizationScalar P₀ hP0_fred M₀.toLinearMap hsurj₀ K₀ F_aux).symm 1) =
      (orientCast hD1_eq y₁).val ((stabilizationScalar P₁ hP1_fred M₁.toLinearMap hsurj₁ K₁ F_aux).symm 1)) :
    pathTransport h' path y₀ = y₁ := by
  let c : Centre P₀ :=
    { dim := n, aux := M₀.toLinearMap, right := Q, split := hQ_split, basisK := K₀, basisF := F_aux }
  have ha_in : (⟨D₀, hD0_fred⟩ : Locus W Y) ∈ c.patch := by
    change D₀ ∈ c.domain; rw [hD0_eq]; exact c.mem
  have hb_in : (⟨D₁, hD1_fred⟩ : Locus W Y) ∈ c.patch := by
    change D₁ ∈ c.domain; rw [hD1_eq]; exact hP1_dom
  have hpt_eq := (hLaws _ _ path).2.2.1 ⟨P₀, hP0_fred⟩ c hpath_in ha_in hb_in
  set y_trans : fredholmOrientation D₁ := pathTransport h' path y₀
  suffices hy_cast : orientCast hD1_eq y_trans = orientCast hD1_eq y₁ from
    (orientCast hD1_eq).injective hy_cast
  have hval_trans :
      (orientCast hD1_eq y_trans).val ((c.scale hP1_dom hP1_fred).symm 1) =
        (orientCast hD0_eq y₀).val ((c.scale c.mem hP0_fred).symm 1) := by
    have h1 : c.integer hb_in hD1_fred y_trans = c.integer ha_in hD0_fred y₀ := by
      change c.integer hb_in hD1_fred (pathTransport h' path y₀) = _
      rw [hpt_eq, LinearEquiv.trans_apply]
      exact (c.integer hb_in hD1_fred).apply_symm_apply _
    have hL_cast := centre_integer_cast c hD1_eq hb_in hD1_fred hP1_dom hP1_fred y_trans
    have h0_cast := centre_integer_cast c hD0_eq ha_in hD0_fred c.mem hP0_fred y₀
    exact hL_cast.symm.trans (h1.trans h0_cast)
  have hscale0_eq : (c.scale c.mem hP0_fred).symm 1 =
      (stabilizationScalar P₀ hP0_fred M₀.toLinearMap hsurj₀ K₀ F_aux).symm 1 := by
    have hmv0 : c.move c.mem = LinearEquiv.refl ℝ _ :=
      LinearEquiv.ext fun x => kernelChange_self c.split.canCorrect x
    unfold Centre.scale stabilizationScalar
    simp only [c, hmv0, push_refl_frame]
  have hLL_can : CanCorrect (augmented P₁ M₁.toLinearMap) Q := by
    simpa only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] using hLhom 1
  let M_hom : Interval → (Aux n →L[ℝ] Y) := fun s => (1 - (s : ℝ)) • M₀ + (s : ℝ) • M₁
  have hMhom_cont : Continuous M_hom :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hMhom_0 : M_hom 0 = M₀ := by simp [M_hom]
  have hMhom_1 : M_hom 1 = M₁ := by simp [M_hom]
  haveI : ∀ (M' : Aux n →L[ℝ] Y), FiniteDimensional ℝ (stabilizedKernel P₁ M'.toLinearMap) :=
    fun M' => stabilized_finite P₁ M'.toLinearMap hP1_fred
  haveI : FiniteDimensional ℝ (stabilizedKernel P₁ c.aux) :=
    stabilized_finite P₁ c.aux hP1_fred
  haveI : FiniteDimensional ℝ (operatorKernel (augmented P₁ M₁.toLinearMap)) :=
    stabilized_finite P₁ M₁.toLinearMap hP1_fred
  haveI : FiniteDimensional ℝ (operatorKernel (augmented P₀ M₀.toLinearMap)) :=
    stabilized_finite P₀ M₀.toLinearMap hP0_fred
  let s₁ : determinantModel P₁ ≃ₗ[ℝ] ℝ := c.scale hP1_dom hP1_fred
  let s₂ : determinantModel P₁ ≃ₗ[ℝ] ℝ :=
    stabilizationScalar P₁ hP1_fred M₁.toLinearMap hLL_can.split.onto
      (DetFrame.push K₀ (kernelChange hQ_split.canCorrect hLL_can)) F_aux
  let s₃ : determinantModel P₁ ≃ₗ[ℝ] ℝ :=
    stabilizationScalar P₁ hP1_fred M₁.toLinearMap hsurj₁ K₁ F_aux
  have hpos_12 : 0 < s₂ (s₁.symm 1) := by
    have haux_pos := stabilizationScalar_ratio_pos_of_aux_path P₁ hP1_fred M_hom hMhom_cont Q hLhom
      (hMhom_0.symm ▸ DetFrame.push K₀ (c.move hP1_dom)) F_aux
    have hmove_trans : (c.move hP1_dom).trans
        (auxKernelMove P₁ M₀.toLinearMap M₁.toLinearMap Q hP1_dom hLL_can) =
        kernelChange hQ_split.canCorrect hLL_can :=
      kernelChange_trans hQ_split.canCorrect hP1_dom hLL_can
    have hpush_eq : DetFrame.push (DetFrame.push K₀ (c.move hP1_dom))
        (auxKernelMove P₁ M₀.toLinearMap M₁.toLinearMap Q hP1_dom hLL_can) =
        DetFrame.push K₀ (kernelChange hQ_split.canCorrect hLL_can) := by
      rw [push_push_frame, hmove_trans]
    have hs1_eq : (stabilizationScalar P₁ hP1_fred (M_hom 0).toLinearMap (hLhom 0).split.onto
        (hMhom_0.symm ▸ DetFrame.push K₀ (c.move hP1_dom)) F_aux).symm 1 = s₁.symm 1 :=
      stabScalar_eq_of_eq P₁ hP1_fred Q hMhom_0 (hLhom 0) hP1_dom
        (DetFrame.push K₀ (c.move hP1_dom)) F_aux
    have hs2_eq : ∀ v : determinantModel P₁,
        stabilizationScalar P₁ hP1_fred (M_hom 1).toLinearMap (hLhom 1).split.onto
          (DetFrame.push (hMhom_0.symm ▸ DetFrame.push K₀ (c.move hP1_dom))
            (auxKernelMove P₁ (M_hom 0).toLinearMap (M_hom 1).toLinearMap Q (hLhom 0) (hLhom 1)))
          F_aux v = s₂ v := fun v => by
      rw [stabScalar_push_eq_of_eq P₁ hP1_fred Q hMhom_0 hMhom_1 (hLhom 0) (hLhom 1) hP1_dom hLL_can
        (DetFrame.push K₀ (c.move hP1_dom)) F_aux v]
      dsimp only [s₂]
      rw [hpush_eq]
    rw [← hs1_eq, ← hs2_eq]
    exact haux_pos
  have hpos_23 : 0 < s₃ (s₂.symm 1) := by
    obtain ⟨E_L, hdetE_pos, hpush_K⟩ := hK_push hLL_can
    have hratio : s₃ (s₂.symm 1) = LinearMap.det E_L.toLinearMap := by
      dsimp only [s₃, s₂, stabilizationScalar]
      rw [hpush_K, LinearEquiv.trans_apply]
      have hchart : (stabilizationChart P₁ M₁.toLinearMap hP1_fred hsurj₁)
          (((stabilizationChart P₁ M₁.toLinearMap hP1_fred hLL_can.split.onto).trans
            (DetFrame.coord (DetFrame.push K₁ E_L) F_aux)).symm 1) =
          (DetFrame.coord (DetFrame.push K₁ E_L) F_aux).symm 1 := by
        simp only [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
      rw [hchart, coord_frameChange (DetFrame.push K₁ E_L) K₁ F_aux F_aux, F_aux.det_self,
        mul_one, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, det_push_self']
    rw [hratio]
    exact hdetE_pos
  have hval_eq : (orientCast hD1_eq y_trans).val (s₃.symm 1) = (orientCast hD1_eq y₁).val (s₃.symm 1) := by
    have h1 := orientation_val_eq_of_pos_ratio s₁ s₂ hpos_12 (orientCast hD1_eq y_trans)
    have h2 := orientation_val_eq_of_pos_ratio s₂ s₃ hpos_23 (orientCast hD1_eq y_trans)
    rw [← h2, ← h1]
    change (orientCast hD1_eq y_trans).val ((c.scale hP1_dom hP1_fred).symm 1) = _
    rw [hval_trans, hscale0_eq, heval_eq]
  apply (orientationTransport s₃).injective
  apply (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).injective
  exact hval_eq

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- Local constancy of the gluing orientation isomorphism around any `L₀ ∈ [Lmin, Lmax]` inside a
local trivialization domain `V`. -/
private theorem local_neck_compat {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (R_stab : ℝ) (hR_nn : 0 ≤ R_stab)
    (hR₁ : ∀ i : Fin C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L (Pi.single i 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0)
    (hR₂ : ∀ j : Fin C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L (Pi.single j 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0)
    (hLmin_stab : R_stab + 4 ≤ Lmin)
    (h : PathLifting)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (S : ∀ L, FloerStabilization (d L))
    (hSm : ∀ L, (S L).Matches C₁ C₂ I)
    (κ : ∀ L, (stabilizedKernel m₁.op (S L).L₁ × stabilizedKernel m₂.op (S L).L₂) ≃ₗ[ℝ]
      stabilizedKernel (d L).glued.op (S L).L₃)
    (hGlued : ∀ L, (S L).Glued (κ L))
    (Φ : ∀ L, (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] (d L).glued.orientation)
    (hFormula : ∀ L, FloerGluingFormula (d L) (S L) (κ L) (Φ L))
    (L₀ : Set.Icc Lmin Lmax)
    {V : Set (FloerParameterFiber T p r k δ)}
    (hVopen : @IsOpen (FloerParameterFiber T p r k δ) (FloerOperatorTopology T p r k δ) V)
    (hx₀V : (preglueStage d hd L₀).includeData ∈ V)
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData V)
    (hγV : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ V) :
    ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∃ t : FloerTransport (d L₀).glued (d L).glued,
        (Φ L₀).trans (t.orientation h) = Φ L := by
  haveI : CompleteSpace g.W := g.completeW
  haveI : CompleteSpace g.Y := g.completeY
  letI : TopologicalSpace (FloerParameterFiber T p r k δ) := FloerOperatorTopology T p r k δ
  -- Linearized operators `D` on `V` and their continuous pullback `P`
  have hEx : ∀ x : V, ∃ Aop : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) Aop ∧ fredholmCondition Aop := fun x => by
    obtain ⟨_, _, Aop, hA, hF⟩ :=
      FloerDerivative.onModels x.1.1 (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨Aop, hA, hF⟩
  choose D hD hFred using hEx
  have hDcont : Continuous (fun x : V => g.toTrivialization.pull D x) :=
    Operator.proved T p r k δ (preglueStage d hd L₀).includeData V hVopen hx₀V g D hD
  have hstage_cont : @Continuous (Set.Icc Lmin Lmax)
      (FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax)) inferInstance
      (FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)) (preglueStage d hd) :=
    continuous_preglueStage hm hLmin htube d hd
  have hγ_fib : Continuous (fun L : Set.Icc Lmin Lmax => (preglueStage d hd L).includeData) := by
    letI := FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)
    exact FloerStage.continuous_includeData.comp hstage_cont
  let P : Set.Icc Lmin Lmax → (g.W →L[ℝ] g.Y) := fun L =>
    g.toTrivialization.pull D ⟨(preglueStage d hd L).includeData, hγV L⟩
  have hP_cont : Continuous P := hDcont.comp (Continuous.subtype_mk hγ_fib hγV)
  have hP_eq : ∀ L, conjugated (d L).glued.op (pulledSrcEquiv d hd L₀ g hγV L)
      (pulledTgtEquiv d hd L₀ g hγV L) = P L :=
    fun L => pulledOp_eq d hd L₀ g hγV D hD L
  have hP_fred : ∀ L, fredholmCondition (P L) := fun L =>
    hP_eq L ▸ (mkConjugation (d L).glued.op (pulledSrcEquiv d hd L₀ g hγV L)
      (pulledTgtEquiv d hd L₀ g hγV L) (d L).glued.fredholm).fredholm
  -- Pulled-back stabilizations `M L : Aux (C₁.n + C₂.n) →L[ℝ] g.Y`
  let M : Set.Icc Lmin Lmax → (Aux (C₁.n + C₂.n) →L[ℝ] g.Y) :=
    pulledStab d hd C₁ C₂ I S hSm L₀ g hγV
  have hM_cont : ContinuousAt M L₀ :=
    tendsto_pulledStab htube d hd C₁ C₂ I S hSm R_stab hR_nn hR₁ hR₂ hLmin_stab L₀ g hγV
  let e_aux : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n) := canonicalAddAux C₁.n C₂.n
  let wAux : ∀ L, Aux ((S L).n₁ + (S L).n₂) ≃ₗ[ℝ] Aux (C₁.n + C₂.n) := fun L =>
    (castAuxEquiv (by rw [(hSm L).1, (hSm L).2.1] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)).symm
  have hM_apply : ∀ L (a : Aux ((S L).n₁ + (S L).n₂)),
      pulledTgtEquiv d hd L₀ g hγV L ((S L).L₃ a) = (M L).toLinearMap (wAux L a) := fun L a => by
    change pulledTgtEquiv d hd L₀ g hγV L ((S L).L₃ a) =
      pulledTgtEquiv d hd L₀ g hγV L ((S L).L₃
        ((castAuxEquiv (by rw [(hSm L).1, (hSm L).2.1] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂))
          ((castAuxEquiv (by rw [(hSm L).1, (hSm L).2.1] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)).symm a)))
    rw [(castAuxEquiv (by rw [(hSm L).1, (hSm L).2.1] : C₁.n + C₂.n = (S L).n₁ + (S L).n₂)).apply_symm_apply]
  -- Kernel conjugation `v_pull L` from `(d L).glued.op` to `P L`
  have hcomm_L : ∀ L (w : (d L).glued.W),
      P L (pulledSrcEquiv d hd L₀ g hγV L w) = pulledTgtEquiv d hd L₀ g hγV L ((d L).glued.op w) := fun L w => by
    rw [← hP_eq L]
    change pulledTgtEquiv d hd L₀ g hγV L ((d L).glued.op
      ((pulledSrcEquiv d hd L₀ g hγV L).symm (pulledSrcEquiv d hd L₀ g hγV L w))) = _
    rw [(pulledSrcEquiv d hd L₀ g hγV L).symm_apply_apply]
  let v_pull : ∀ L, stabilizedKernel (d L).glued.op (S L).L₃ ≃ₗ[ℝ]
      stabilizedKernel (P L) (M L).toLinearMap := fun L =>
    { toFun := fun x => ⟨(wAux L x.1.1, pulledSrcEquiv d hd L₀ g hγV L x.1.2), by
        have hx : (S L).L₃ x.1.1 + (d L).glued.op x.1.2 = 0 := x.2
        change (M L).toLinearMap (wAux L x.1.1) + P L (pulledSrcEquiv d hd L₀ g hγV L x.1.2) = 0
        rw [← hM_apply L, hcomm_L L, ← map_add, hx, map_zero]⟩
      invFun := fun y => ⟨((wAux L).symm y.1.1, (pulledSrcEquiv d hd L₀ g hγV L).symm y.1.2), by
        have hy : (M L).toLinearMap y.1.1 + P L y.1.2 = 0 := y.2
        change (S L).L₃ ((wAux L).symm y.1.1) + (d L).glued.op ((pulledSrcEquiv d hd L₀ g hγV L).symm y.1.2) = 0
        apply (pulledTgtEquiv d hd L₀ g hγV L).injective
        rw [map_add, map_zero, hM_apply L, ← hcomm_L L, (wAux L).apply_symm_apply,
          (pulledSrcEquiv d hd L₀ g hγV L).apply_symm_apply]
        exact hy⟩
      left_inv := fun x => Subtype.ext (Prod.ext ((wAux L).symm_apply_apply x.1.1)
        ((pulledSrcEquiv d hd L₀ g hγV L).symm_apply_apply x.1.2))
      right_inv := fun y => Subtype.ext (Prod.ext ((wAux L).apply_symm_apply y.1.1)
        ((pulledSrcEquiv d hd L₀ g hγV L).apply_symm_apply y.1.2))
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun c x => Subtype.ext (Prod.ext (_root_.map_smul _ _ _) (_root_.map_smul _ _ _)) }
  let eK₁ : ∀ L, stabilizedKernel m₁.op C₁.L ≃ₗ[ℝ] stabilizedKernel m₁.op (S L).L₁ := fun L =>
    castStabKer m₁.op (hSm L).1.symm (hSm L).2.2.1.symm
  let eK₂ : ∀ L, stabilizedKernel m₂.op C₂.L ≃ₗ[ℝ] stabilizedKernel m₂.op (S L).L₂ := fun L =>
    castStabKer m₂.op (hSm L).2.1.symm (hSm L).2.2.2.1.symm
  let κ_pull : ∀ L, (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) ≃ₗ[ℝ]
      stabilizedKernel (P L) (M L).toLinearMap := fun L =>
    ((eK₁ L).prod (eK₂ L)).trans ((κ L).trans (v_pull L))
  -- Verify `h_ortho` from `(S L).Glued (κ L)` and `(S L).proj_ortho`
  have h_ortho : ∀ (L : Set.Icc Lmin Lmax)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
      (z : stabilizedKernel (P L) (M L).toLinearMap),
      I.inner (e_aux (x.1.1.1, x.2.1.1) - (κ_pull L x).1.1) z.1.1 +
        pulledInner d hd hL2 L₀ g hγV L
          (pulledSrcEquiv d hd L₀ g hγV L ((d L).preglue (x.1.1.2, x.2.1.2)) - (κ_pull L x).1.2)
          z.1.2 = 0 := by
    intro L x z
    let x' : stabilizedKernel m₁.op (S L).L₁ × stabilizedKernel m₂.op (S L).L₂ :=
      (eK₁ L x.1, eK₂ L x.2)
    have ho := (S L).proj_ortho x' ((v_pull L).symm z)
    have hgl := (hGlued L) x'
    have haux_match : ∀ (a b : Aux ((S L).n₁ + (S L).n₂)),
        (S L).innerF a b = I.inner (wAux L a) (wAux L b) := by
      obtain ⟨hn₁, hn₂, _, _, hI⟩ := hSm L
      intro a b
      have heq_inner : ∀ {m : ℕ} (hm : C₁.n + C₂.n = m) (f : Aux m →ₗ[ℝ] Aux m →ₗ[ℝ] ℝ),
          HEq f I.inner → ∀ (u v : Aux m), f u v = I.inner ((castAuxEquiv hm).symm u) ((castAuxEquiv hm).symm v) := by
        intro m hm f hf u v
        subst hm
        have hf' : f = I.inner := eq_of_heq hf
        subst hf'
        have hid : (castAuxEquiv (rfl : C₁.n + C₂.n = C₁.n + C₂.n)).symm = LinearEquiv.refl ℝ _ := by
          ext p i; simp [castAuxEquiv]
        rw [hid]; rfl
      exact heq_inner (by rw [hn₁, hn₂]) (S L).innerF hI a b
    have he_match : wAux L ((S L).e.toLinearMap (x'.1.1.1, x'.2.1.1)) = e_aux (x.1.1.1, x.2.1.1) := by
      obtain ⟨hn₁, hn₂, hL₁, hL₂, _⟩ := hSm L
      have hcast1 : ∀ {n : ℕ} {L' : Aux n →ₗ[ℝ] m₁.Y} (hn : C₁.n = n) (hL : HEq C₁.L L')
          (u : stabilizedKernel m₁.op C₁.L),
          (castStabKer m₁.op hn hL u).1.1 = castAuxEquiv hn u.1.1 := by
        intro n L' hn hL u; subst hn; have h := eq_of_heq hL; subst h
        ext i; simp [castStabKer, castAuxEquiv]
      have hcast2 : ∀ {n : ℕ} {L' : Aux n →ₗ[ℝ] m₂.Y} (hn : C₂.n = n) (hL : HEq C₂.L L')
          (u : stabilizedKernel m₂.op C₂.L),
          (castStabKer m₂.op hn hL u).1.1 = castAuxEquiv hn u.1.1 := by
        intro n L' hn hL u; subst hn; have h := eq_of_heq hL; subst h
        ext i; simp [castStabKer, castAuxEquiv]
      ext idx
      change ((S L).e.toLinearMap (x'.1.1.1, x'.2.1.1)) (finCongr (by rw [hn₁, hn₂]) idx) = e_aux (x.1.1.1, x.2.1.1) idx
      rw [(S L).e_apply]
      have hx1 : x'.1.1.1 = castAuxEquiv hn₁.symm x.1.1.1 := hcast1 hn₁.symm hL₁.symm x.1
      have hx2 : x'.2.1.1 = castAuxEquiv hn₂.symm x.2.1.1 := hcast2 hn₂.symm hL₂.symm x.2
      rw [hx1, hx2]
      refine Fin.addCases ?_ ?_ idx
      · intro i
        have hidx : finCongr (by rw [hn₁, hn₂]) (Fin.castAdd C₂.n i) =
            Fin.castAdd (S L).n₂ (finCongr hn₁.symm i) := by ext; simp
        rw [hidx, Fin.addCases_left]
        simp [e_aux, canonicalAddAux, castAuxEquiv]
      · intro j
        have hidx : finCongr (by rw [hn₁, hn₂]) (Fin.natAdd C₁.n j) =
            Fin.natAdd (S L).n₁ (finCongr hn₂.symm j) := by ext; simp [hn₁]
        rw [hidx, Fin.addCases_right]
        simp [e_aux, canonicalAddAux, castAuxEquiv]
    have hx_snd1 : x'.1.1.2 = x.1.1.2 := by
      obtain ⟨hn₁, _, hL₁, _, _⟩ := hSm L
      have h : ∀ {n : ℕ} {L' : Aux n →ₗ[ℝ] m₁.Y} (hn : C₁.n = n) (hL : HEq C₁.L L')
          (u : stabilizedKernel m₁.op C₁.L), (castStabKer m₁.op hn hL u).1.2 = u.1.2 := by
        intro n L' hn hL u; subst hn; have h := eq_of_heq hL; subst h; rfl
      exact h hn₁.symm hL₁.symm x.1
    have hx_snd2 : x'.2.1.2 = x.2.1.2 := by
      obtain ⟨_, hn₂, _, hL₂, _⟩ := hSm L
      have h : ∀ {n : ℕ} {L' : Aux n →ₗ[ℝ] m₂.Y} (hn : C₂.n = n) (hL : HEq C₂.L L')
          (u : stabilizedKernel m₂.op C₂.L), (castStabKer m₂.op hn hL u).1.2 = u.1.2 := by
        intro n L' hn hL u; subst hn; have h := eq_of_heq hL; subst h; rfl
      exact h hn₂.symm hL₂.symm x.2
    have hv_fst : ((v_pull L).symm z).1.1 = (wAux L).symm z.1.1 := rfl
    rw [haux_match] at ho
    dsimp only [FloerGluingDiagram.preglueKernel] at ho
    rw [hv_fst, map_sub, he_match, (wAux L).apply_symm_apply] at ho
    have hκ1 : wAux L ((S L).proj (FloerGluingDiagram.preglueKernel (d L) (S L).e (S L).L₁ (S L).L₂ x')).1 =
        (κ_pull L x).1.1 := by
      rw [← hgl]; rfl
    have hκ2 : ((S L).proj (FloerGluingDiagram.preglueKernel (d L) (S L).e (S L).L₁ (S L).L₂ x')).2 =
        (pulledSrcEquiv d hd L₀ g hγV L).symm (κ_pull L x).1.2 := by
      rw [← hgl]
      change ((κ L) x').1.2 = (pulledSrcEquiv d hd L₀ g hγV L).symm (pulledSrcEquiv d hd L₀ g hγV L ((κ L) x').1.2)
      exact ((pulledSrcEquiv d hd L₀ g hγV L).symm_apply_apply _).symm
    dsimp only [FloerGluingDiagram.preglueKernel] at hκ1 hκ2
    rw [hκ1] at ho
    have hinner_eq : (d L).inner
        ⟨(d L).preglue (x'.1.1.2, x'.2.1.2) -
          ((S L).proj ((S L).e.toLinearMap (x'.1.1.1, x'.2.1.1), (d L).preglue (x'.1.1.2, x'.2.1.2))).2,
          (hL2 L).symm ▸ Submodule.mem_top⟩
        ⟨((v_pull L).symm z).1.2, (hL2 L).symm ▸ Submodule.mem_top⟩ =
        pulledInner d hd hL2 L₀ g hγV L
          (pulledSrcEquiv d hd L₀ g hγV L ((d L).preglue (x.1.1.2, x.2.1.2)) - (κ_pull L x).1.2) z.1.2 := by
      unfold pulledInner
      congr 2
      apply Subtype.ext
      change (d L).preglue (x'.1.1.2, x'.2.1.2) - _ =
        (pulledSrcEquiv d hd L₀ g hγV L).symm
          (pulledSrcEquiv d hd L₀ g hγV L ((d L).preglue (x.1.1.2, x.2.1.2)) - (κ_pull L x).1.2)
      rw [hκ2, hx_snd1, hx_snd2, map_sub, (pulledSrcEquiv d hd L₀ g hγV L).symm_apply_apply]
    rw [hinner_eq] at ho
    exact ho
  -- Right inverse `Q` splitting `augmented (P L₀) (M L₀)`
  have hsurj_P : ∀ L, Function.Surjective (stabilizedValue (P L) (M L).toLinearMap) := fun L y => by
    obtain ⟨⟨a, w⟩, h⟩ := (S L).surj₃ ((pulledTgtEquiv d hd L₀ g hγV L).symm y)
    refine ⟨⟨wAux L a, pulledSrcEquiv d hd L₀ g hγV L w⟩, ?_⟩
    change (S L).L₃ a + (d L).glued.op w = (pulledTgtEquiv d hd L₀ g hγV L).symm y at h
    change (M L).toLinearMap (wAux L a) + P L (pulledSrcEquiv d hd L₀ g hγV L w) = y
    rw [← hM_apply L, hcomm_L L, ← map_add, h, (pulledTgtEquiv d hd L₀ g hγV L).apply_symm_apply]
  obtain ⟨hcan_open, _, _, _, _⟩ := determinantFamilyAnalysis.2.1 (Aux (C₁.n + C₂.n) × g.W) g.Y
  obtain ⟨_, _, _, _, hsplit_ex⟩ := determinantFamilyAnalysis.2.1 g.W g.Y
  obtain ⟨Q, hQ_split⟩ := hsplit_ex (P L₀) (hP_fred L₀) (C₁.n + C₂.n) (M L₀).toLinearMap (hsurj_P L₀)
  -- Fix frames and build `Centre (P L₀)`
  letI := stabilized_finite m₁.op C₁.L m₁.fredholm
  letI := stabilized_finite m₂.op C₂.L m₂.fredholm
  letI : ∀ L, FiniteDimensional ℝ (stabilizedKernel (P L) (M L).toLinearMap) :=
    fun L => stabilized_finite (P L) (M L).toLinearMap (hP_fred L)
  haveI : Module.Free ℝ (stabilizedKernel m₁.op C₁.L) := Module.Free.of_divisionRing ℝ _
  haveI : Module.Free ℝ (stabilizedKernel m₂.op C₂.L) := Module.Free.of_divisionRing ℝ _
  let k₁ : DetFrame.Frame (stabilizedKernel m₁.op C₁.L) := Module.finBasis ℝ _
  let f₁ : DetFrame.Frame (Aux C₁.n) := Module.finBasis ℝ _
  let k₂ : DetFrame.Frame (stabilizedKernel m₂.op C₂.L) := Module.finBasis ℝ _
  let f₂ : DetFrame.Frame (Aux C₂.n) := Module.finBasis ℝ _
  let F_aux : DetFrame.Frame (Aux (C₁.n + C₂.n)) := joinedFrame e_aux f₁ f₂
  let K_frame : ∀ L, DetFrame.Frame (stabilizedKernel (P L) (M L).toLinearMap) :=
    fun L => joinedFrame (κ_pull L) k₁ k₂
  let c : Centre (P L₀) :=
    { dim := C₁.n + C₂.n
      aux := (M L₀).toLinearMap
      right := Q
      split := hQ_split
      basisK := K_frame L₀
      basisF := F_aux }
  -- Open neighborhood where (1) straight segment stays in `c.domain`, (2) affine aux homotopy stays in `CanCorrect · Q`, (3) `det T(L) > 0`
  have hdom_open : IsOpen c.domain :=
    ((determinantFamilyAnalysis.2.2.1 g.W g.Y).2.1 ⟨P L₀, hP_fred L₀⟩ c).1
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.1 (hdom_open.preimage hP_cont) L₀ c.mem
  have hseg_dom : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ τ : unitInterval, P ⟨(1 - (τ : ℝ)) * L₀.1 + (τ : ℝ) * L.1, by
        have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
        have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
        exact ⟨by nlinarith [L₀.2.1, L.2.1], by nlinarith [L₀.2.2, L.2.2]⟩⟩ ∈ c.domain := by
    filter_upwards [Metric.ball_mem_nhds L₀ hδ₁_pos] with L hL τ
    refine hδ₁_sub ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hL ⊢
    have hdiff : ((1 - (τ : ℝ)) * L₀.1 + (τ : ℝ) * L.1) - L₀.1 = (τ : ℝ) * (L.1 - L₀.1) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg τ.2.1]
    calc (τ : ℝ) * |L.1 - L₀.1| ≤ 1 * |L.1 - L₀.1| := mul_le_mul_of_nonneg_right τ.2.2 (abs_nonneg _)
      _ = |L.1 - L₀.1| := one_mul _
      _ < δ₁ := hL
  -- `CanCorrect (augmented (P L) ((1 - s) • M L₀ + s • M L)) Q` for all `s ∈ [0, 1]`
  have haug_open_Q : IsOpen {A : (Aux (C₁.n + C₂.n) × g.W) →L[ℝ] g.Y | CanCorrect A Q} :=
    hcan_open.preimage (continuous_id.prod_mk continuous_const)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.1 haug_open_Q
    (augmented (P L₀) (M L₀).toLinearMap) hQ_split.canCorrect
  have hev_P_small : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ‖P L - P L₀‖ < η / 3 := by
    have h1 := (Metric.tendsto_nhds.1 (hP_cont.continuousAt (x := L₀))) (η / 3) (by positivity)
    filter_upwards [h1] with L hL; rwa [dist_eq_norm] at hL
  have hev_M_small : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ‖M L - M L₀‖ < η / 3 := by
    have h1 := (Metric.tendsto_nhds.1 hM_cont) (η / 3) (by positivity)
    filter_upwards [h1] with L hL; rwa [dist_eq_norm] at hL
  have hev_homotopy : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ s : unitInterval, CanCorrect
        (augmented (P L) (((1 - (s : ℝ)) • M L₀ + (s : ℝ) • M L).toLinearMap)) Q := by
    filter_upwards [hev_P_small, hev_M_small] with L hLP hLM s
    refine hη_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_eq : augmented (P L) (((1 - (s : ℝ)) • M L₀ + (s : ℝ) • M L).toLinearMap) -
        augmented (P L₀) (M L₀).toLinearMap =
        ((s : ℝ) • (M L - M L₀)).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W) +
        (P L - P L₀).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W) := by
      refine ContinuousLinearMap.ext fun p => ?_
      rcases p with ⟨a, w⟩
      change ((1 - (s : ℝ)) • M L₀ a + (s : ℝ) • M L a + P L w) - (M L₀ a + P L₀ w) =
        (s : ℝ) • (M L a - M L₀ a) + (P L w - P L₀ w)
      module
    rw [hdiff_eq]
    have hfst_le : ‖ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]; exact le_max_left ‖p.1‖ ‖p.2‖
    have hsnd_le : ‖ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]; exact le_max_right ‖p.1‖ ‖p.2‖
    have h1 : ‖((s : ℝ) • (M L - M L₀)).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W)‖ ≤
        ‖M L - M L₀‖ := by
      calc ‖((s : ℝ) • (M L - M L₀)).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W)‖
          ≤ ‖(s : ℝ) • (M L - M L₀)‖ * ‖ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (|(s : ℝ)| * ‖M L - M L₀‖) * 1 := by
            rw [norm_smul (s : ℝ) (M L - M L₀), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hfst_le (by positivity)
        _ ≤ (1 * ‖M L - M L₀‖) * 1 := by
            rw [abs_of_nonneg s.2.1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)) zero_le_one
        _ = ‖M L - M L₀‖ := by ring
    have h2 : ‖(P L - P L₀).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W)‖ ≤
        ‖P L - P L₀‖ := by
      calc ‖(P L - P L₀).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W)‖
          ≤ ‖P L - P L₀‖ * ‖ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P L - P L₀‖ * 1 :=
            mul_le_mul_of_nonneg_left hsnd_le (norm_nonneg _)
        _ = ‖P L - P L₀‖ := mul_one _
    calc ‖((s : ℝ) • (M L - M L₀)).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W) +
          (P L - P L₀).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W)‖
        ≤ ‖((s : ℝ) • (M L - M L₀)).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W)‖ +
          ‖(P L - P L₀).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W)‖ := norm_add_le _ _
      _ ≤ ‖M L - M L₀‖ + ‖P L - P L₀‖ := add_le_add h1 h2
      _ < η / 3 + η / 3 := add_lt_add hLM hLP
      _ < η := by linarith
  have hev_LL : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, CanCorrect (augmented (P L) (M L).toLinearMap) Q := by
    filter_upwards [hev_homotopy] with L hL
    have h1 := hL 1
    simpa only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] using h1
  have hev_det := det_kernelTransition_pos htube d hd hL2 L₀ g hγV C₁ C₂ I e_aux P hP_cont.continuousAt
    M hM_cont Q hQ_split.canCorrect hev_LL κ_pull h_ortho
  obtain ⟨h', g', hLaws⟩ := determinantFamilyAnalysis.2.2.2
  filter_upwards [hseg_dom, hev_homotopy, hev_det] with L hLseg hLhom hLdet
  -- Construct the explicit local transport `t : FloerTransport (d L₀).glued (d L).glued`
  let t : FloerTransport (d L₀).glued (d L).glued :=
    preglueSegmentTransport hm hLmin htube d hd L₀ hVopen hx₀V g hγV D hD hFred L
  refine ⟨t, ?_⟩
  -- Prove `(Φ L₀).trans (t.orientation h) = Φ L` on pure tensors `x₁ ⊗ₜ[ℤ] x₂`
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x₁ x₂
  change t.orientation h (Φ L₀ (x₁ ⊗ₜ[ℤ] x₂)) = Φ L (x₁ ⊗ₜ[ℤ] x₂)
  rw [t.orientation_indep h h']
  have hP0_eq : conjugated (d L₀).glued.op t.entry t.exit = P L₀ := hP_eq L₀
  have hPL_eq : conjugated (d L).glued.op t.entry' t.exit' = P L := hP_eq L
  -- Cast `t.path` into `P L₀ → P L` using `TransportLaws` inside `c.patch`
  have hPL_dom : P L ∈ c.domain := by
    have h1 := hLseg 1
    have hL_val : ∀ (hmem : (1 - ((1 : unitInterval) : ℝ)) * L₀.1 + ((1 : unitInterval) : ℝ) * L.1 ∈
        Set.Icc Lmin Lmax),
        (⟨(1 - ((1 : unitInterval) : ℝ)) * L₀.1 + ((1 : unitInterval) : ℝ) * L.1, hmem⟩ :
          Set.Icc Lmin Lmax) = L := fun _ => Subtype.ext (by simp)
    rw [hL_val] at h1
    exact h1
  have hpath_in : ∀ τ : unitInterval, t.path τ ∈ c.patch := fun τ => hLseg τ
  -- Compare `y_trans := pathTransport h' t.path y₀` and `y_L` via abstract `orientation_agree_at_L`
  set y₀ : fredholmOrientation (conjugated (d L₀).glued.op t.entry t.exit) :=
    t.conj.orientation (d L₀).glued.op t.entry t.exit (d L₀).glued.fredholm (Φ L₀ (x₁ ⊗ₜ[ℤ] x₂))
  set y_trans : fredholmOrientation (conjugated (d L).glued.op t.entry' t.exit') :=
    pathTransport h' t.path y₀
  set y_L : fredholmOrientation (conjugated (d L).glued.op t.entry' t.exit') :=
    t.conj'.orientation (d L).glued.op t.entry' t.exit' (d L).glued.fredholm (Φ L (x₁ ⊗ₜ[ℤ] x₂))
  suffices hy_eq : y_trans = y_L by
    unfold FloerTransport.orientation
    simp only [LinearEquiv.trans_apply]
    change (t.conj'.orientation (d L).glued.op t.entry' t.exit' (d L).glued.fredholm).symm y_trans = _
    rw [hy_eq]
    exact (t.conj'.orientation (d L).glued.op t.entry' t.exit' (d L).glued.fredholm).symm_apply_apply _
  -- Step 1: Evaluate `(orientCast (hP_eq L') ...).val ((stabilizationScalar ...).symm 1)` via `chartNaturality_spec` + `hFormula`
  have heval_at : ∀ (L' : Set.Icc Lmin Lmax)
      (c' : Conjugation (d L').glued.op (pulledSrcEquiv d hd L₀ g hγV L') (pulledTgtEquiv d hd L₀ g hγV L')),
      (orientCast (hP_eq L') (c'.orientation (d L').glued.op _ _ (d L').glued.fredholm (Φ L' (x₁ ⊗ₜ[ℤ] x₂)))).val
        ((stabilizationScalar (P L') (hP_fred L') (M L').toLinearMap (hsurj_P L') (K_frame L') F_aux).symm 1) =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op C₁.L) + C₁.n) * C₂.n) *
        ((x₁.val ((stabilizationScalar m₁.op m₁.fredholm C₁.L C₁.surj k₁ f₁).symm 1) : ℝ) *
         (x₂.val ((stabilizationScalar m₂.op m₂.fredholm C₂.L C₂.surj k₂ f₂).symm 1) : ℝ)) := by
    intro L' c'
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (S L').L₁) :=
      stabilized_finite m₁.op (S L').L₁ m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (S L').L₂) :=
      stabilized_finite m₂.op (S L').L₂ m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel (d L').glued.op (S L').L₃) :=
      stabilized_finite (d L').glued.op (S L').L₃ (d L').glued.fredholm
    let k₁' := DetFrame.push k₁ (eK₁ L')
    let k₂' := DetFrame.push k₂ (eK₂ L')
    let f₁' := DetFrame.push f₁ (castAuxEquiv (hSm L').1.symm)
    let f₂' := DetFrame.push f₂ (castAuxEquiv (hSm L').2.1.symm)
    have hK_eq : DetFrame.push (joinedFrame (κ L') k₁' k₂') (v_pull L') = K_frame L' := by
      have h1 := push_joinedFrame' (eK₁ L').symm (eK₂ L').symm (v_pull L') (κ L') (κ_pull L')
        (fun a b => by simp [κ_pull]) k₁' k₂'
      have hpk1 : DetFrame.push k₁' (eK₁ L').symm = k₁ := by
        dsimp only [k₁']; rw [push_push_frame, LinearEquiv.self_trans_symm, push_refl_frame]
      have hpk2 : DetFrame.push k₂' (eK₂ L').symm = k₂ := by
        dsimp only [k₂']; rw [push_push_frame, LinearEquiv.self_trans_symm, push_refl_frame]
      rw [h1, hpk1, hpk2]
    have hF_eq : DetFrame.push (joinedFrame (S L').e f₁' f₂') (wAux L') = F_aux := by
      have hcomp_e : ∀ (a : Aux (S L').n₁) (b : Aux (S L').n₂),
          wAux L' ((S L').e (a, b)) =
            e_aux ((castAuxEquiv (hSm L').1.symm).symm a, (castAuxEquiv (hSm L').2.1.symm).symm b) := by
        intro a b
        obtain ⟨hn₁, hn₂, _, _, _⟩ := hSm L'
        ext idx
        change ((S L').e.toLinearMap (a, b)) (finCongr (by rw [hn₁, hn₂]) idx) = _
        rw [(S L').e_apply]
        refine Fin.addCases ?_ ?_ idx
        · intro i
          have hidx : finCongr (by rw [hn₁, hn₂]) (Fin.castAdd C₂.n i) =
              Fin.castAdd (S L').n₂ (finCongr hn₁.symm i) := by ext; simp
          rw [hidx, Fin.addCases_left]
          simp [e_aux, canonicalAddAux, castAuxEquiv]
        · intro j
          have hidx : finCongr (by rw [hn₁, hn₂]) (Fin.natAdd C₁.n j) =
              Fin.natAdd (S L').n₁ (finCongr hn₂.symm j) := by ext; simp [hn₁]
          rw [hidx, Fin.addCases_right]
          simp [e_aux, canonicalAddAux, castAuxEquiv]
      have h1 := push_joinedFrame' (castAuxEquiv (hSm L').1.symm).symm
        (castAuxEquiv (hSm L').2.1.symm).symm (wAux L') (S L').e e_aux hcomp_e f₁' f₂'
      have hpf1 : DetFrame.push f₁' (castAuxEquiv (hSm L').1.symm).symm = f₁ := by
        dsimp only [f₁']; rw [push_push_frame, LinearEquiv.self_trans_symm, push_refl_frame]
      have hpf2 : DetFrame.push f₂' (castAuxEquiv (hSm L').2.1.symm).symm = f₂ := by
        dsimp only [f₂']; rw [push_push_frame, LinearEquiv.self_trans_symm, push_refl_frame]
      rw [h1, hpf1, hpf2]
    rw [← hK_eq, ← hF_eq, orientCast_conj_eval (d L').glued.op (d L').glued.fredholm
      (pulledSrcEquiv d hd L₀ g hγV L') (pulledTgtEquiv d hd L₀ g hγV L') c' (hP_eq L') (hP_fred L')
      (S L').L₃ (S L').surj₃ (M L').toLinearMap (hsurj_P L') (wAux L') (hM_apply L') (v_pull L')
      (fun _ => rfl) (fun _ => rfl) (joinedFrame (κ L') k₁' k₂') (joinedFrame (S L').e f₁' f₂')]
    rw [hFormula L' k₁' f₁' k₂' f₂' x₁ x₂]
    have hdim1 : Module.finrank ℝ (stabilizedKernel m₁.op (S L').L₁) =
        Module.finrank ℝ (stabilizedKernel m₁.op C₁.L) := (eK₁ L').finrank_eq.symm
    have hsc1 := stabilizationScalar_cast_eq m₁.op m₁.fredholm (hSm L').1.symm (hSm L').2.2.1.symm
      C₁.surj (S L').surj₁ k₁ f₁
    have hsc2 := stabilizationScalar_cast_eq m₂.op m₂.fredholm (hSm L').2.1.symm (hSm L').2.2.2.1.symm
      C₂.surj (S L').surj₂ k₂ f₂
    rw [hdim1, hsc1, hsc2, (hSm L').1, (hSm L').2.1]
  -- Step 2: Kernel frame transition `E_L` has positive determinant
  haveI : FiniteDimensional ℝ (operatorKernel (augmented (P L) (M L).toLinearMap)) :=
    stabilized_finite (P L) (M L).toLinearMap (hP_fred L)
  have hK_push : ∀ (hLL : CanCorrect (augmented (P L) (M L).toLinearMap) Q),
      ∃ E_L : stabilizedKernel (P L) (M L).toLinearMap ≃ₗ[ℝ] stabilizedKernel (P L) (M L).toLinearMap,
        0 < LinearMap.det E_L.toLinearMap ∧
        DetFrame.push (K_frame L₀) (kernelChange hQ_split.canCorrect hLL) = DetFrame.push (K_frame L) E_L := by
    intro hLL
    let T_L := ((κ_pull L).trans (kernelChange hQ_split.canCorrect hLL).symm).trans (κ_pull L₀).symm
    have hdet_pos : 0 < LinearMap.det T_L.toLinearMap := hLdet hLL
    let E_L : stabilizedKernel (P L) (M L).toLinearMap ≃ₗ[ℝ] stabilizedKernel (P L) (M L).toLinearMap :=
      ((κ_pull L).symm.trans (κ_pull L₀)).trans (kernelChange hQ_split.canCorrect hLL)
    have hE_conj : E_L.toLinearMap = (κ_pull L).conj T_L.symm.toLinearMap := by
      apply LinearMap.ext; intro x
      simp [E_L, T_L, LinearEquiv.conj_apply]; rfl
    have hdetE_pos : 0 < LinearMap.det E_L.toLinearMap := by
      have hdet_symm : 0 < LinearMap.det T_L.symm.toLinearMap := by
        have hmul : LinearMap.det T_L.toLinearMap * LinearMap.det T_L.symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp,
            show T_L.toLinearMap.comp T_L.symm.toLinearMap = LinearMap.id from
              LinearMap.ext fun x => T_L.apply_symm_apply x]
          exact LinearMap.det_id
        exact pos_of_mul_pos_right (hmul.symm ▸ zero_lt_one) hdet_pos.le
      have hconj_eq : LinearMap.det E_L.toLinearMap = LinearMap.det T_L.symm.toLinearMap := by
        rw [hE_conj]
        exact LinearMap.det_conj T_L.symm.toLinearMap (κ_pull L)
      rwa [hconj_eq]
    have hpush_K : DetFrame.push (K_frame L₀) (kernelChange hQ_split.canCorrect hLL) =
        DetFrame.push (K_frame L) E_L := by
      have h1 : DetFrame.push (K_frame L) ((κ_pull L).symm.trans (κ_pull L₀)) = K_frame L₀ := by
        have := push_joinedFrame' (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _)
          ((κ_pull L).symm.trans (κ_pull L₀)) (κ_pull L) (κ_pull L₀)
          (fun a b => by simp) k₁ k₂
        simpa only [push_refl_frame] using this
      rw [← h1, push_push_frame]
    exact ⟨E_L, hdetE_pos, hpush_K⟩
  have heval_eq :
      (orientCast hP0_eq y₀).val ((stabilizationScalar (P L₀) (hP_fred L₀) (M L₀).toLinearMap (hsurj_P L₀) (K_frame L₀) F_aux).symm 1) =
      (orientCast hPL_eq y_L).val ((stabilizationScalar (P L) (hP_fred L) (M L).toLinearMap (hsurj_P L) (K_frame L) F_aux).symm 1) := by
    apply Int.cast_injective (α := ℝ)
    exact (heval_at L₀ t.conj).trans (heval_at L t.conj').symm
  exact orientation_agree_at_L (g' := g')
    (hfin0 := stabilized_finite (P L₀) (M L₀).toLinearMap (hP_fred L₀))
    hLaws t.conj.fredholm t.conj'.fredholm (hP_fred L₀) (hP_fred L)
    hP0_eq hPL_eq t.path (M L₀) (M L) (hsurj_P L₀) (hsurj_P L) Q hQ_split (K_frame L₀) (K_frame L)
    F_aux hPL_dom hpath_in hLhom hK_push y₀ y_L heval_eq

end LocalConstancy

/-! ### Section 3: Global connectedness over `Set.Ici L_thresh` -/

section GlobalConnectedness

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private theorem stage_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hd₁ : d₁.IsPregluing A L) (hd₂ : d₂.IsPregluing A L) :
    d₁.glued.stage.path = d₂.glued.stage.path ∧ d₁.glued.stage.map = d₂.glued.stage.map := by
  have hH : d₁.glued.stage.path.H = d₂.glued.stage.path.H := by
    funext s
    rcases le_total 0 s with hs | hs
    · exact (hd₁.2.2.2.1 s hs).1.trans (hd₂.2.2.2.1 s hs).1.symm
    · exact (hd₁.2.2.2.2.1 s hs).1.trans (hd₂.2.2.2.2.1 s hs).1.symm
  have hJ : d₁.glued.stage.path.J = d₂.glued.stage.path.J := by
    funext s
    rcases le_total 0 s with hs | hs
    · exact (hd₁.2.2.2.1 s hs).2.trans (hd₂.2.2.2.1 s hs).2.symm
    · exact (hd₁.2.2.2.2.1 s hs).2.trans (hd₂.2.2.2.2.1 s hs).2.symm
  have hminus : d₁.glued.stage.path.minus = d₂.glued.stage.path.minus := by
    let R : ℕ := max d₁.glued.R d₂.glued.R
    have h1 := (d₁.glued.stage.left (-(R : ℝ)) (neg_le_neg (Nat.cast_le.2 (le_max_left _ _)))).2
    have h2 := (d₂.glued.stage.left (-(R : ℝ)) (neg_le_neg (Nat.cast_le.2 (le_max_right _ _)))).2
    rw [← h1, ← h2, hJ]
  have hplus : d₁.glued.stage.path.plus = d₂.glued.stage.path.plus := by
    let R : ℕ := max d₁.glued.R d₂.glued.R
    have h1 := (d₁.glued.stage.right (R : ℝ) (Nat.cast_le.2 (le_max_left _ _))).2
    have h2 := (d₂.glued.stage.right (R : ℝ) (Nat.cast_le.2 (le_max_right _ _))).2
    rw [← h1, ← h2, hJ]
  have hpath : d₁.glued.stage.path = d₂.glued.stage.path := by
    cases hp₁ : d₁.glued.stage.path; cases hp₂ : d₂.glued.stage.path
    simp only [hp₁, hp₂] at hH hJ hminus hplus
    subst hH hJ hminus hplus; rfl
  have hu : d₁.glued.stage.map.u = d₂.glued.stage.map.u := by
    ext ⟨t, s⟩
    by_cases hs1 : 1 ≤ s
    · exact (hd₁.2.2.2.2.2.1 t s hs1).trans (hd₂.2.2.2.2.2.1 t s hs1).symm
    · by_cases hs2 : s ≤ -1
      · exact (hd₁.2.2.2.2.2.2.1 t s hs2).trans (hd₂.2.2.2.2.2.2.1 t s hs2).symm
      · have habs : |s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        exact (hd₁.2.2.2.2.2.2.2 t s habs).2.2.trans (hd₂.2.2.2.2.2.2.2 t s habs).2.2.symm
  have hmap : d₁.glued.stage.map = d₂.glued.stage.map := by
    cases hm₁ : d₁.glued.stage.map; cases hm₂ : d₂.glued.stage.map
    simp only [hm₁, hm₂] at hu
    subst hu; rfl
  exact ⟨hpath, hmap⟩

private theorem constStageTransport_nonempty {A : FloerTube q} {L : ℝ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hd₁ : d₁.IsPregluing A L) (hd₂ : d₂.IsPregluing A L) :
    Nonempty (FloerTransport d₁.glued d₂.glued) := by
  obtain ⟨hpath, hmap⟩ := stage_eq_of_isPregluing hd₁ hd₂
  obtain ⟨U, _, h0U, htr⟩ :=
    HoferLocal.Existence.PathLocal.Basic.proved T p r k δ d₁.glued.R (fun _ => d₁.glued.stage)
      (@continuous_const _ _ _ (FloerStage.standard T p r k δ d₁.glued.R) _) 0
  exact htr 0 h0U 0 h0U d₁.glued d₂.glued rfl rfl hpath.symm hmap.symm

private theorem preglueTubeCondition_mono {A : FloerTube q} {L₁ L₂ : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A L₁) (hle : L₁ ≤ L₂) :
    PreglueTubeCondition m₁ m₂ A L₂ := by
  rcases htube with ⟨rA, hrA, hdom, hcond⟩
  exact ⟨rA, hrA, hdom, fun L y hL hy => hcond L y (hle.trans hL) hy⟩

/-- Main target theorem for `XT3_FA2_HOFER_GLUE_INDEP_NECK`:
neck-length invariance of Floer–Hofer gluing orientations at fixed `(A, C₁, C₂, I)`. -/
theorem proved : FloerGluingNeckIndep := by
  intro hUnique hPreglue hLinear h T p q r k δ m₁ m₂ hm A C₁ C₂ I
  -- 1. Assemble uniform threshold `L_thresh`
  obtain ⟨L_pre, hL_pre⟩ := hPreglue.1 m₁ m₂ hm A
  obtain ⟨L_lin, hL_lin⟩ := hLinear m₁ m₂ hm A C₁ C₂ I
  obtain ⟨L_tube, htube_base⟩ := exists_preglueTubeCondition m₁ m₂ A
  -- Common compact support radius `R_stab ≥ 0` for all basis vectors of `C₁.L` and `C₂.L`
  have haway1 : ∀ i : Fin C₁.n, ∃ R : ℝ, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L (Pi.single i 1)) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := fun i => by
    obtain ⟨η, hη, R, hR⟩ := C₁.away (Pi.single i 1)
    exact ⟨R, η, hη, hR⟩
  have haway2 : ∀ j : Fin C₂.n, ∃ R : ℝ, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L (Pi.single j 1)) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := fun j => by
    obtain ⟨η, hη, R, hR⟩ := C₂.away (Pi.single j 1)
    exact ⟨R, η, hη, hR⟩
  choose R1 η1 hη1_rel hη1_supp using haway1
  choose R2 η2 hη2_rel hη2_supp using haway2
  let f1 : Fin (C₁.n + 1) → ℝ := Fin.lastCases (motive := fun _ => ℝ) (0 : ℝ) R1
  let f2 : Fin (C₂.n + 1) → ℝ := Fin.lastCases (motive := fun _ => ℝ) (0 : ℝ) R2
  let R_stab : ℝ := max (Finset.univ.sup' (by simp : (Finset.univ : Finset (Fin (C₁.n + 1))).Nonempty) f1)
    (Finset.univ.sup' (by simp : (Finset.univ : Finset (Fin (C₂.n + 1))).Nonempty) f2)
  have hR_nn : 0 ≤ R_stab := by
    refine le_trans ?_ (le_max_left _ _)
    have h := Finset.le_sup' f1 (Finset.mem_univ (Fin.last C₁.n))
    simpa [f1, Fin.lastCases_last] using h
  have hR1_le : ∀ i : Fin C₁.n, R1 i ≤ R_stab := fun i => by
    have h : f1 i.castSucc ≤ R_stab :=
      (Finset.le_sup' f1 (Finset.mem_univ i.castSucc)).trans (le_max_left _ _)
    simpa [f1, Fin.lastCases_castSucc] using h
  have hR2_le : ∀ j : Fin C₂.n, R2 j ≤ R_stab := fun j => by
    have h : f2 j.castSucc ≤ R_stab :=
      (Finset.le_sup' f2 (Finset.mem_univ j.castSucc)).trans (le_max_right _ _)
    simpa [f2, Fin.lastCases_castSucc] using h
  have hR₁ : ∀ i : Fin C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L (Pi.single i 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0 :=
    fun i => ⟨η1 i, hη1_rel i, fun y hy => hη1_supp i y ((hR1_le i).trans hy)⟩
  have hR₂ : ∀ j : Fin C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L (Pi.single j 1)) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0 :=
    fun j => ⟨η2 j, hη2_rel j, fun y hy => hη2_supp j y ((hR2_le j).trans hy)⟩
  let L_thresh : ℝ := max (max L_pre L_lin) (max L_tube (max (max (m₁.R : ℝ) (m₂.R : ℝ)) R_stab + 5))
  refine ⟨L_thresh, ?_⟩
  -- 2. Canonical section `(d₀, S₀, κ₀, Φ₀)` over `Set.Ici L_thresh`
  have hcanon_ex : ∀ L : Set.Ici L_thresh,
      ∃ (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
        (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₀.glued.op S₀.L₃)
        (Φ₀ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₀.glued.orientation),
        d₀.IsPregluing A L.1 ∧ d₀.L2Sub = ⊤ ∧ S₀.Matches C₁ C₂ I ∧ S₀.Glued κ₀ ∧
        FloerGluingFormula d₀ S₀ κ₀ Φ₀ := by
    intro L
    have hLp : L_pre ≤ L.1 := ((le_max_left _ _).trans (le_max_left _ _)).trans L.2
    have hLl : L_lin ≤ L.1 := ((le_max_right _ _).trans (le_max_left _ _)).trans L.2
    obtain ⟨d₀, hd₀, hL2₀⟩ := hL_pre L.1 hLp
    obtain ⟨S₀, κ₀, hSm₀, hGl₀⟩ := hL_lin L.1 d₀ hd₀ hL2₀ hLl
    obtain ⟨Φ₀, hF₀, _⟩ := hUnique d₀ S₀ κ₀
    exact ⟨d₀, S₀, κ₀, Φ₀, hd₀, hL2₀, hSm₀, hGl₀, hF₀⟩
  choose d₀ S₀ κ₀ Φ₀ hd₀ hL2₀ hSm₀ hGl₀ hF₀ using hcanon_ex
  -- 3. Equivalence relation `ConnectedCompat` on `Set.Ici L_thresh`
  let ConnectedCompat : Set.Ici L_thresh → Set.Ici L_thresh → Prop := fun a b =>
    ∃ t : FloerTransport (d₀ a).glued (d₀ b).glued, (Φ₀ a).trans (t.orientation h) = Φ₀ b
  have hCC_refl : ∀ a, ConnectedCompat a a := fun a => by
    obtain ⟨t⟩ := constStageTransport_nonempty (hd₀ a) (hd₀ a)
    exact ⟨t, Diagram.proved hUnique h m₁ m₂ A a.1 C₁ C₂ I (d₀ a) (d₀ a) (S₀ a) (S₀ a)
      (κ₀ a) (κ₀ a) (Φ₀ a) (Φ₀ a) (hd₀ a) (hSm₀ a) (hGl₀ a) (hF₀ a)
      (hd₀ a) (hSm₀ a) (hGl₀ a) (hF₀ a) t⟩
  have hCC_symm : ∀ {a b}, ConnectedCompat a b → ConnectedCompat b a := by
    rintro a b ⟨t, ht⟩
    refine ⟨transportRev t, ?_⟩
    rw [rev_orientation h t, ← ht]
    ext x; simp
  have hCC_trans : ∀ {a b c}, ConnectedCompat a b → ConnectedCompat b c → ConnectedCompat a c := by
    rintro a b c ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨transportConcat t₁ t₂, ?_⟩
    rw [concat_orientation h t₁ t₂]
    apply LinearEquiv.ext; intro x
    simp only [LinearEquiv.trans_apply]
    change (t₂.orientation h) ((Φ₀ a ≪≫ₗ t₁.orientation h) x) = Φ₀ c x
    rw [ht₁]; exact DFunLike.congr_fun ht₂ x
  -- 4. Local openness of `ConnectedCompat` around every `a : Set.Ici L_thresh`
  have hCC_local : ∀ a : Set.Ici L_thresh, ∀ᶠ b : Set.Ici L_thresh in 𝓝 a, ConnectedCompat a b := by
    intro a
    -- Restrict to compact interval `[L_thresh, a.1 + 1]`
    have ha2 : L_thresh ≤ a.1 := a.2
    let Lmax : ℝ := a.1 + 1
    have hLmin_le_Lmax : L_thresh ≤ Lmax := by dsimp only [Lmax]; linarith
    have htube_loc : PreglueTubeCondition m₁ m₂ A L_thresh :=
      preglueTubeCondition_mono htube_base ((le_max_left _ _).trans (le_max_right _ _))
    let incl : Set.Icc L_thresh Lmax → Set.Ici L_thresh := fun x => ⟨x.1, x.2.1⟩
    let d_loc : Set.Icc L_thresh Lmax → FloerGluingDiagram m₁ m₂ := fun x => d₀ (incl x)
    have hd_loc : ∀ x, (d_loc x).IsPregluing A x.1 := fun x => hd₀ (incl x)
    let a_loc : Set.Icc L_thresh Lmax := ⟨a.1, a.2, by dsimp only [Lmax]; linarith⟩
    letI : TopologicalSpace (FloerParameterFiber T p r k δ) := FloerOperatorTopology T p r k δ
    obtain ⟨V, hVopen, hx₀V, ⟨g⟩⟩ :=
      FloerLinearization.Continuity.Trivialization.proved T p r k δ (preglueStage d_loc hd_loc a_loc).includeData
    have hLmin_loc : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ L_thresh := by
      have h1 : max (m₁.R : ℝ) (m₂.R : ℝ) + 5 ≤ L_thresh :=
        ((add_le_add_right (le_max_left _ _) 5).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    have hstage_cont : @Continuous (Set.Icc L_thresh Lmax)
        (FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax)) inferInstance
        (FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)) (preglueStage d_loc hd_loc) :=
      continuous_preglueStage hm hLmin_loc htube_loc d_loc hd_loc
    have hfib_cont : Continuous (fun x : Set.Icc L_thresh Lmax => (preglueStage d_loc hd_loc x).includeData) := by
      letI := FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)
      exact FloerStage.continuous_includeData.comp hstage_cont
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 (hVopen.preimage hfib_cont) a_loc hx₀V
    set ρ' : ℝ := min (ρ / 2) (1 / 2)
    have hρ'_pos : 0 < ρ' := lt_min (by positivity) (by norm_num)
    let Lmin' : ℝ := max L_thresh (a.1 - ρ')
    let Lmax' : ℝ := a.1 + ρ'
    have htube' : PreglueTubeCondition m₁ m₂ A Lmin' :=
      preglueTubeCondition_mono htube_loc (le_max_left _ _)
    have hLmin'_stab : R_stab + 4 ≤ Lmin' := by
      refine le_trans ?_ (le_max_left _ _)
      have h1 : R_stab + 5 ≤ L_thresh :=
        ((add_le_add_right (le_max_right _ _) 5).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    let incl' : Set.Icc Lmin' Lmax' → Set.Ici L_thresh := fun x => ⟨x.1, (le_max_left _ _).trans x.2.1⟩
    let d' : Set.Icc Lmin' Lmax' → FloerGluingDiagram m₁ m₂ := fun x => d₀ (incl' x)
    have hd' : ∀ x, (d' x).IsPregluing A x.1 := fun x => hd₀ (incl' x)
    let a' : Set.Icc Lmin' Lmax' := ⟨a.1, max_le a.2 (by linarith), by dsimp only [Lmax']; linarith⟩
    have hγV' : ∀ x : Set.Icc Lmin' Lmax', (preglueStage d' hd' x).includeData ∈ V := fun x => by
      have hx_mem : x.1 ∈ Set.Icc L_thresh Lmax :=
        ⟨(le_max_left _ _).trans x.2.1, x.2.2.trans (by dsimp only [Lmax', Lmax]; linarith [min_le_right (ρ / 2) (1 / 2)])⟩
      have hdist : dist (⟨x.1, hx_mem⟩ : Set.Icc L_thresh Lmax) a_loc < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hlo : a.1 - ρ' ≤ x.1 := (le_max_right _ _).trans x.2.1
        have hhi : x.1 ≤ a.1 + ρ' := x.2.2
        have habs : |x.1 - a.1| ≤ ρ' := abs_le.2 ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt habs (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos))
      have hin := hρ_sub hdist
      -- `(preglueStage d' hd' x).includeData = (preglueStage d_loc hd_loc ⟨x.1, hx_mem⟩).includeData`
      have heq : (preglueStage d' hd' x).includeData =
          (preglueStage d_loc hd_loc ⟨x.1, hx_mem⟩).includeData := rfl
      rwa [heq]
    have hx₀_eq : (preglueStage d' hd' a').includeData = (preglueStage d_loc hd_loc a_loc).includeData := rfl
    have hLmin'_rad : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin' :=
      hLmin_loc.trans (le_max_left _ _)
    have hev_loc := local_neck_compat hm hLmin'_rad htube' C₁ C₂ I R_stab hR_nn hR₁ hR₂ hLmin'_stab h
      d' hd' (fun x => hL2₀ (incl' x)) (fun x => S₀ (incl' x)) (fun x => hSm₀ (incl' x))
      (fun x => κ₀ (incl' x)) (fun x => hGl₀ (incl' x)) (fun x => Φ₀ (incl' x)) (fun x => hF₀ (incl' x))
      a' hVopen (hx₀_eq.symm ▸ hx₀V) (hx₀_eq.symm ▸ g) hγV'
    obtain ⟨δ_loc, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.1 hev_loc
    filter_upwards [Metric.ball_mem_nhds a (lt_min hδ_pos hρ'_pos)] with b hb
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hb
    have hb_mem : b.1 ∈ Set.Icc Lmin' Lmax' := by
      have hab := abs_lt.1 (lt_of_lt_of_le hb (min_le_right _ _))
      dsimp only [Lmin', Lmax']
      exact ⟨max_le b.2 (by linarith), by linarith⟩
    have hb_dist : dist (⟨b.1, hb_mem⟩ : Set.Icc Lmin' Lmax') a' < δ_loc := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact lt_of_lt_of_le hb (min_le_left _ _)
    exact hδ_sub hb_dist
  -- 5. Connectedness of `Set.Ici L_thresh` implies `∀ a b, ConnectedCompat a b`
  have hCC_all : ∀ a b : Set.Ici L_thresh, ConnectedCompat a b := by
    intro a b
    let U_yes : Set (Set.Ici L_thresh) := {x | ConnectedCompat a x}
    have hU_open : IsOpen U_yes := isOpen_iff_eventually.2 fun x hx => by
      filter_upwards [hCC_local x] with y hy
      exact hCC_trans hx hy
    have hU_closed : IsClosed U_yes := isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun x hx => by
      filter_upwards [hCC_local x] with y hy
      intro hay
      exact hx (hCC_trans hay (hCC_symm hy)))
    haveI : PreconnectedSpace (Set.Ici L_thresh) := Subtype.preconnectedSpace isPreconnected_Ici
    have hU_univ : U_yes = Set.univ :=
      IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨a, hCC_refl a⟩
    have hb_mem : b ∈ U_yes := hU_univ.symm ▸ Set.mem_univ b
    exact hb_mem
  -- 6. Deduce `FloerGluingCompat` for any `(d₁, S₁, κ₁, Φ₁)` and `(d₂, S₂, κ₂, Φ₂)` above `L_thresh`
  intro L₁ L₂ d₁ d₂ S₁ S₂ κ₁ κ₂ Φ₁ Φ₂ hd₁ _ hL₁ hSm₁ hGl₁ hF₁ hd₂ _ hL₂ hSm₂ hGl₂ hF₂ t
  let a₁ : Set.Ici L_thresh := ⟨L₁, hL₁⟩
  let a₂ : Set.Ici L_thresh := ⟨L₂, hL₂⟩
  obtain ⟨t₁⟩ := constStageTransport_nonempty hd₁ (hd₀ a₁)
  obtain ⟨t₂⟩ := constStageTransport_nonempty (hd₀ a₂) hd₂
  obtain ⟨t₁₂, ht₁₂⟩ := hCC_all a₁ a₂
  have h1 : Φ₁.trans (t₁.orientation h) = Φ₀ a₁ :=
    Diagram.proved hUnique h m₁ m₂ A L₁ C₁ C₂ I d₁ (d₀ a₁) S₁ (S₀ a₁) κ₁ (κ₀ a₁) Φ₁ (Φ₀ a₁)
      hd₁ hSm₁ hGl₁ hF₁ (hd₀ a₁) (hSm₀ a₁) (hGl₀ a₁) (hF₀ a₁) t₁
  have h2 : (Φ₀ a₂).trans (t₂.orientation h) = Φ₂ :=
    Diagram.proved hUnique h m₁ m₂ A L₂ C₁ C₂ I (d₀ a₂) d₂ (S₀ a₂) S₂ (κ₀ a₂) κ₂ (Φ₀ a₂) Φ₂
      (hd₀ a₂) (hSm₀ a₂) (hGl₀ a₂) (hF₀ a₂) hd₂ hSm₂ hGl₂ hF₂ t₂
  let t_tot : FloerTransport d₁.glued d₂.glued :=
    transportConcat t₁ (transportConcat t₁₂ t₂)
  have ht_tot : Φ₁.trans (t_tot.orientation h) = Φ₂ := by
    rw [concat_orientation h t₁ (transportConcat t₁₂ t₂), concat_orientation h t₁₂ t₂]
    apply LinearEquiv.ext; intro x
    simp only [LinearEquiv.trans_apply]
    change (t₂.orientation h) ((t₁₂.orientation h) ((Φ₁ ≪≫ₗ t₁.orientation h) x)) = Φ₂ x
    rw [h1]
    change (t₂.orientation h) ((Φ₀ a₁ ≪≫ₗ t₁₂.orientation h) x) = Φ₂ x
    rw [ht₁₂]
    exact DFunLike.congr_fun h2 x
  have ht_eq : t.orientation h = t_tot.orientation h :=
    HoferLocal.PathIndependence.proved h T p r k δ d₁.glued d₂.glued t t_tot
  rw [ht_eq]
  exact ht_tot

end GlobalConnectedness

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end