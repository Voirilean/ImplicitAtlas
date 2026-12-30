import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.LinearAlgebra
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckCutStages
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.OperatorLocality
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.SectionTransfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-!
# `q`-factored tube deformation family `QFactoredDeformFamily`

For `L ≥ max (neckDeformMinL P) ((max m₁.R m₂.R : ℝ) + 2)` such that
`neckDeformStage P L hL τ ∈ S_q.Uq` for all `τ ∈ unitInterval`, builds a
`FloerTubeDeformFamily m₁ m₂ A₁ A₂ L` whose fibre transports `σs τ`, `σt τ` factor through
the single fixed constant-orbit trivialization `S_q.g`:
- `σs τ y = (S_q.g.srcTransport x_q(0) y)⁻¹ ∘ (S_q.g.srcTransport x_q(τ) y)` (`= id` on `|y 1| ≥ 1`),
- `σt τ y = (S_q.g.tgtTransport x_q(0) y)⁻¹ ∘ (S_q.g.tgtTransport x_q(τ) y)` (`= id` on `|y 1| ≥ 1`),
and proves the exact operator-difference factorization:
```
P τ - P 0 = embedY ∘ (S_q.g.pull S_q.D (x_q τ) - S_q.g.pull S_q.D (x_q 0)) ∘ restrictW
```
giving both fixed-`L` norm continuity of `τ ↦ P τ` and exact `e^{± δ L}` cancellation under
the pullback gluing norms in `SplitNormAndRightInv.lean`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
  (exists_iso source_controlled target_controlled)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
  (mkTrivOpData mkVertexInTriv localEdgeFamily includeData_eq_of_path_map)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff

section NeckCutoffs

/-- Smooth bump equal to `1` on `|s| ≤ 9/8` and `0` on `|s| ≥ 5/4`. -/
def neckCut98 (s : ℝ) : ℝ :=
  (1 - stepCutoff (9 / 8) (5 / 4) s) * (1 - stepCutoff (9 / 8) (5 / 4) (-s))

/-- Smooth bump equal to `1` on `|s| ≤ 17/16` and `0` on `|s| ≥ 9/8`. -/
def neckCut17 (s : ℝ) : ℝ :=
  (1 - stepCutoff (17 / 16) (9 / 8) s) * (1 - stepCutoff (17 / 16) (9 / 8) (-s))

theorem neckCut98_contDiff : ContDiff ℝ ∞ neckCut98 :=
  (contDiff_const.sub (stepCutoff_contDiff _ _)).mul
    (contDiff_const.sub ((stepCutoff_contDiff _ _).comp contDiff_neg))

theorem neckCut17_contDiff : ContDiff ℝ ∞ neckCut17 :=
  (contDiff_const.sub (stepCutoff_contDiff _ _)).mul
    (contDiff_const.sub ((stepCutoff_contDiff _ _).comp contDiff_neg))

theorem neckCut98_eq_one {s : ℝ} (hs : |s| ≤ 9 / 8) : neckCut98 s = 1 := by
  unfold neckCut98
  rw [stepCutoff_eq_zero (by norm_num) (abs_le.1 hs).2,
    stepCutoff_eq_zero (by norm_num) (by linarith [(abs_le.1 hs).1])]
  norm_num

theorem neckCut98_eq_zero {s : ℝ} (hs : 5 / 4 ≤ |s|) : neckCut98 s = 0 := by
  unfold neckCut98
  rcases le_abs.1 hs with h1 | h2
  · rw [stepCutoff_eq_one (by norm_num) h1]; ring
  · rw [stepCutoff_eq_one (by norm_num) h2]; ring

theorem neckCut17_eq_one {s : ℝ} (hs : |s| ≤ 17 / 16) : neckCut17 s = 1 := by
  unfold neckCut17
  rw [stepCutoff_eq_zero (by norm_num) (abs_le.1 hs).2,
    stepCutoff_eq_zero (by norm_num) (by linarith [(abs_le.1 hs).1])]
  norm_num

theorem neckCut17_eq_zero {s : ℝ} (hs : 9 / 8 ≤ |s|) : neckCut17 s = 0 := by
  unfold neckCut17
  rcases le_abs.1 hs with h1 | h2
  · rw [stepCutoff_eq_one (by norm_num) h1]; ring
  · rw [stepCutoff_eq_one (by norm_num) h2]; ring

end NeckCutoffs

section QFactoredConstruction

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Construct a pregluing diagram `d` with `d.IsPregluing A L`, `d.L2Sub = ⊤`, and explicit
identifications of `d.glued.stage.path` and `d.glued.stage.map`. -/
theorem mkPreglueDiagramAnal
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q)
    (Q : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : Q.L₀ ≤ L) :
    let hL₁ : (m₁.R : ℝ) + 1 ≤ L := by
      have h1 := (le_max_left _ _).trans hL
      have h2 := le_max_left (m₁.R : ℝ) (m₂.R : ℝ)
      linarith
    let hL₂ : (m₂.R : ℝ) + 1 ≤ L := by
      have h1 := (le_max_left _ _).trans hL
      have h2 := le_max_right (m₁.R : ℝ) (m₂.R : ℝ)
      linarith
    ∃ d : FloerGluingDiagram m₁ m₂,
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧
      d.glued.stage.path = gluedPath m₁ m₂ hm L hL₁ hL₂ ∧
      d.glued.stage.map = preglueMap Q L hL := by
  have hL₁ : (m₁.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans hL
    have h2 := le_max_left (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hL₂ : (m₂.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans hL
    have h2 := le_max_right (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hL0 : 0 ≤ L := by linarith
  let Rglued : ℕ := Nat.ceil L + max m₁.R m₂.R
  have hR₁ : L + (m₁.R : ℝ) ≤ (Rglued : ℝ) := by
    dsimp [Rglued]; push_cast
    linarith [Nat.le_ceil L, le_max_left (m₁.R : ℝ) (m₂.R : ℝ)]
  have hR₂ : L + (m₂.R : ℝ) ≤ (Rglued : ℝ) := by
    dsimp [Rglued]; push_cast
    linarith [Nat.le_ceil L, le_max_right (m₁.R : ℝ) (m₂.R : ℝ)]
  let stageGlued : FloerStage T p r k δ Rglued :=
    { path := gluedPath m₁ m₂ hm L hL₁ hL₂
      small := gluedPath_admissible m₁ m₂ hm L hL₁ hL₂
      map := preglueMap Q L hL
      weighted := preglueMap_weighted Q hL
      left := gluedPath_left m₁ m₂ hm L hL₁ hL₂ Rglued hR₂
      right := gluedPath_right m₁ m₂ hm L hL₁ hL₂ Rglued hR₁ }
  obtain ⟨glued, hpath_eq, hmap_eq⟩ := exists_modelledDatum stageGlued
  have hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s →
      glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L) := fun t s hs => by
    rw [hmap_eq]; exact preglueMap_pos Q hL t s hs
  have hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 →
      glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L) := fun t s hs => by
    rw [hmap_eq]; exact preglueMap_neg Q hL t s hs
  let d : FloerGluingDiagram m₁ m₂ :=
    { glued := glued
      legal := hm
      gluedClass := by rw [hmap_eq]; exact preglueMap_class Q hL
      L2Sub := ⊤
      inner := l2Inner glued
      inner_symm := l2Inner_symm glued
      inner_nonneg := l2Inner_nonneg glued
      inner_pos := l2Inner_pos glued
      inner_l2 := l2Inner_l2 glued
      shift := preglueShift L
      preglue := preglueLinear m₁ m₂ glued L hL0 hmap_pos hmap_neg
      range_preglue_le := le_top
      preglue_rep := preglueLinear_rep m₁ m₂ glued L hL0 hmap_pos hmap_neg }
  refine ⟨d, ?_, rfl, hpath_eq, hmap_eq⟩
  refine ⟨rfl, hL₁, hL₂, ?_, ?_, hmap_pos, hmap_neg, ?_⟩
  · intro s hs; change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]; exact gluedPath_nonneg m₁ m₂ hm L hL₁ hL₂ s hs
  · intro s hs; change glued.stage.path.H s = _ ∧ glued.stage.path.J s = _
    rw [hpath_eq]; exact gluedPath_nonpos m₁ m₂ hm L hL₁ hL₂ s hs
  · intro t s hs; change _ ∧ _ ∧ glued.stage.map.u (t, s) = _
    rw [hmap_eq]; exact preglueMap_neck Q hL t s hs

/-- On `1 ≤ |s|`, `neckDeformStage P L hL τ` is independent of `τ` (equals its `τ = 0` value). -/
theorem neckDeformStage_outside_eq_zero {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : neckDeformMinL P ≤ L)
    (τ : unitInterval) (t : FloerTime) {s : ℝ} (hs : 1 ≤ |s|) :
    (neckDeformStage P L hL τ).map.u (t, s) = (neckDeformStage P L hL 0).map.u (t, s) := by
  by_cases h2 : 2 ≤ |s|
  · dsimp only [neckDeformStage, mkNeckStage]
    rw [mkNeckMap_eq_loop A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom _ t h2,
      mkNeckMap_eq_loop A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom _ t h2]
  · push_neg at h2
    obtain ⟨r, rfl⟩ := Quotient.exists_rep t
    have hP := neckDeformMinL_ge_P P hL
    have heq12 : (preglueMap P.P₂ L (P.le_P₂ hP)).u ((r : FloerTime), s) =
        (preglueMap P.P₁ L (P.le_P₁ hP)).u ((r : FloerTime), s) := by
      rcases le_abs.1 hs with hge1 | hle1
      · rw [preglueMap_pos P.P₂ (P.le_P₂ hP) _ _ hge1, preglueMap_pos P.P₁ (P.le_P₁ hP) _ _ hge1]
      · rw [preglueMap_neg P.P₂ (P.le_P₂ hP) _ _ (by linarith),
          preglueMap_neg P.P₁ (P.le_P₁ hP) _ _ (by linarith)]
    have hraw_eq : rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s] =
        rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] := by
      have hr1 : rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] =
          A₁.log (r : FloerTime) ((preglueMap P.P₁ L (P.le_P₁ hP)).u ((r : FloerTime), s)) := by
        have heq := preglueMapFun_eq_neck P.P₁ (P.le_P₁ hP) (r : FloerTime) h2
        have hdom := P.P₁.hρ_dom (r : FloerTime) _ ((preglue_neck_log_mem P.P₁ (P.le_P₁ hP) (r : FloerTime) h2).2.2.trans
          (by linarith [P.P₁.hρ_pos]))
        change floerStep s • A₁.log (r : FloerTime) (m₁.stage.map.u ((r : FloerTime), -(L - s))) +
            (1 - floerStep s) • A₁.log (r : FloerTime) (m₂.stage.map.u ((r : FloerTime), s + L)) =
          A₁.log (r : FloerTime) (preglueMapFun L ((r : FloerTime), s))
        rw [neg_sub, heq, (A₁.log_exp (r : FloerTime) _ hdom).2]
      have hr2 : rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s] =
          A₁.log (r : FloerTime) ((preglueMap P.P₂ L (P.le_P₂ hP)).u ((r : FloerTime), s)) := by
        have heq := preglueMapFun_eq_neck P.P₂ (P.le_P₂ hP) (r : FloerTime) h2
        change A₁.log (r : FloerTime) (A₂.exp (r : FloerTime)
          (floerStep s • A₂.log (r : FloerTime) (m₁.stage.map.u ((r : FloerTime), -(L - s))) +
            (1 - floerStep s) • A₂.log (r : FloerTime) (m₂.stage.map.u ((r : FloerTime), s + L)))) =
          A₁.log (r : FloerTime) (preglueMapFun L ((r : FloerTime), s))
        rw [neg_sub, heq]
      rw [hr1, hr2, heq12]
    change A₁.exp (r : FloerTime) (neckBump s •
      ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] +
        (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s])) =
      A₁.exp (r : FloerTime) (neckBump s •
      ((1 - ((0 : unitInterval) : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] +
        ((0 : unitInterval) : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s]))
    rw [hraw_eq]
    congr 2
    ext j; simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- Helper: `floerFibreCoord x₁ x₂ u(y) u(y) id` is continuous on `{u(y) ∈ source x₁ ∩ source x₂}`. -/
private theorem floerFibreCoord_id_continuousOn
    {u : FloerCylinderMap T p r} (x₁ x₂ : T.M) :
    ContinuousOn
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint u z.2) (floerPoint u z.2)
          (ContinuousLinearEquiv.refl ℝ T.E : T.E →L[ℝ] T.E))
      {z | floerPoint u z.2 ∈ (extChartAt T.I x₁).source ∧
        floerPoint u z.2 ∈ (extChartAt T.I x₂).source} := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint u z.2 ∈ (extChartAt T.I x₁).source ∧ floerPoint u z.2 ∈ (extChartAt T.I x₂).source}
  have hu_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint u z.2) :=
    (Tube.outward_cont u true).comp continuous_snd
  let g_trans : T.E → T.E := (extChartAt T.I x₂) ∘ (extChartAt T.I x₁).symm
  let U_trans : Set T.E := (extChartAt T.I x₁).target ∩ (extChartAt T.I x₁).symm ⁻¹' (extChartAt T.I x₂).source
  have hU_open : IsOpen U_trans :=
    (continuousOn_extChartAt_symm (I := T.I) x₁).isOpen_inter_preimage
      (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₂)
  have hg_sm : ContDiffOn ℝ ∞ g_trans U_trans := by
    have h1 : ContMDiffOn 𝓘(ℝ, T.E) T.I ∞ (extChartAt T.I x₁).symm U_trans :=
      (contMDiffOn_extChartAt_symm (I := T.I) (x := x₁)).mono fun _ hz => hz.1
    have h2 : ContMDiffOn 𝓘(ℝ, T.E) 𝓘(ℝ, T.E) ∞ g_trans U_trans :=
      (contMDiffOn_extChartAt (I := T.I) (x := x₂)).comp h1 fun _ hz => by
        simpa [extChartAt_source] using hz.2
    have h3 := (contMDiffOn_iff.1 h2).2 0 0
    simpa [extChartAt_model_space_eq_id] using h3
  have hfd_cont : ContinuousOn (fderiv ℝ g_trans) U_trans :=
    (hg_sm.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hmap_cont : ContinuousOn (fun z : unitInterval × PlaneCoord => extChartAt T.I x₁ (floerPoint u z.2)) S :=
    (continuousOn_extChartAt (I := T.I) x₁).comp hu_cont.continuousOn fun _ hz => hz.1
  have hcomp_cont : ContinuousOn (fun z : unitInterval × PlaneCoord =>
      fderiv ℝ g_trans (extChartAt T.I x₁ (floerPoint u z.2))) S :=
    hfd_cont.comp hmap_cont fun z hz =>
      ⟨(extChartAt T.I x₁).map_source hz.1, by
        show (extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2)) ∈ (extChartAt T.I x₂).source
        rw [(extChartAt T.I x₁).left_inv hz.1]; exact hz.2⟩
  refine hcomp_cont.congr fun z hz => ?_
  have hda : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2)) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (x := x₁) (n := ∞)).mdifferentiableOn
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) _
      ((extChartAt T.I x₁).map_source hz.1)).mdifferentiableAt
      ((isOpen_extChartAt_target x₁).mem_nhds ((extChartAt T.I x₁).map_source hz.1))
  have hdb : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂) (floerPoint u z.2) :=
    ((contMDiffOn_extChartAt (I := T.I) (x := x₂) (n := ∞)).mdifferentiableOn
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) _
      (by simpa [extChartAt_source] using hz.2)).mdifferentiableAt
      ((chartAt T.B x₂).open_source.mem_nhds (by simpa [extChartAt_source] using hz.2))
  have hchain : mfderiv 𝓘(ℝ, T.E) 𝓘(ℝ, T.E) g_trans (extChartAt T.I x₁ (floerPoint u z.2)) =
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂) (floerPoint u z.2)).comp
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2))) := by
    have hdb' : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂)
        ((extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2))) := by
      rwa [(extChartAt T.I x₁).left_inv hz.1]
    have h := mfderiv_comp (extChartAt T.I x₁ (floerPoint u z.2)) hdb' hda
    rwa [(extChartAt T.I x₁).left_inv hz.1] at h
  symm
  rw [← mfderiv_eq_fderiv, hchain]
  ext v; simp [floerFibreCoord]; rfl

private theorem src_rel_cast {x₁ x₂ : FloerOperatorDatum}
    (hx : x₁ = x₂) (ht₁ : x₁.raw.target = T) (ht₂ : x₂.raw.target = T)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x₁ W) (w : W) (ξ : PlaneCoord → T.E)
    (hξ : ms.rel w (fun y => ht₁.symm ▸ ξ y)) : (hx ▸ ms).rel w (fun y => ht₂.symm ▸ ξ y) := by
  subst hx; exact hξ

private theorem tgt_rel_cast {x₁ x₂ : FloerOperatorDatum}
    (hx : x₁ = x₂) (ht₁ : x₁.raw.target = T) (ht₂ : x₂.raw.target = T)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x₁ Y) (y : Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : mt.rel y (fun z => ht₁.symm ▸ η z)) : (hx ▸ mt).rel y (fun z => ht₂.symm ▸ η z) := by
  subst hx; exact hη

/-- Bundled `q`-factored tube deformation family with exact operator-difference factorization. -/
structure QFactoredDeformFamily
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (L : ℝ) (hL : neckDeformMinL P ≤ L)
    (hUq : ∀ τ : unitInterval, (neckDeformStage P L hL τ).includeData ∈ S_q.Uq) : Type 1 where
  F₀ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L
  d₁_path : F₀.d₁.glued.stage.path = (deformStage P hm L (neckDeformMinL_ge_P P hL) 0).path
  d₁_map : F₀.d₁.glued.stage.map = (deformStage P hm L (neckDeformMinL_ge_P P hL) 0).map
  d₂_path : F₀.d₂.glued.stage.path = (deformStage P hm L (neckDeformMinL_ge_P P hL) 1).path
  d₂_map : F₀.d₂.glued.stage.map = (deformStage P hm L (neckDeformMinL_ge_P P hL) 1).map
  restrictW : F₀.transport.W →L[ℝ] S_q.g.W
  embedY : S_q.g.Y →L[ℝ] F₀.transport.Y
  restrictW_rep : ∀ (w : F₀.transport.W) (ξ : PlaneCoord → T.E),
    F₀.d₁.glued.src.rel (F₀.transport.entry.symm w) ξ →
    S_q.g.toTrivialization.srcRef.rel (restrictW w)
      (fun y => (S_q.g.toTrivialization.srcTransport ⟨(neckDeformStage P L hL 0).includeData, hUq 0⟩ y).symm
        (neckCut98 (y 1) • ξ y))
  embedY_rep : ∀ (z : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    S_q.g.toTrivialization.tgtRef.rel z η →
    F₀.d₁.glued.tgt.rel (F₀.transport.exit.symm (embedY z))
      (fun y => neckCut17 (y 1) •
        (S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL 0).includeData, hUq 0⟩ y).toContinuousLinearMap.comp (η y))
  op_diff_factor : ∀ τ : unitInterval,
    (F₀.transport.path τ).1 - (F₀.transport.path 0).1 =
      embedY.comp ((S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL τ).includeData, hUq τ⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL 0).includeData, hUq 0⟩).comp restrictW)
  entry_symm_rep : ∀ (w : F₀.transport.W) (ξ : PlaneCoord → T.E),
    F₀.d₁.glued.src.rel (F₀.transport.entry.symm w) ξ →
    F₀.d₂.glued.src.rel (F₀.transport.entry'.symm w)
      (fun y => (S_q.g.toTrivialization.srcTransport ⟨(neckDeformStage P L hL 1).includeData, hUq 1⟩ y)
        ((S_q.g.toTrivialization.srcTransport ⟨(neckDeformStage P L hL 0).includeData, hUq 0⟩ y).symm (ξ y)))

/-- Helper: transfer `targetSpace` for a compactly-supported form (`η y = 0` on `|y 1| ≥ B`)
between two stages agreeing (`J` and `u`) on `|y 1| < B'`. -/
private theorem targetSpace_transfer_compact_supp {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {B B' : ℝ} (hB : 0 ≤ B) (hBB' : B < B')
    (hJ : ∀ s : ℝ, |s| < B' → s₂.path.J s = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, |y 1| < B' → s₂.map.outward true y = s₁.map.outward true y)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : η ∈ (targetSpace (x := s₁.includeData.1) c₁).sub)
    (hsupp : ∀ y : PlaneCoord, B ≤ |y 1| → η y = 0) :
    η ∈ (targetSpace (x := s₂.includeData.1) c₂).sub := by
  obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
  refine (mem_targetCarrier_iff (x := s₂.includeData.1)).2 ⟨hper, ?_, fun d => ?_⟩
  · filter_upwards [hanti] with y hy v
    by_cases hB' : |y 1| < B'
    · have h1 := hy v
      change η y (planeRot v) = -((s₂.path.J (y 1)).endo (s₂.map.outward true y) (η y v))
      rw [hJ (y 1) hB', hu y hB']; exact h1
    · have hle : B ≤ |y 1| := le_trans hBB'.le (not_lt.1 hB')
      rw [hsupp y hle]
      change (0 : PlaneCoord →L[ℝ] T.E) (planeRot v) =
        -((s₂.path.J (y 1)).endo (s₂.map.outward true y) ((0 : PlaneCoord →L[ℝ] T.E) v))
      simp only [ContinuousLinearMap.zero_apply, map_zero, neg_zero]
  · exact alongSet_transfer_compact_supp c₁ c₂ (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)
      hB hBB' hu (hcomp d) fun y hy => by show (η y) (planeDir d) = 0; rw [hsupp y hy]; rfl

/-- Helper: transfer `targetSpace` for an exterior-supported form (`η y = 0` on `|y 1| ≤ B`)
between two stages with the same ends `(p, r)` agreeing (`J` and `u`) on `B' < |y 1|`. -/
private theorem targetSpace_transfer_exterior {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {B' B : ℝ} (hB' : 0 ≤ B') (hB'B : B' < B)
    (hJ : ∀ s : ℝ, B' < |s| → s₂.path.J s = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, B' < |y 1| → s₂.map.outward true y = s₁.map.outward true y)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : η ∈ (targetSpace (x := s₁.includeData.1) c₁).sub)
    (hsupp : ∀ y : PlaneCoord, |y 1| ≤ B → η y = 0) :
    η ∈ (targetSpace (x := s₂.includeData.1) c₂).sub := by
  obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
  refine (mem_targetCarrier_iff (x := s₂.includeData.1)).2 ⟨hper, ?_, fun d => ?_⟩
  · filter_upwards [hanti] with y hy v
    by_cases hgt : B' < |y 1|
    · have h1 := hy v
      change η y (planeRot v) = -((s₂.path.J (y 1)).endo (s₂.map.outward true y) (η y v))
      rw [hJ (y 1) hgt, hu y hgt]; exact h1
    · have hle : |y 1| ≤ B := le_trans (not_lt.1 hgt) hB'B.le
      rw [hsupp y hle]
      change (0 : PlaneCoord →L[ℝ] T.E) (planeRot v) =
        -((s₂.path.J (y 1)).endo (s₂.map.outward true y) ((0 : PlaneCoord →L[ℝ] T.E) v))
      simp only [ContinuousLinearMap.zero_apply, map_zero, neg_zero]
  · exact alongSet_transfer_exterior c₁ c₂ (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)
      hB' hB'B hu (hcomp d) fun y hy => by show (η y) (planeDir d) = 0; rw [hsupp y hy]; rfl

/-- Helper: multiplying a form in `targetSpace` by a smooth 1D axial function constant outside `[-R, R]`. -/
private theorem targetSpace_smul_axis_const_ends {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → φ s = cPos) (hneg : ∀ s, s ≤ -R → φ s = cNeg)
    {η : FloerForms x.raw} (hη : η ∈ (targetSpace c).sub) :
    (fun y => φ (y 1) • η y) ∈ (targetSpace c).sub := by
  obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := x)).1 hη
  refine (mem_targetCarrier_iff (x := x)).2 ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hper] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h1, hy]
  · filter_upwards [hanti] with y hy v
    simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · exact alongSet_smul_axis_const_ends c (four_le_pred_order x) (Nat.sub_le _ _) hφ hpos hneg (hcomp d)

/-- Construct `QFactoredDeformFamily` whenever `L ≥ max (neckDeformMinL P) ((max m₁.R m₂.R : ℝ) + 2)`
and `neckDeformStage P L hL τ ∈ S_q.Uq` for all `τ`. -/
theorem exists_qFactoredDeformFamily
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (L : ℝ) (hL : neckDeformMinL P ≤ L) (hL_R : (max m₁.R m₂.R : ℝ) + 2 ≤ L)
    (hUq : ∀ τ : unitInterval, (neckDeformStage P L hL τ).includeData ∈ S_q.Uq) :
    Nonempty (QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL hUq) := by
  have hP : P.L₀ ≤ L := neckDeformMinL_ge_P P hL
  obtain ⟨d₁, hpre₁, hl2₁, hpath₁, hmap₁⟩ := mkPreglueDiagramAnal m₁ m₂ hm A₁ P.P₁ (P.le_P₁ hP)
  obtain ⟨d₂, hpre₂, hl2₂, hpath₂, hmap₂⟩ := mkPreglueDiagramAnal m₁ m₂ hm A₂ P.P₂ (P.le_P₂ hP)
  let Rglued : ℕ := Nat.ceil L + max m₁.R m₂.R
  let γ : unitInterval → FloerStage T p r k δ Rglued := deformStage P hm L hP
  let γq : unitInterval → FloerStage T q q k δ 0 := neckDeformStage P L hL
  let xq : unitInterval → S_q.Uq := fun τ => ⟨(γq τ).includeData, hUq τ⟩
  have h0p : d₁.glued.stage.path = (γ 0).path := hpath₁
  have h0m : d₁.glued.stage.map = (γ 0).map := hmap₁.trans (deformMap_zero P hP).symm
  have h1p : d₂.glued.stage.path = (γ 1).path := hpath₂
  have h1m : d₂.glued.stage.map = (γ 1).map := hmap₂.trans (deformMap_one P hP).symm
  have hpath_const : ∀ τ : unitInterval, (γ τ).path = d₁.glued.stage.path := fun _ => hpath₁.symm
  have hmap_out : ∀ (τ : unitInterval) (θ : FloerTime) (s : ℝ), 1 ≤ |s| →
      (γ τ).map.u (θ, s) = d₁.glued.stage.map.u (θ, s) := fun τ θ s hs => by
    rw [hmap₁]; exact deformMap_outside P hP τ θ hs
  -- Agreement of `γ τ` and `γq τ` on `|s| ≤ 3/2`
  have hL₁ : (m₁.R : ℝ) + 2 ≤ L := by linarith [le_max_left (m₁.R : ℝ) (m₂.R : ℝ)]
  have hL₂ : (m₂.R : ℝ) + 2 ≤ L := by linarith [le_max_right (m₁.R : ℝ) (m₂.R : ℝ)]
  have hHJ_neck : ∀ (τ : unitInterval) (s : ℝ), |s| ≤ 3 / 2 →
      (γ τ).path.H s = (γq τ).path.H s ∧ (γ τ).path.J s = (γq τ).path.J s := fun τ s hs => by
    have hL₁' : (m₁.R : ℝ) + 1 ≤ L := by linarith
    have hL₂' : (m₂.R : ℝ) + 1 ≤ L := by linarith
    by_cases hs0 : 0 ≤ s
    · have h1 := gluedPath_nonneg m₁ m₂ hm L hL₁' hL₂' s hs0
      have h2 := m₁.stage.left (s - L) (by linarith [(abs_le.1 hs).2])
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · have h1 := gluedPath_nonpos m₁ m₂ hm L hL₁' hL₂' s (le_of_not_ge hs0)
      have h2 := m₂.stage.right (s + L) (by linarith [(abs_le.1 hs).1])
      exact ⟨h1.1.trans h2.1, h1.2.trans (h2.2.trans hm.symm)⟩
  have hu_neck : ∀ (τ : unitInterval) (y : PlaneCoord), |y 1| ≤ 3 / 2 →
      (γ τ).map.outward true y = (γq τ).map.outward true y := fun τ y hy =>
    (neckDeformStage_eq_deformMap_on_neck P L hL τ (y 0 : FloerTime) hy).symm
  -- Transports `σs, σt` factored through `S_q.g`
  let σsq : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    S_q.g.toTrivialization.srcTransport (xq τ) y
  let σtq : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    S_q.g.toTrivialization.tgtTransport (xq τ) y
  let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y => (σsq 0 y).symm.trans (σsq τ y)
  let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y => (σtq 0 y).symm.trans (σtq τ y)
  have hσs_zero : ∀ y, σs 0 y = ContinuousLinearEquiv.refl ℝ T.E := fun y => by
    ext v; exact (σsq 0 y).apply_symm_apply v
  have hσt_zero : ∀ y, σt 0 y = ContinuousLinearEquiv.refl ℝ T.E := fun y => by
    ext v; exact (σtq 0 y).apply_symm_apply v
  have hσsq_out : ∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| → σsq τ y = σsq 0 y := fun τ y hy => by
    ext v
    have h1 := S_q.g.srcTransport_eq (xq τ) y v
    have h2 := S_q.g.srcTransport_eq (xq 0) y v
    have hpt : (γq τ).map.outward true y = (γq 0).map.outward true y :=
      neckDeformStage_outside_eq_zero P L hL τ (y 0 : FloerTime) hy
    change σsq τ y v = σsq 0 y v
    have h1' : σsq τ y v = S_q.g.transport.map (S_q.sq.map.outward true y) ((γq τ).map.outward true y) v := h1
    have h2' : σsq 0 y v = S_q.g.transport.map (S_q.sq.map.outward true y) ((γq 0).map.outward true y) v := h2
    rw [h1', h2', hpt]
  have hσtq_out : ∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| → σtq τ y = σtq 0 y := fun τ y hy => by
    ext v
    have h1 := S_q.g.tgtTransport_eq (xq τ) y v
    have h2 := S_q.g.tgtTransport_eq (xq 0) y v
    have hpt : (γq τ).map.outward true y = (γq 0).map.outward true y :=
      neckDeformStage_outside_eq_zero P L hL τ (y 0 : FloerTime) hy
    change σtq τ y v = σtq 0 y v
    have h1' : σtq τ y v = S_q.g.transport.complexMap (S_q.sq.path.J (y 1)) ((γq τ).path.J (y 1))
        (S_q.sq.map.outward true y) ((γq τ).map.outward true y) v := h1
    have h2' : σtq 0 y v = S_q.g.transport.complexMap (S_q.sq.path.J (y 1)) ((γq 0).path.J (y 1))
        (S_q.sq.map.outward true y) ((γq 0).map.outward true y) v := h2
    rw [h1', h2', hpt]; rfl
  have hσs_out : ∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
      σs τ y = ContinuousLinearEquiv.refl ℝ T.E := fun τ y hy => by
    dsimp only [σs]; rw [hσsq_out τ y hy]; exact hσs_zero y
  have hσt_out : ∀ (τ : unitInterval) (y : PlaneCoord), 1 ≤ |y 1| →
      σt τ y = ContinuousLinearEquiv.refl ℝ T.E := fun τ y hy => by
    dsimp only [σt]; rw [hσtq_out τ y hy]; exact hσt_zero y
  -- Fibre continuity of `σs, σt` along `γ` by combining `localEdgeFamily` on `|y 1| < 3/2` and `id` on `|y 1| > 1`
  have hfibre_cont : FloerFibreContinuous (fun τ => (γ τ).map) σs ∧
      FloerFibreContinuous (fun τ => (γ τ).map) σt := by
    obtain ⟨mq0, hmq0p, hmq0m⟩ := exists_modelledDatum (γq 0)
    obtain ⟨mq1, hmq1p, hmq1m⟩ := exists_modelledDatum (γq 1)
    have hmq0V : mq0.stage.includeData ∈ S_q.Uq := by
      rw [← includeData_eq_of_path_map (γq 0) mq0.stage hmq0p.symm hmq0m.symm]; exact hUq 0
    have hmq1V : mq1.stage.includeData ∈ S_q.Uq := by
      rw [← includeData_eq_of_path_map (γq 1) mq1.stage hmq1p.symm hmq1m.symm]; exact hUq 1
    let td := mkTrivOpData S_q.sq S_q.Uq S_q.hUq S_q.hsq_Uq S_q.g
    let vm0 := mkVertexInTriv td mq0 hmq0V
    let vm1 := mkVertexInTriv td mq1 hmq1V
    let F_neck := localEdgeFamily td vm0 vm1 γq (continuous_neckDeformStage P L hL) hUq
      hmq0p.symm hmq0m.symm hmq1p.symm hmq1m.symm
    have hgl_from_neck : ∀ (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)),
        (∀ τ y, 1 ≤ |y 1| → σ τ y = ContinuousLinearEquiv.refl ℝ T.E) →
        FloerFibreContinuous (fun τ => (γq τ).map) σ →
        FloerFibreContinuous (fun τ => (γ τ).map) σ := by
      intro σ hσout hcont_q x₁ x₂
      rw [continuousOn_iff_continuous_restrict]
      let S : Set (unitInterval × PlaneCoord) :=
        {z | floerPoint (γ 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (γ z.1).map z.2 ∈ (extChartAt T.I x₂).source}
      have hS_open : IsOpen S := by
        have hc0 : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2) :=
          (Tube.outward_cont (γ 0).map true).comp continuous_snd
        have hcτ : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2) := by
          have h1 := continuous_deformMap_outward_joint P hP
          exact h1
        exact ((isOpen_extChartAt_source x₁).preimage hc0).inter ((isOpen_extChartAt_source x₂).preimage hcτ)
      rw [← continuousOn_iff_continuous_restrict]
      intro z₀ hz₀
      by_cases hmid : |z₀.2 1| < 3 / 2
      · have hO : IsOpen (S ∩ {z : unitInterval × PlaneCoord | |z.2 1| < 3 / 2}) :=
          hS_open.inter (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).abs continuous_const)
        have hcq_at := (hcont_q x₁ x₂).continuousAt
          (Filter.mem_of_superset (hO.mem_nhds ⟨hz₀, hmid⟩) fun z ⟨hzS, hz3⟩ =>
            ⟨by change (γq 0).map.outward true z.2 ∈ _; rw [← hu_neck 0 z.2 hz3.le]; exact hzS.1,
             by change (γq z.1).map.outward true z.2 ∈ _; rw [← hu_neck z.1 z.2 hz3.le]; exact hzS.2⟩)
        refine (hcq_at.congr ?_).continuousWithinAt
        filter_upwards [hO.mem_nhds ⟨hz₀, hmid⟩] with z ⟨_, hz3⟩
        show floerFibreCoord x₁ x₂ ((γq 0).map.outward true z.2) ((γq z.1).map.outward true z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E) =
          floerFibreCoord x₁ x₂ ((γ 0).map.outward true z.2) ((γ z.1).map.outward true z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E)
        rw [← hu_neck 0 z.2 hz3.le, ← hu_neck z.1 z.2 hz3.le]
      · have hgt : 1 < |z₀.2 1| := by linarith [not_lt.1 hmid]
        have hO : IsOpen (S ∩ {z : unitInterval × PlaneCoord | 1 < |z.2 1|}) :=
          hS_open.inter (isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).abs)
        have hid_at := (floerFibreCoord_id_continuousOn (u := (γ 0).map) x₁ x₂).continuousAt
          (Filter.mem_of_superset (hO.mem_nhds ⟨hz₀, hgt⟩) fun z ⟨hzS, hz1⟩ =>
            ⟨hzS.1, by
              have heq : floerPoint (γ z.1).map z.2 = floerPoint (γ 0).map z.2 := by
                change (deformMap P L hP z.1).u ((z.2 0 : FloerTime), z.2 1) =
                  (deformMap P L hP 0).u ((z.2 0 : FloerTime), z.2 1)
                rw [deformMap_outside P hP z.1 _ hz1.le, deformMap_outside P hP 0 _ hz1.le]
              rw [← heq]; exact hzS.2⟩)
        refine (hid_at.congr ?_).continuousWithinAt
        filter_upwards [hO.mem_nhds ⟨hz₀, hgt⟩] with z ⟨_, hz1⟩
        have heq : floerPoint (γ z.1).map z.2 = floerPoint (γ 0).map z.2 := by
          change (deformMap P L hP z.1).u ((z.2 0 : FloerTime), z.2 1) =
            (deformMap P L hP 0).u ((z.2 0 : FloerTime), z.2 1)
          rw [deformMap_outside P hP z.1 _ hz1.le, deformMap_outside P hP 0 _ hz1.le]
        rw [heq, hσout z.1 z.2 hz1.le]
    exact ⟨hgl_from_neck σs hσs_out F_neck.continuous_srcTransport,
      hgl_from_neck σt hσt_out F_neck.continuous_tgtTransport⟩
  -- Build models `(Ws τ, Ys τ, src τ, tgt τ, op τ)` at every `τ : unitInterval`
  have hmod_ex : ∀ τ : unitInterval,
      ∃ (Wτ Yτ : Type) (_ : NormedAddCommGroup Wτ) (_ : NormedSpace ℝ Wτ) (_ : CompleteSpace Wτ)
        (_ : NormedAddCommGroup Yτ) (_ : NormedSpace ℝ Yτ) (_ : CompleteSpace Yτ)
        (msτ : FloerSourceModel (γ τ).includeData.1 Wτ) (mtτ : FloerTargetModel (γ τ).includeData.1 Yτ)
        (Dτ : Wτ →L[ℝ] Yτ),
        IsFloerLinearizationOn msτ mtτ Dτ ∧ fredholmCondition Dτ := fun τ => by
    obtain ⟨cτ⟩ := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.floerNormChoice_nonempty (γ τ).includeData.1.raw
    obtain ⟨Wτ, nWτ, sWτ, cWτ, msτ, -⟩ := exists_sourceModel (x := (γ τ).includeData.1) cτ
    obtain ⟨Yτ, nYτ, sYτ, cYτ, mtτ, -⟩ := exists_targetModel (x := (γ τ).includeData.1) cτ
    obtain ⟨_, _, Dτ, hDτ, hFτ⟩ := FloerDerivative.onModels (γ τ).includeData.1 Wτ Yτ msτ mtτ
    exact ⟨Wτ, Yτ, nWτ, sWτ, cWτ, nYτ, sYτ, cYτ, msτ, mtτ, Dτ, hDτ, hFτ⟩
  choose Ws Ys nWs sWs cWs nYs sYs cYs srcM tgtM opM hmodM hfredM using hmod_ex
  -- Build `Φ τ : d₁.glued.W ≃L[ℝ] Ws τ` and `Ψ τ : d₁.glued.Y ≃L[ℝ] Ys τ` via `exists_iso`
  have hΦ_ex : ∀ τ : unitInterval,
      ∃ e : d₁.glued.W ≃L[ℝ] Ws τ,
        ∀ (w : d₁.glued.W) (ξ : PlaneCoord → T.E), d₁.glued.src.rel w ξ →
          (srcM τ).rel (e w) (fun y => σs τ y (ξ y)) := by
    intro τ
    have h01 : ∀ ξ ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub,
        (fun y => σs τ y (ξ y)) ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub := by
      intro ξ hξ
      let ξ_in : PlaneCoord → T.E := fun y => neckCut98 (y 1) • ξ y
      let ξ_out : PlaneCoord → T.E := fun y => (1 - neckCut98 (y 1)) • ξ y
      have hξ_in_d1 : ξ_in ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
        alongSet_smul_axis_const_ends d₁.glued.src.choice (four_le_order _) le_rfl
          neckCut98_contDiff (R := 5 / 4) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hξ
      have hξ_out_d1 : ξ_out ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
        alongSet_smul_axis_const_ends d₁.glued.src.choice (four_le_order _) le_rfl
          (contDiff_const.sub neckCut98_contDiff) (R := 5 / 4) (cPos := 1) (cNeg := 1)
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs), sub_zero])
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]) hξ
      have hξ_in_q0 : ξ_in ∈ (sourceSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.srcModel (xq 0)).choice).sub :=
        alongSet_transfer_compact_supp d₁.glued.src.choice (S_q.g.toTrivialization.srcModel (xq 0)).choice
          (four_le_order _) le_rfl (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun y hy => by
            change (γq 0).map.outward true y = d₁.glued.stage.map.outward true y
            rw [h0m]; exact (hu_neck 0 y hy.le).symm)
          hξ_in_d1 fun y hy => by simp [ξ_in, neckCut98_eq_zero hy]
      obtain ⟨w0, hw0⟩ := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.surj ξ_in hξ_in_q0
      let wg : S_q.g.W := (S_q.g.toTrivialization.srcIso (xq 0)).symm w0
      obtain ⟨ξg, hξg⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep wg
      have hw0' := S_q.g.toTrivialization.src_rep (xq 0) wg ξg hξg
      rw [(S_q.g.toTrivialization.srcIso (xq 0)).apply_symm_apply] at hw0'
      have hae0 : ∀ᵐ y : PlaneCoord, ξ_in y = σsq 0 y (ξg y) := by
        have hsub := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rel_add _ _ _ _ hw0
          ((S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rel_smul (-1) _ _ hw0')
        have hn := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.norm_rep _ _ hsub
        rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
        have h0 := sourceSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.srcModel (xq 0)).choice
          ((S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rep_mem _ _ hsub) hn.symm
        filter_upwards [h0] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hwτ := S_q.g.toTrivialization.src_rep (xq τ) wg ξg hξg
      have hmem_qτ_raw := (S_q.g.toTrivialization.srcModel (xq τ)).isRealization.rep_mem _ _ hwτ
      have haeτ : ∀ᵐ y : PlaneCoord, σsq τ y (ξg y) = σs τ y (ξ_in y) := by
        filter_upwards [hae0] with y hy
        rw [hy]; simp [σs]
      have hmem_qτ : (fun y => σs τ y (ξ_in y)) ∈
          (sourceSpace (x := (γq τ).includeData.1) (S_q.g.toTrivialization.srcModel (xq τ)).choice).sub :=
        (alongSet_congr hmem_qτ_raw (haeτ.mono fun _ h => h.symm)).1
      have hmem_in : (fun y => σs τ y (ξ_in y)) ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub :=
        alongSet_transfer_compact_supp (S_q.g.toTrivialization.srcModel (xq τ)).choice (srcM τ).choice
          (four_le_order _) le_rfl (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun y hy => hu_neck τ y hy.le) hmem_qτ fun y hy => by simp [ξ_in, neckCut98_eq_zero hy]
      have hmem_out : ξ_out ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub :=
        alongSet_transfer_exterior d₁.glued.src.choice (srcM τ).choice
          (four_le_order _) le_rfl (B' := 1) (B := 9 / 8) (by norm_num) (by norm_num)
          (fun y hy => hmap_out τ (y 0 : FloerTime) (y 1) hy.le)
          hξ_out_d1 fun y hy => by simp [ξ_out, neckCut98_eq_one hy]
      have hsum : (fun y => σs τ y (ξ y)) = fun y => σs τ y (ξ_in y) + ξ_out y := by
        ext y
        by_cases h1 : 1 ≤ |y 1|
        · rw [hσs_out τ y h1]; simp only [ContinuousLinearEquiv.refl_apply, ξ_in, ξ_out, sub_smul, one_smul]; abel
        · have hle : |y 1| ≤ 9 / 8 := by linarith [not_le.1 h1]
          simp only [ξ_in, ξ_out, neckCut98_eq_one hle, one_smul, sub_self, zero_smul, add_zero]
      rw [hsum]
      exact add_mem hmem_in hmem_out
    have h10 : ∀ ξ ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub,
        (fun y => (σs τ y).symm (ξ y)) ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub := by
      intro ξ hξ
      let ξ_in : PlaneCoord → T.E := fun y => neckCut98 (y 1) • ξ y
      let ξ_out : PlaneCoord → T.E := fun y => (1 - neckCut98 (y 1)) • ξ y
      have hξ_in_τ : ξ_in ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub :=
        alongSet_smul_axis_const_ends (srcM τ).choice (four_le_order _) le_rfl
          neckCut98_contDiff (R := 5 / 4) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hξ
      have hξ_out_τ : ξ_out ∈ (sourceSpace (x := (γ τ).includeData.1) (srcM τ).choice).sub :=
        alongSet_smul_axis_const_ends (srcM τ).choice (four_le_order _) le_rfl
          (contDiff_const.sub neckCut98_contDiff) (R := 5 / 4) (cPos := 1) (cNeg := 1)
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs), sub_zero])
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]) hξ
      have hξ_in_qτ : ξ_in ∈ (sourceSpace (x := (γq τ).includeData.1) (S_q.g.toTrivialization.srcModel (xq τ)).choice).sub :=
        alongSet_transfer_compact_supp (srcM τ).choice (S_q.g.toTrivialization.srcModel (xq τ)).choice
          (four_le_order _) le_rfl (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun y hy => (hu_neck τ y hy.le).symm) hξ_in_τ fun y hy => by simp [ξ_in, neckCut98_eq_zero hy]
      obtain ⟨wτ, hwτ⟩ := (S_q.g.toTrivialization.srcModel (xq τ)).isRealization.surj ξ_in hξ_in_qτ
      let wg : S_q.g.W := (S_q.g.toTrivialization.srcIso (xq τ)).symm wτ
      obtain ⟨ξg, hξg⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep wg
      have hwτ' := S_q.g.toTrivialization.src_rep (xq τ) wg ξg hξg
      rw [(S_q.g.toTrivialization.srcIso (xq τ)).apply_symm_apply] at hwτ'
      have haeτ : ∀ᵐ y : PlaneCoord, ξ_in y = σsq τ y (ξg y) := by
        have hsub := (S_q.g.toTrivialization.srcModel (xq τ)).isRealization.rel_add _ _ _ _ hwτ
          ((S_q.g.toTrivialization.srcModel (xq τ)).isRealization.rel_smul (-1) _ _ hwτ')
        have hn := (S_q.g.toTrivialization.srcModel (xq τ)).isRealization.norm_rep _ _ hsub
        rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
        have h0 := sourceSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.srcModel (xq τ)).choice
          ((S_q.g.toTrivialization.srcModel (xq τ)).isRealization.rep_mem _ _ hsub) hn.symm
        filter_upwards [h0] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hw0 := S_q.g.toTrivialization.src_rep (xq 0) wg ξg hξg
      have hmem_q0_raw := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rep_mem _ _ hw0
      have hae0 : ∀ᵐ y : PlaneCoord, σsq 0 y (ξg y) = (σs τ y).symm (ξ_in y) := by
        filter_upwards [haeτ] with y hy
        rw [hy]; simp [σs]
      have hmem_q0 : (fun y => (σs τ y).symm (ξ_in y)) ∈
          (sourceSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.srcModel (xq 0)).choice).sub :=
        (alongSet_congr hmem_q0_raw (hae0.mono fun _ h => h.symm)).1
      have hmem_in : (fun y => (σs τ y).symm (ξ_in y)) ∈
          (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
        alongSet_transfer_compact_supp (S_q.g.toTrivialization.srcModel (xq 0)).choice d₁.glued.src.choice
          (four_le_order _) le_rfl (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun y hy => by change d₁.glued.stage.map.outward true y = (γq 0).map.outward true y; rw [h0m]; exact hu_neck 0 y hy.le)
          hmem_q0 fun y hy => by simp [ξ_in, neckCut98_eq_zero hy]
      have hmem_out : ξ_out ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
        alongSet_transfer_exterior (srcM τ).choice d₁.glued.src.choice
          (four_le_order _) le_rfl (B' := 1) (B := 9 / 8) (by norm_num) (by norm_num)
          (fun y hy => (hmap_out τ (y 0 : FloerTime) (y 1) hy.le).symm)
          hξ_out_τ fun y hy => by simp [ξ_out, neckCut98_eq_one hy]
      have hsum : (fun y => (σs τ y).symm (ξ y)) = fun y => (σs τ y).symm (ξ_in y) + ξ_out y := by
        ext y
        by_cases h1 : 1 ≤ |y 1|
        · rw [hσs_out τ y h1]; simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, ξ_in, ξ_out, sub_smul, one_smul]; abel
        · have hle : |y 1| ≤ 9 / 8 := by linarith [not_le.1 h1]
          simp only [ξ_in, ξ_out, neckCut98_eq_one hle, one_smul, sub_self, zero_smul, add_zero]
      rw [hsum]
      exact add_mem hmem_in hmem_out
    exact exists_iso (source_controlled d₁.glued.src.choice) (source_controlled (srcM τ).choice)
      (σs τ) h01 h10 d₁.glued.src.isRealization (srcM τ).isRealization
  choose ΦM hΦM using hΦ_ex
  have hΨ_ex : ∀ τ : unitInterval,
      ∃ e : d₁.glued.Y ≃L[ℝ] Ys τ,
        ∀ (w : d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), d₁.glued.tgt.rel w η →
          (tgtM τ).rel (e w) (fun y => (σt τ y : T.E →L[ℝ] T.E).comp (η y)) := by
    intro τ
    let A : PlaneCoord → ((PlaneCoord →L[ℝ] T.E) ≃L[ℝ] (PlaneCoord →L[ℝ] T.E)) := fun y =>
      (ContinuousLinearEquiv.refl ℝ PlaneCoord).arrowCongr (σt τ y)
    have h01 : ∀ η ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub,
        (fun y => A y (η y)) ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub := by
      intro η hη
      let η_in : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => neckCut98 (y 1) • η y
      let η_out : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => (1 - neckCut98 (y 1)) • η y
      have hη_in_d1 : η_in ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub :=
        targetSpace_smul_axis_const_ends d₁.glued.tgt.choice neckCut98_contDiff (R := 5 / 4) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hη
      have hη_out_d1 : η_out ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub :=
        targetSpace_smul_axis_const_ends d₁.glued.tgt.choice (contDiff_const.sub neckCut98_contDiff) (R := 5 / 4) (cPos := 1) (cNeg := 1)
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs), sub_zero])
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]) hη
      have hη_in_q0 : η_in ∈ (targetSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.tgtModel (xq 0)).choice).sub :=
        targetSpace_transfer_compact_supp d₁.glued.tgt.choice (S_q.g.toTrivialization.tgtModel (xq 0)).choice
          (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun s hs => by rw [h0p]; exact (hHJ_neck 0 s hs.le).2.symm)
          (fun y hy => by change (γq 0).map.outward true y = d₁.glued.stage.map.outward true y; rw [h0m]; exact (hu_neck 0 y hy.le).symm)
          hη_in_d1 fun y hy => by simp [η_in, neckCut98_eq_zero hy]
      obtain ⟨y0, hy0⟩ := (S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.surj η_in hη_in_q0
      let yg : S_q.g.Y := (S_q.g.toTrivialization.tgtIso (xq 0)).symm y0
      obtain ⟨ηg, hηg⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep yg
      have hy0' := S_q.g.toTrivialization.tgt_rep (xq 0) yg ηg hηg
      rw [(S_q.g.toTrivialization.tgtIso (xq 0)).apply_symm_apply] at hy0'
      have hae0 : ∀ᵐ y : PlaneCoord, η_in y = (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg y) := by
        have hsub := (S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.rel_add _ _ _ _ hy0
          ((S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.rel_smul (-1) _ _ hy0')
        have hn := (S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.norm_rep _ _ hsub
        rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
        have h0 := targetSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.tgtModel (xq 0)).choice
          ((S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.rep_mem _ _ hsub) hn.symm
        filter_upwards [h0] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hyτ := S_q.g.toTrivialization.tgt_rep (xq τ) yg ηg hηg
      have hmem_qτ_raw := (S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.rep_mem _ _ hyτ
      have haeτ : ∀ᵐ y : PlaneCoord, (σtq τ y : T.E →L[ℝ] T.E).comp (ηg y) = A y (η_in y) := by
        filter_upwards [hae0] with y hy
        ext v; rw [hy]; simp [A, σt]
      have hmem_qτ : (fun y => A y (η_in y)) ∈
          (targetSpace (x := (γq τ).includeData.1) (S_q.g.toTrivialization.tgtModel (xq τ)).choice).sub := by
        obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := (γq τ).includeData.1)).1 hmem_qτ_raw
        refine (mem_targetCarrier_iff (x := (γq τ).includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
        · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae haeτ
          filter_upwards [hp, haeτ, hmp] with y hyp h1 h2
          change (σtq τ (y + planeDir 0) : T.E →L[ℝ] T.E).comp (ηg (y + planeDir 0)) =
            (σtq τ y : T.E →L[ℝ] T.E).comp (ηg y) at hyp
          rw [← h2, hyp, h1]
        · filter_upwards [ha, haeτ] with y hya h1 v
          rw [← h1]; exact hya v
        · exact (alongSet_congr (hc d) (haeτ.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
      have hmem_in : (fun y => A y (η_in y)) ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub :=
        targetSpace_transfer_compact_supp (S_q.g.toTrivialization.tgtModel (xq τ)).choice (tgtM τ).choice
          (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun s hs => (hHJ_neck τ s hs.le).2) (fun y hy => hu_neck τ y hy.le)
          hmem_qτ fun y hy => by simp [η_in, neckCut98_eq_zero hy]
      have hmem_out : η_out ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub :=
        targetSpace_transfer_exterior d₁.glued.tgt.choice (tgtM τ).choice
          (B' := 1) (B := 9 / 8) (by norm_num) (by norm_num)
          (fun s _ => by rw [hpath_const τ]) (fun y hy => hmap_out τ (y 0 : FloerTime) (y 1) hy.le)
          hη_out_d1 fun y hy => by simp [η_out, neckCut98_eq_one hy]
      have hsum : (fun y => A y (η y)) = fun y => A y (η_in y) + η_out y := by
        ext y v
        let w : T.E := η y v
        change σt τ y w = σt τ y (neckCut98 (y 1) • w) + (1 - neckCut98 (y 1)) • w
        by_cases h1 : 1 ≤ |y 1|
        · rw [hσt_out τ y h1]; simp [sub_smul]
        · have hle : |y 1| ≤ 9 / 8 := by linarith [not_le.1 h1]
          simp [neckCut98_eq_one hle]
      rw [hsum]
      exact add_mem hmem_in hmem_out
    have h10 : ∀ η ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub,
        (fun y => (A y).symm (η y)) ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub := by
      intro η hη
      let η_in : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => neckCut98 (y 1) • η y
      let η_out : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => (1 - neckCut98 (y 1)) • η y
      have hη_in_τ : η_in ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub :=
        targetSpace_smul_axis_const_ends (tgtM τ).choice neckCut98_contDiff (R := 5 / 4) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hη
      have hη_out_τ : η_out ∈ (targetSpace (x := (γ τ).includeData.1) (tgtM τ).choice).sub :=
        targetSpace_smul_axis_const_ends (tgtM τ).choice (contDiff_const.sub neckCut98_contDiff) (R := 5 / 4) (cPos := 1) (cNeg := 1)
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs), sub_zero])
          (fun s hs => by rw [neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]) hη
      have hη_in_qτ : η_in ∈ (targetSpace (x := (γq τ).includeData.1) (S_q.g.toTrivialization.tgtModel (xq τ)).choice).sub :=
        targetSpace_transfer_compact_supp (tgtM τ).choice (S_q.g.toTrivialization.tgtModel (xq τ)).choice
          (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun s hs => (hHJ_neck τ s hs.le).2.symm) (fun y hy => (hu_neck τ y hy.le).symm)
          hη_in_τ fun y hy => by simp [η_in, neckCut98_eq_zero hy]
      obtain ⟨yτ, hyτ⟩ := (S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.surj η_in hη_in_qτ
      let yg : S_q.g.Y := (S_q.g.toTrivialization.tgtIso (xq τ)).symm yτ
      obtain ⟨ηg, hηg⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep yg
      have hyτ' := S_q.g.toTrivialization.tgt_rep (xq τ) yg ηg hηg
      rw [(S_q.g.toTrivialization.tgtIso (xq τ)).apply_symm_apply] at hyτ'
      have haeτ : ∀ᵐ y : PlaneCoord, η_in y = (σtq τ y : T.E →L[ℝ] T.E).comp (ηg y) := by
        have hsub := (S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.rel_add _ _ _ _ hyτ
          ((S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.rel_smul (-1) _ _ hyτ')
        have hn := (S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.norm_rep _ _ hsub
        rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
        have h0 := targetSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.tgtModel (xq τ)).choice
          ((S_q.g.toTrivialization.tgtModel (xq τ)).isRealization.rep_mem _ _ hsub) hn.symm
        filter_upwards [h0] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hy0 := S_q.g.toTrivialization.tgt_rep (xq 0) yg ηg hηg
      have hmem_q0_raw := (S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.rep_mem _ _ hy0
      have hae0 : ∀ᵐ y : PlaneCoord, (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg y) = (A y).symm (η_in y) := by
        filter_upwards [haeτ] with y hy
        ext v; rw [hy]; simp [A, σt]
      have hmem_q0 : (fun y => (A y).symm (η_in y)) ∈
          (targetSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.tgtModel (xq 0)).choice).sub := by
        obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := (γq 0).includeData.1)).1 hmem_q0_raw
        refine (mem_targetCarrier_iff (x := (γq 0).includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
        · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae0
          filter_upwards [hp, hae0, hmp] with y hyp h1 h2
          change (σtq 0 (y + planeDir 0) : T.E →L[ℝ] T.E).comp (ηg (y + planeDir 0)) =
            (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg y) at hyp
          rw [← h2, hyp, h1]
        · filter_upwards [ha, hae0] with y hya h1 v
          rw [← h1]; exact hya v
        · exact (alongSet_congr (hc d) (hae0.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
      have hmem_in : (fun y => (A y).symm (η_in y)) ∈
          (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub :=
        targetSpace_transfer_compact_supp (S_q.g.toTrivialization.tgtModel (xq 0)).choice d₁.glued.tgt.choice
          (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun s hs => by rw [h0p]; exact (hHJ_neck 0 s hs.le).2)
          (fun y hy => by change d₁.glued.stage.map.outward true y = (γq 0).map.outward true y; rw [h0m]; exact hu_neck 0 y hy.le)
          hmem_q0 fun y hy => by simp [η_in, neckCut98_eq_zero hy]
      have hmem_out : η_out ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub :=
        targetSpace_transfer_exterior (tgtM τ).choice d₁.glued.tgt.choice
          (B' := 1) (B := 9 / 8) (by norm_num) (by norm_num)
          (fun s _ => by rw [hpath_const τ]) (fun y hy => (hmap_out τ (y 0 : FloerTime) (y 1) hy.le).symm)
          hη_out_τ fun y hy => by simp [η_out, neckCut98_eq_one hy]
      have hsum : (fun y => (A y).symm (η y)) = fun y => (A y).symm (η_in y) + η_out y := by
        ext y v
        let w : T.E := η y v
        change (σt τ y).symm w = (σt τ y).symm (neckCut98 (y 1) • w) + (1 - neckCut98 (y 1)) • w
        by_cases h1 : 1 ≤ |y 1|
        · rw [hσt_out τ y h1]; simp [sub_smul]
        · have hle : |y 1| ≤ 9 / 8 := by linarith [not_le.1 h1]
          simp [neckCut98_eq_one hle]
      rw [hsum]
      exact add_mem hmem_in hmem_out
    obtain ⟨e, he⟩ := exists_iso (target_controlled d₁.glued.tgt.choice) (target_controlled (tgtM τ).choice)
      A h01 h10 d₁.glued.tgt.isRealization (tgtM τ).isRealization
    exact ⟨e, fun w η hη => by
      have heq : (fun y => (σt τ y : T.E →L[ℝ] T.E).comp (η y)) = fun y => A y (η y) := by ext y v; rfl
      rw [heq]; exact he w η hη⟩
  choose ΨM hΨM using hΨ_ex
  -- Endpoint comparison isomorphisms `entry' : d₂.glued.W ≃L[ℝ] d₁.glued.W`, `exit' : d₂.glued.Y ≃L[ℝ] d₁.glued.Y`
  have hx1_eq : d₂.glued.stage.includeData.1 = (γ 1).includeData.1 :=
    congrArg Subtype.val (includeData_eq_of_path_map d₂.glued.stage (γ 1) h1p h1m)
  obtain ⟨compW₁, hcompW₁⟩ := (FloerModels.proved.2.2.1 (γ 1).includeData.1 _ _
    (hx1_eq ▸ d₂.glued.src) (srcM 1)).exists
  obtain ⟨compY₁, hcompY₁⟩ := (FloerModels.proved.2.2.2 (γ 1).includeData.1 _ _
    (hx1_eq ▸ d₂.glued.tgt) (tgtM 1)).exists
  let entry' : d₂.glued.W ≃L[ℝ] d₁.glued.W := compW₁.trans (ΦM 1).symm
  let exit' : d₂.glued.Y ≃L[ℝ] d₁.glued.Y := compY₁.trans (ΨM 1).symm
  have hentry'_rep : ∀ (w : d₂.glued.W) (ξ : PlaneCoord → T.E), d₂.glued.src.rel w ξ →
      (srcM 1).rel (ΦM 1 (entry' w)) ξ := fun w ξ hξ => by
    dsimp only [entry']; rw [ContinuousLinearEquiv.trans_apply, (ΦM 1).apply_symm_apply]
    exact hcompW₁ w ξ (src_rel_cast hx1_eq rfl rfl d₂.glued.src w ξ hξ)
  have hexit'_rep : ∀ (w : d₂.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), d₂.glued.tgt.rel w η →
      (tgtM 1).rel (ΨM 1 (exit' w)) η := fun w η hη => by
    dsimp only [exit']; rw [ContinuousLinearEquiv.trans_apply, (ΨM 1).apply_symm_apply]
    exact hcompY₁ w η (tgt_rel_cast hx1_eq rfl rfl d₂.glued.tgt w η hη)
  -- Build `restrictW : d₁.glued.W →L[ℝ] S_q.g.W` and `embedY : S_q.g.Y →L[ℝ] d₁.glued.Y`
  have hrestrict_ex : ∃ Rw : d₁.glued.W →L[ℝ] S_q.g.W,
      ∀ (w : d₁.glued.W) (ξ : PlaneCoord → T.E), d₁.glued.src.rel w ξ →
        S_q.g.toTrivialization.srcRef.rel (Rw w)
          (fun y => (σsq 0 y).symm (neckCut98 (y 1) • ξ y)) := by
    let Φlin : (PlaneCoord → T.E) →ₗ[ℝ] (PlaneCoord → T.E) :=
      { toFun := fun ξ y => (σsq 0 y).symm (neckCut98 (y 1) • ξ y)
        map_add' := fun ξ₁ ξ₂ => by ext y; simp only [Pi.add_apply, smul_add, map_add]
        map_smul' := fun c ξ => by
          ext y; simp only [Pi.smul_apply, RingHom.id_apply, _root_.map_smul]; rw [smul_comm] }
    have hmap : ∀ ξ ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub,
        Φlin ξ ∈ (sourceSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.srcRef.choice).sub := by
      intro ξ hξ
      let ξ_in : PlaneCoord → T.E := fun y => neckCut98 (y 1) • ξ y
      have hξ_in_d1 : ξ_in ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
        alongSet_smul_axis_const_ends d₁.glued.src.choice (four_le_order _) le_rfl
          neckCut98_contDiff (R := 5 / 4) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hξ
      have hξ_in_q0 : ξ_in ∈ (sourceSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.srcModel (xq 0)).choice).sub :=
        alongSet_transfer_compact_supp d₁.glued.src.choice (S_q.g.toTrivialization.srcModel (xq 0)).choice
          (four_le_order _) le_rfl (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
          (fun y hy => by change (γq 0).map.outward true y = d₁.glued.stage.map.outward true y; rw [h0m]; exact (hu_neck 0 y hy.le).symm)
          hξ_in_d1 fun y hy => by simp [ξ_in, neckCut98_eq_zero hy]
      obtain ⟨w0, hw0⟩ := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.surj ξ_in hξ_in_q0
      let wg : S_q.g.W := (S_q.g.toTrivialization.srcIso (xq 0)).symm w0
      obtain ⟨ξg, hξg⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep wg
      have hw0' := S_q.g.toTrivialization.src_rep (xq 0) wg ξg hξg
      rw [(S_q.g.toTrivialization.srcIso (xq 0)).apply_symm_apply] at hw0'
      have hae : ∀ᵐ y : PlaneCoord, ξg y = Φlin ξ y := by
        have hsub := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rel_add _ _ _ _ hw0
          ((S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rel_smul (-1) _ _ hw0')
        have hn := (S_q.g.toTrivialization.srcModel (xq 0)).isRealization.norm_rep _ _ hsub
        rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
        have h0 := sourceSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.srcModel (xq 0)).choice
          ((S_q.g.toTrivialization.srcModel (xq 0)).isRealization.rep_mem _ _ hsub) hn.symm
        filter_upwards [h0] with y hy
        simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
        have heq : ξ_in y = σsq 0 y (ξg y) := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
        show ξg y = (σsq 0 y).symm (ξ_in y)
        rw [heq, (σsq 0 y).symm_apply_apply]
      exact (alongSet_congr (S_q.g.toTrivialization.srcRef.isRealization.rep_mem wg ξg hξg)
        (hae.mono fun _ h => h.symm)).1
    have hnull : ∀ ξ ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub,
        (∀ᵐ y : PlaneCoord, ξ y = 0) → (∀ᵐ y : PlaneCoord, Φlin ξ y = 0) := fun _ _ h0 =>
      h0.mono fun y hy => by simp [Φlin, hy]
    have hlim : ∀ (f : ℕ → PlaneCoord → T.E),
        (∀ n, f n ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub) →
        (∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)) →
        (∀ᵐ y : PlaneCoord, Tendsto (fun n => Φlin (f n) y) atTop (𝓝 0)) := fun f _ hl =>
      hl.mono fun y hy => by
        have h1 : Tendsto (fun n => neckCut98 (y 1) • f n y) atTop (𝓝 (neckCut98 (y 1) • (0 : T.E))) :=
          tendsto_const_nhds.smul hy
        rw [smul_zero] at h1
        have h2 := ((σsq 0 y).symm.continuous.tendsto 0).comp h1
        rwa [map_zero] at h2
    haveI : CompleteSpace S_q.g.W := S_q.g.completeW
    exact exists_clm_of_carrier_map (source_controlled d₁.glued.src.choice)
      (source_controlled S_q.g.toTrivialization.srcRef.choice)
      d₁.glued.src.isRealization S_q.g.toTrivialization.srcRef.isRealization
      (fun f hf h0 => sourceSpace_ae_zero_of_nrm_zero _ hf h0) Φlin hmap hnull hlim
  obtain ⟨restrictW, hrestrictW⟩ := hrestrict_ex
  have hembed_ex : ∃ Ey : S_q.g.Y →L[ℝ] d₁.glued.Y,
      ∀ (z : S_q.g.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        S_q.g.toTrivialization.tgtRef.rel z η →
        d₁.glued.tgt.rel (Ey z) (fun y => neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (η y)) := by
    let Ψlin : (PlaneCoord → (PlaneCoord →L[ℝ] T.E)) →ₗ[ℝ] (PlaneCoord → (PlaneCoord →L[ℝ] T.E)) :=
      { toFun := fun η y => neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (η y)
        map_add' := fun η₁ η₂ => by
          ext y v; simp only [Pi.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.add_apply, map_add, smul_add]
        map_smul' := fun c η => by
          ext y v; simp only [Pi.smul_apply, RingHom.id_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.comp_apply, _root_.map_smul]; rw [smul_comm] }
    have hmap : ∀ η ∈ (targetSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.tgtRef.choice).sub,
        Ψlin η ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub := by
      intro η hη
      obtain ⟨z, hz⟩ := S_q.g.toTrivialization.tgtRef.isRealization.surj η hη
      have hz0 := S_q.g.toTrivialization.tgt_rep (xq 0) z η hz
      have hmem_q0 := (S_q.g.toTrivialization.tgtModel (xq 0)).isRealization.rep_mem _ _ hz0
      have hmul_q0 : Ψlin η ∈ (targetSpace (x := (γq 0).includeData.1) (S_q.g.toTrivialization.tgtModel (xq 0)).choice).sub :=
        targetSpace_smul_axis_const_ends (S_q.g.toTrivialization.tgtModel (xq 0)).choice
          neckCut17_contDiff (R := 9 / 8) (cPos := 0) (cNeg := 0)
          (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hs))
          (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) hmem_q0
      exact targetSpace_transfer_compact_supp (S_q.g.toTrivialization.tgtModel (xq 0)).choice d₁.glued.tgt.choice
        (B := 9 / 8) (B' := 3 / 2) (by norm_num) (by norm_num)
        (fun s hs => by rw [h0p]; exact (hHJ_neck 0 s hs.le).2)
        (fun y hy => by change d₁.glued.stage.map.outward true y = (γq 0).map.outward true y; rw [h0m]; exact hu_neck 0 y hy.le)
        hmul_q0 fun y hy => by simp [Ψlin, neckCut17_eq_zero hy]
    have hnull : ∀ η ∈ (targetSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.tgtRef.choice).sub,
        (∀ᵐ y : PlaneCoord, η y = 0) → (∀ᵐ y : PlaneCoord, Ψlin η y = 0) := fun _ _ h0 =>
      h0.mono fun y hy => by ext v; simp [Ψlin, hy]
    have hlim : ∀ (f : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (∀ n, f n ∈ (targetSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.tgtRef.choice).sub) →
        (∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)) →
        (∀ᵐ y : PlaneCoord, Tendsto (fun n => Ψlin (f n) y) atTop (𝓝 0)) := fun f _ hl =>
      hl.mono fun y hy => by
        let compL : (PlaneCoord →L[ℝ] T.E) →L[ℝ] (PlaneCoord →L[ℝ] T.E) :=
          neckCut17 (y 1) • ((ContinuousLinearEquiv.refl ℝ PlaneCoord).arrowCongr (σtq 0 y)).toContinuousLinearMap
        have h1 := (compL.continuous.tendsto 0).comp hy
        rw [map_zero] at h1
        exact h1.congr fun n => by ext v; rfl
    haveI : CompleteSpace S_q.g.Y := S_q.g.completeY
    exact exists_clm_of_carrier_map (target_controlled S_q.g.toTrivialization.tgtRef.choice)
      (target_controlled d₁.glued.tgt.choice)
      S_q.g.toTrivialization.tgtRef.isRealization d₁.glued.tgt.isRealization
      (fun f hf h0 => targetSpace_ae_zero_of_nrm_zero _ hf h0) Ψlin hmap hnull hlim
  obtain ⟨embedY, hembedY⟩ := hembed_ex
  -- Pulled-back operator family `P_op τ := conjugated (opM τ) (ΦM τ).symm (ΨM τ).symm`
  let P_op : unitInterval → (d₁.glued.W →L[ℝ] d₁.glued.Y) := fun τ =>
    conjugated (opM τ) (ΦM τ).symm (ΨM τ).symm
  -- Exact operator-difference factorization!
  have hop_diff : ∀ τ : unitInterval,
      P_op τ - P_op 0 =
        embedY.comp ((S_q.g.toTrivialization.pull S_q.D (xq τ) -
          S_q.g.toTrivialization.pull S_q.D (xq 0)).comp restrictW) := by
    intro τ
    ext w
    obtain ⟨ξ, hξ⟩ := d₁.glued.src.isRealization.exists_rep w
    obtain ⟨η_τ, hη_τ⟩ := d₁.glued.tgt.isRealization.exists_rep (P_op τ w)
    obtain ⟨η_0, hη_0⟩ := d₁.glued.tgt.isRealization.exists_rep (P_op 0 w)
    have hDτ_rel : (tgtM τ).rel (opM τ (ΦM τ w)) (fun y => (σt τ y : T.E →L[ℝ] T.E).comp (η_τ y)) := by
      have h1 := hΨM τ (P_op τ w) η_τ hη_τ
      have h2 : ΨM τ (P_op τ w) = opM τ (ΦM τ w) := by
        dsimp only [P_op, conjugated]; simp
      rwa [h2] at h1
    have hD0_rel : (tgtM 0).rel (opM 0 (ΦM 0 w)) η_0 := by
      have h1 := hΨM 0 (P_op 0 w) η_0 hη_0
      have h2 : ΨM 0 (P_op 0 w) = opM 0 (ΦM 0 w) := by
        dsimp only [P_op, conjugated]; simp
      rw [h2] at h1
      have h3 : (fun y => (σt 0 y : T.E →L[ℝ] T.E).comp (η_0 y)) = η_0 := by
        ext y v; rw [hσt_zero y]; rfl
      rwa [h3] at h1
    have hΦ0_rel : (srcM 0).rel (ΦM 0 w) ξ := by
      have h1 := hΦM 0 w ξ hξ
      have h2 : (fun y => σs 0 y (ξ y)) = ξ := by ext y; rw [hσs_zero y]; rfl
      rwa [h2] at h1
    -- Representatives on `S_q.g`:
    let wg : S_q.g.W := restrictW w
    let ξg : PlaneCoord → T.E := fun y => (σsq 0 y).symm (neckCut98 (y 1) • ξ y)
    have hξg : S_q.g.toTrivialization.srcRef.rel wg ξg := hrestrictW w ξ hξ
    obtain ⟨ηg_τ, hηg_τ⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D (xq τ) wg)
    obtain ⟨ηg_0, hηg_0⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D (xq 0) wg)
    have hDqτ_rel : (S_q.g.toTrivialization.tgtModel (xq τ)).rel
        (S_q.D (xq τ) (S_q.g.toTrivialization.srcIso (xq τ) wg))
        (fun y => (σtq τ y : T.E →L[ℝ] T.E).comp (ηg_τ y)) := by
      have h1 := S_q.g.toTrivialization.tgt_rep (xq τ) _ ηg_τ hηg_τ
      have h2 : S_q.g.toTrivialization.tgtIso (xq τ) (S_q.g.toTrivialization.pull S_q.D (xq τ) wg) =
          S_q.D (xq τ) (S_q.g.toTrivialization.srcIso (xq τ) wg) := by
        simp [FloerTrivialization.pull]
      rwa [h2] at h1
    have hDq0_rel : (S_q.g.toTrivialization.tgtModel (xq 0)).rel
        (S_q.D (xq 0) (S_q.g.toTrivialization.srcIso (xq 0) wg))
        (fun y => (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_0 y)) := by
      have h1 := S_q.g.toTrivialization.tgt_rep (xq 0) _ ηg_0 hηg_0
      have h2 : S_q.g.toTrivialization.tgtIso (xq 0) (S_q.g.toTrivialization.pull S_q.D (xq 0) wg) =
          S_q.D (xq 0) (S_q.g.toTrivialization.srcIso (xq 0) wg) := by
        simp [FloerTrivialization.pull]
      rwa [h2] at h1
    -- Representative of LHS `P_op τ w - P_op 0 w` and RHS `embedY (...)`:
    have hlhs_rel : d₁.glued.tgt.rel (P_op τ w - P_op 0 w) (fun y => η_τ y - η_0 y) := by
      have h := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hη_τ
        (d₁.glued.tgt.isRealization.rel_smul (-1) _ _ hη_0)
      have he1 : P_op τ w + (-1 : ℝ) • P_op 0 w = P_op τ w - P_op 0 w := by rw [neg_one_smul, sub_eq_add_neg]
      have he2 : η_τ + (-1 : ℝ) • η_0 = fun y => η_τ y - η_0 y := by ext y v; simp [sub_eq_add_neg]
      rwa [he1, he2] at h
    have hrhs_rel : d₁.glued.tgt.rel
        (embedY ((S_q.g.toTrivialization.pull S_q.D (xq τ) - S_q.g.toTrivialization.pull S_q.D (xq 0)) wg))
        (fun y => neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y)) := by
      have hdiff_g : S_q.g.toTrivialization.tgtRef.rel
          (S_q.g.toTrivialization.pull S_q.D (xq τ) wg - S_q.g.toTrivialization.pull S_q.D (xq 0) wg)
          (fun y => ηg_τ y - ηg_0 y) := by
        have h := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hηg_τ
          (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hηg_0)
        have he1 : S_q.g.toTrivialization.pull S_q.D (xq τ) wg + (-1 : ℝ) • S_q.g.toTrivialization.pull S_q.D (xq 0) wg =
            S_q.g.toTrivialization.pull S_q.D (xq τ) wg - S_q.g.toTrivialization.pull S_q.D (xq 0) wg := by
          rw [neg_one_smul, sub_eq_add_neg]
        have he2 : ηg_τ + (-1 : ℝ) • ηg_0 = fun y => ηg_τ y - ηg_0 y := by ext y v; simp [sub_eq_add_neg]
        rwa [he1, he2] at h
      exact hembedY _ _ hdiff_g
    -- Check a.e. equality on `S_out := {s | 1 < |s|}` and `S_in := {s | |s| < 17/16}`!
    let S_out : Set ℝ := {s : ℝ | 1 < |s|}
    let S_in : Set ℝ := {s : ℝ | |s| < 17 / 16}
    have hS_out_open : IsOpen S_out := isOpen_lt continuous_const continuous_abs
    have hS_in_open : IsOpen S_in := isOpen_lt continuous_abs continuous_const
    have hae_out_lhs : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_out}, η_τ y - η_0 y = 0 := by
      have hloc := floerStageDeriv_local_eq (hmodM 0) (hmodM τ) S_out hS_out_open
        (fun s _ => by rw [hpath_const τ, hpath_const 0])
        (fun s _ => by rw [hpath_const τ, hpath_const 0])
        (fun y hy => by
          change (γ τ).map.u ((y 0 : FloerTime), y 1) = (γ 0).map.u ((y 0 : FloerTime), y 1)
          rw [hmap_out τ _ _ (show 1 < |y 1| from hy).le, hmap_out 0 _ _ (show 1 < |y 1| from hy).le])
        hΦ0_rel hD0_rel (hΦM τ w ξ hξ) hDτ_rel
        (by
          filter_upwards [ae_restrict_mem (hS_out_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
          rw [hσs_out τ y (show 1 < |y 1| from hy).le]; rfl)
      filter_upwards [hloc, ae_restrict_mem (hS_out_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy hyS
      have h1 : (σt τ y : T.E →L[ℝ] T.E).comp (η_τ y) = η_0 y := hy
      rw [hσt_out τ y (show 1 < |y 1| from hyS).le] at h1
      have h2 : η_τ y = η_0 y := by ext v; exact congrArg (fun L => L v) h1
      rw [h2, sub_self]
    have hae_out_rhs : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_out},
        neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y) = 0 := by
      have hloc := floerStageDeriv_local_eq (S_q.hD (xq 0)) (S_q.hD (xq τ)) S_out hS_out_open
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun y hy => neckDeformStage_outside_eq_zero P L hL τ (y 0 : FloerTime) (show 1 < |y 1| from hy).le)
        (S_q.g.toTrivialization.src_rep (xq 0) wg ξg hξg) hDq0_rel
        (S_q.g.toTrivialization.src_rep (xq τ) wg ξg hξg) hDqτ_rel
        (by
          filter_upwards [ae_restrict_mem (hS_out_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
          change σsq τ y (ξg y) = σsq 0 y (ξg y)
          rw [hσsq_out τ y (show 1 < |y 1| from hy).le])
      filter_upwards [hloc, ae_restrict_mem (hS_out_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy hyS
      have h1 : (σtq τ y : T.E →L[ℝ] T.E).comp (ηg_τ y) = (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_0 y) := hy
      rw [hσtq_out τ y (show 1 < |y 1| from hyS).le] at h1
      ext v
      have h2 : σtq 0 y (ηg_τ y v) = σtq 0 y (ηg_0 y v) := congrArg (fun L => L v) h1
      show neckCut17 (y 1) • σtq 0 y (ηg_τ y v - ηg_0 y v) = 0
      rw [map_sub, h2, sub_self, smul_zero]
    have hae_in : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S_in},
        η_τ y - η_0 y = neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y) := by
      have hloc_τ := floerStageDeriv_local_eq (S_q.hD (xq τ)) (hmodM τ) S_in hS_in_open
        (fun s hs => (hHJ_neck τ s (by linarith [show |s| < 17 / 16 from hs])).1)
        (fun s hs => (hHJ_neck τ s (by linarith [show |s| < 17 / 16 from hs])).2)
        (fun y hy => hu_neck τ y (by linarith [show |y 1| < 17 / 16 from hy]))
        (S_q.g.toTrivialization.src_rep (xq τ) wg ξg hξg) hDqτ_rel
        (hΦM τ w ξ hξ) hDτ_rel
        (by
          filter_upwards [ae_restrict_mem (hS_in_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (by linarith [show |y 1| < 17 / 16 from hy])
          simp only [σs, ξg, floerTransportSection, h98, one_smul, ContinuousLinearEquiv.trans_apply]; rfl)
      have hloc_0 := floerStageDeriv_local_eq (S_q.hD (xq 0)) (hmodM 0) S_in hS_in_open
        (fun s hs => (hHJ_neck 0 s (by linarith [show |s| < 17 / 16 from hs])).1)
        (fun s hs => (hHJ_neck 0 s (by linarith [show |s| < 17 / 16 from hs])).2)
        (fun y hy => hu_neck 0 y (by linarith [show |y 1| < 17 / 16 from hy]))
        (S_q.g.toTrivialization.src_rep (xq 0) wg ξg hξg) hDq0_rel
        hΦ0_rel hD0_rel
        (by
          filter_upwards [ae_restrict_mem (hS_in_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (by linarith [show |y 1| < 17 / 16 from hy])
          simp only [ξg, floerTransportSection, h98, one_smul]
          exact ((σsq 0 y).apply_symm_apply (ξ y)).symm)
      filter_upwards [hloc_τ, hloc_0, ae_restrict_mem (hS_in_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
        with y hyτ hy0 hyS
      have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (show |y 1| < 17 / 16 from hyS).le
      have hητ_eq : η_τ y = (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y) := by
        ext v
        have hv := congrArg (fun L => L v) hyτ
        change σtq τ y ((σtq 0 y).symm (η_τ y v)) = σtq τ y (ηg_τ y v) at hv
        have hv' := (σtq τ y).injective hv
        calc η_τ y v = σtq 0 y ((σtq 0 y).symm (η_τ y v)) := ((σtq 0 y).apply_symm_apply _).symm
          _ = σtq 0 y (ηg_τ y v) := congrArg (σtq 0 y) hv'
      ext v
      rw [hητ_eq, hy0, h17, one_smul]
      show σtq 0 y (ηg_τ y v) - σtq 0 y (ηg_0 y v) = σtq 0 y (ηg_τ y v - ηg_0 y v)
      exact (map_sub (σtq 0 y) (ηg_τ y v) (ηg_0 y v)).symm
    have hae_all : ∀ᵐ y : PlaneCoord,
        η_τ y - η_0 y = neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y) := by
      have hU_out : MeasurableSet {y : PlaneCoord | y 1 ∈ S_out} :=
        (hS_out_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
      have hU_in : MeasurableSet {y : PlaneCoord | y 1 ∈ S_in} :=
        (hS_in_open.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
      have h1 : ∀ᵐ y : PlaneCoord, y 1 ∈ S_out → η_τ y - η_0 y = 0 := by
        rwa [ae_restrict_iff' hU_out] at hae_out_lhs
      have h2 : ∀ᵐ y : PlaneCoord, y 1 ∈ S_out → neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y) = 0 := by
        rwa [ae_restrict_iff' hU_out] at hae_out_rhs
      have h3 : ∀ᵐ y : PlaneCoord, y 1 ∈ S_in →
          η_τ y - η_0 y = neckCut17 (y 1) • (σtq 0 y : T.E →L[ℝ] T.E).comp (ηg_τ y - ηg_0 y) := by
        rwa [ae_restrict_iff' hU_in] at hae_in
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      by_cases hgt : 1 < |y 1|
      · rw [hy1 hgt, hy2 hgt]
      · exact hy3 (show |y 1| < 17 / 16 by linarith [not_lt.1 hgt])
    exact tgt_eq_of_rep_ae d₁.glued.tgt hlhs_rel hrhs_rel hae_all
  -- Continuity of `P_op` is immediate from `hop_diff` + `S_q.hcont` + `continuous_neckDeformStage`!
  have hP_cont : Continuous P_op := by
    letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
    have hxq_cont : Continuous xq := by
      letI : TopologicalSpace (FloerStage T q q k δ 0) := FloerStage.standard T q q k δ 0
      exact Continuous.subtype_mk (FloerStage.continuous_includeData.comp (continuous_neckDeformStage P L hL)) hUq
    have hpull_cont : Continuous (fun τ : unitInterval => S_q.g.toTrivialization.pull S_q.D (xq τ)) :=
      S_q.hcont.comp hxq_cont
    have hdiff_cont : Continuous (fun τ : unitInterval => P_op τ - P_op 0) := by
      have heq : (fun τ : unitInterval => P_op τ - P_op 0) = fun τ =>
          embedY.comp ((S_q.g.toTrivialization.pull S_q.D (xq τ) -
            S_q.g.toTrivialization.pull S_q.D (xq 0)).comp restrictW) := funext hop_diff
      rw [heq]
      let Lpost : (S_q.g.W →L[ℝ] S_q.g.Y) →L[ℝ] (d₁.glued.W →L[ℝ] d₁.glued.Y) :=
        (ContinuousLinearMap.compL ℝ d₁.glued.W S_q.g.Y d₁.glued.Y embedY).comp
          ((ContinuousLinearMap.compL ℝ d₁.glued.W S_q.g.W S_q.g.Y).flip restrictW)
      exact Lpost.continuous.comp (hpull_cont.sub continuous_const)
    have heq2 : P_op = fun τ => (P_op τ - P_op 0) + P_op 0 := by ext τ w; simp
    rw [heq2]
    exact hdiff_cont.add continuous_const
  -- Endpoint operator equalities `P_op 0 = d₁.glued.op` and `P_op 1 = conjugated d₂.glued.op entry' exit'`
  have hP0_eq : P_op 0 = conjugated d₁.glued.op (ContinuousLinearEquiv.refl ℝ d₁.glued.W)
      (ContinuousLinearEquiv.refl ℝ d₁.glued.Y) := by
    ext w
    obtain ⟨ξ, hξ⟩ := d₁.glued.src.isRealization.exists_rep w
    obtain ⟨η₁, hη₁⟩ := d₁.glued.tgt.isRealization.exists_rep (d₁.glued.op w)
    obtain ⟨η₀, hη₀⟩ := d₁.glued.tgt.isRealization.exists_rep (P_op 0 w)
    have hD0_rel : (tgtM 0).rel (opM 0 (ΦM 0 w)) η₀ := by
      have h1 := hΨM 0 (P_op 0 w) η₀ hη₀
      have h2 : ΨM 0 (P_op 0 w) = opM 0 (ΦM 0 w) := by dsimp only [P_op, conjugated]; simp
      rw [h2] at h1
      have h3 : (fun y => (σt 0 y : T.E →L[ℝ] T.E).comp (η₀ y)) = η₀ := by ext y v; rw [hσt_zero y]; rfl
      rwa [h3] at h1
    have hΦ0_rel : (srcM 0).rel (ΦM 0 w) ξ := by
      have h1 := hΦM 0 w ξ hξ
      have h2 : (fun y => σs 0 y (ξ y)) = ξ := by ext y; rw [hσs_zero y]; rfl
      rwa [h2] at h1
    have hae := floerStageDeriv_local_eq d₁.glued.models (hmodM 0) Set.univ isOpen_univ
      (fun s _ => by rw [h0p]) (fun s _ => by rw [h0p]) (fun y _ => by rw [h0m])
      hξ hη₁ hΦ0_rel hD0_rel (Filter.Eventually.of_forall fun _ => rfl)
    have hae' : ∀ᵐ y : PlaneCoord, η₀ y = η₁ y := by
      simpa only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ] using hae
    exact tgt_eq_of_rep_ae d₁.glued.tgt hη₀ hη₁ hae'
  have hP1_eq : P_op 1 = conjugated d₂.glued.op entry' exit' := by
    ext w
    let w₂ : d₂.glued.W := entry'.symm w
    obtain ⟨ξ, hξ⟩ := d₂.glued.src.isRealization.exists_rep w₂
    obtain ⟨η₂, hη₂⟩ := d₂.glued.tgt.isRealization.exists_rep (d₂.glued.op w₂)
    obtain ⟨η₁, hη₁⟩ := d₁.glued.tgt.isRealization.exists_rep (P_op 1 w)
    have hΦ1_w : ΦM 1 w = compW₁ w₂ := by dsimp only [w₂, entry']; simp
    have hsrc1 : (srcM 1).rel (ΦM 1 w) ξ := by
      rw [hΦ1_w]; exact hcompW₁ w₂ ξ (src_rel_cast hx1_eq rfl rfl d₂.glued.src w₂ ξ hξ)
    have htgt1_lhs : (tgtM 1).rel (opM 1 (ΦM 1 w)) (fun y => (σt 1 y : T.E →L[ℝ] T.E).comp (η₁ y)) := by
      have h1 := hΨM 1 (P_op 1 w) η₁ hη₁
      have h2 : ΨM 1 (P_op 1 w) = opM 1 (ΦM 1 w) := by dsimp only [P_op, conjugated]; simp
      rwa [h2] at h1
    have htgt1_rhs : (tgtM 1).rel (compY₁ (d₂.glued.op w₂)) η₂ :=
      hcompY₁ (d₂.glued.op w₂) η₂ (tgt_rel_cast hx1_eq rfl rfl d₂.glued.tgt (d₂.glued.op w₂) η₂ hη₂)
    -- `opM 1 (ΦM 1 w) = compY₁ (d₂.glued.op w₂)` since both realize `(γ 1)` on `ξ`!
    have hae := floerStageDeriv_local_eq d₂.glued.models (hmodM 1) Set.univ isOpen_univ
      (fun s _ => by rw [h1p]) (fun s _ => by rw [h1p]) (fun y _ => by rw [h1m])
      hξ hη₂ hsrc1 htgt1_lhs (Filter.Eventually.of_forall fun _ => rfl)
    have hae' : ∀ᵐ y : PlaneCoord, (σt 1 y : T.E →L[ℝ] T.E).comp (η₁ y) = η₂ y := by
      simpa only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ] using hae
    have hcomp_eq : opM 1 (ΦM 1 w) = compY₁ (d₂.glued.op w₂) :=
      tgt_eq_of_rep_ae (tgtM 1) htgt1_lhs htgt1_rhs hae'
    calc P_op 1 w = (ΨM 1).symm (opM 1 (ΦM 1 w)) := rfl
      _ = (ΨM 1).symm (compY₁ (d₂.glued.op w₂)) := congrArg (ΨM 1).symm hcomp_eq
      _ = conjugated d₂.glued.op entry' exit' w := rfl
  have hfred_P : ∀ τ : unitInterval, fredholmCondition (P_op τ) := fun τ =>
    (mkConjugation' (opM τ) (ΦM τ).symm (ΨM τ).symm (hfredM τ)).fredholm
  let conj₁ := mkConjugation' d₁.glued.op (ContinuousLinearEquiv.refl ℝ d₁.glued.W)
    (ContinuousLinearEquiv.refl ℝ d₁.glued.Y) d₁.glued.fredholm
  let conj₂ := mkConjugation' d₂.glued.op entry' exit' d₂.glued.fredholm
  let pathP : Path (⟨conjugated d₁.glued.op (ContinuousLinearEquiv.refl ℝ d₁.glued.W)
      (ContinuousLinearEquiv.refl ℝ d₁.glued.Y), conj₁.fredholm⟩ : Locus d₁.glued.W d₁.glued.Y)
      (⟨conjugated d₂.glued.op entry' exit', conj₂.fredholm⟩ : Locus d₁.glued.W d₁.glued.Y) :=
    { toFun := fun τ => ⟨P_op τ, hfred_P τ⟩
      continuous_toFun := Continuous.subtype_mk hP_cont hfred_P
      source' := Subtype.ext hP0_eq
      target' := Subtype.ext hP1_eq }
  let dfam : FloerDataFamily d₁.glued d₂.glued d₁.glued.W d₁.glued.Y
      (ContinuousLinearEquiv.refl ℝ d₁.glued.W) (ContinuousLinearEquiv.refl ℝ d₁.glued.Y)
      entry' exit' (fun τ => (pathP τ).1) :=
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := Rglued
      stage := γ
      path_zero := h0p.symm
      map_zero := h0m.symm
      path_one := h1p.symm
      map_one := h1m.symm
      minWeight := δ
      minWeight_pos := m₁.stage.small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI : TopologicalSpace (FloerPair T p r) :=
          TopologicalSpace.generateFrom
            {s | FloerBasic (T := T) (p := p) (q := r) k δ (fun _ => Set.univ) 0 s}
        letI : TopologicalSpace (FloerStage T p r k δ Rglued) := FloerStage.standard T p r k δ Rglued
        exact continuous_induced_dom.comp (continuous_deformStage P hm hP)
      Ws := Ws
      normedWs := nWs
      spaceWs := sWs
      Ys := Ys
      normedYs := nYs
      spaceYs := sYs
      src := srcM
      tgt := tgtM
      op := opM
      models := hmodM
      Φ := ΦM
      Ψ := ΨM
      srcTransport := σs
      tgtTransport := σt
      srcTransport_zero := hσs_zero
      tgtTransport_zero := hσt_zero
      continuous_srcTransport := hfibre_cont.1
      continuous_tgtTransport := hfibre_cont.2
      src_rep := fun τ w ξ hξ0 => by
        have hξ_d1 : d₁.glued.src.rel w ξ := by
          obtain ⟨ξ', hξ'⟩ := d₁.glued.src.isRealization.exists_rep w
          have hΦ0' : (srcM 0).rel (ΦM 0 w) ξ' := by
            have h1 := hΦM 0 w ξ' hξ'
            have h2 : (fun y => σs 0 y (ξ' y)) = ξ' := by ext y; rw [hσs_zero y]; rfl
            rwa [h2] at h1
          have hae : ∀ᵐ y : PlaneCoord, ξ' y = ξ y := by
            have hsub := (srcM 0).isRealization.rel_add _ _ _ _ hΦ0'
              ((srcM 0).isRealization.rel_smul (-1) _ _ hξ0)
            have hn := (srcM 0).isRealization.norm_rep _ _ hsub
            rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
            have h0 := sourceSpace_ae_zero_of_nrm_zero (srcM 0).choice
              ((srcM 0).isRealization.rep_mem _ _ hsub) hn.symm
            filter_upwards [h0] with y hy
            simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
            exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
          have hmem_d1 : ξ ∈ (sourceSpace (x := d₁.glued.stage.includeData.1) d₁.glued.src.choice).sub :=
            (alongSet_congr (d₁.glued.src.isRealization.rep_mem w ξ' hξ') (hae.mono fun _ h => h.symm)).1
          exact d₁.glued.src.ae_rep w ξ' ξ hξ' hae hmem_d1
        exact hΦM τ w ξ hξ_d1
      tgt_rep := fun τ w η hη0 => by
        have hη_d1 : d₁.glued.tgt.rel w η := by
          obtain ⟨η', hη'⟩ := d₁.glued.tgt.isRealization.exists_rep w
          have hΨ0' : (tgtM 0).rel (ΨM 0 w) η' := by
            have h1 := hΨM 0 w η' hη'
            have h2 : (fun y => (σt 0 y : T.E →L[ℝ] T.E).comp (η' y)) = η' := by ext y v; rw [hσt_zero y]; rfl
            rwa [h2] at h1
          have hae : ∀ᵐ y : PlaneCoord, η' y = η y := by
            have hsub := (tgtM 0).isRealization.rel_add _ _ _ _ hΨ0'
              ((tgtM 0).isRealization.rel_smul (-1) _ _ hη0)
            have hn := (tgtM 0).isRealization.norm_rep _ _ hsub
            rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
            have h0 := targetSpace_ae_zero_of_nrm_zero (tgtM 0).choice
              ((tgtM 0).isRealization.rep_mem _ _ hsub) hn.symm
            filter_upwards [h0] with y hy
            simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
            exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
          have hmem_d1 : η ∈ (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub := by
            obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).1
              (d₁.glued.tgt.isRealization.rep_mem w η' hη')
            refine (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
            · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
              filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
            · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
            · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
          exact d₁.glued.tgt.ae_rep w η' η hη' hae hmem_d1
        exact hΨM τ w η hη_d1
      entry_rep := fun w ξ hξ => by
        have h1 := hΦM 0 w ξ hξ
        have h2 : (fun y => σs 0 y (ξ y)) = ξ := by ext y; rw [hσs_zero y]; rfl
        rwa [h2] at h1
      exit_rep := fun w η hη => by
        have h1 := hΨM 0 w η hη
        have h2 : (fun y => (σt 0 y : T.E →L[ℝ] T.E).comp (η y)) = η := by ext y v; rw [hσt_zero y]; rfl
        rwa [h2] at h1
      entry_rep' := hentry'_rep
      exit_rep' := hexit'_rep
      path_eq := fun _ => rfl }
  let tr : FloerTransport d₁.glued d₂.glued :=
    { W := d₁.glued.W
      Y := d₁.glued.Y
      entry := ContinuousLinearEquiv.refl ℝ d₁.glued.W
      exit := ContinuousLinearEquiv.refl ℝ d₁.glued.Y
      entry' := entry'
      exit' := exit'
      conj := conj₁
      conj' := conj₂
      path := pathP
      geometric := ⟨dfam⟩ }
  let F₀ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L :=
    { d₁ := d₁
      d₂ := d₂
      preglue₁ := hpre₁
      l2Full₁ := hl2₁
      preglue₂ := hpre₂
      l2Full₂ := hl2₂
      transport := tr
      dataFam := dfam
      weight_const := fun _ => rfl
      path_const := hpath_const
      map_agree_outside := hmap_out
      srcTransport_outside := hσs_out
      tgtTransport_outside := hσt_out }
  refine ⟨{
    F₀ := F₀
    d₁_path := h0p
    d₁_map := h0m
    d₂_path := h1p
    d₂_map := h1m
    restrictW := restrictW
    embedY := embedY
    restrictW_rep := hrestrictW
    embedY_rep := hembedY
    op_diff_factor := hop_diff
    entry_symm_rep := fun w ξ hξ => ?_ }⟩
  -- Prove `d₂.glued.src.rel (entry'.symm w) (σs 1 ξ)`!
  have hΦ1 : (srcM 1).rel (ΦM 1 w) (fun y => σs 1 y (ξ y)) := hΦM 1 w ξ hξ
  have h2 : ΦM 1 w = compW₁ (entry'.symm w) := by dsimp only [entry']; simp
  rw [h2] at hΦ1
  obtain ⟨ξ₂, hξ₂⟩ := d₂.glued.src.isRealization.exists_rep (entry'.symm w)
  have hcomp_rel : (srcM 1).rel (compW₁ (entry'.symm w)) ξ₂ :=
    hcompW₁ (entry'.symm w) ξ₂ (src_rel_cast hx1_eq rfl rfl d₂.glued.src (entry'.symm w) ξ₂ hξ₂)
  have hae : ∀ᵐ y : PlaneCoord, ξ₂ y = σs 1 y (ξ y) := by
    have hsub := (srcM 1).isRealization.rel_add _ _ _ _ hcomp_rel
      ((srcM 1).isRealization.rel_smul (-1) _ _ hΦ1)
    have hn := (srcM 1).isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := sourceSpace_ae_zero_of_nrm_zero (srcM 1).choice
      ((srcM 1).isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with y hy
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have hmem : (fun y => σs 1 y (ξ y)) ∈ (sourceSpace (x := d₂.glued.stage.includeData.1) d₂.glued.src.choice).sub :=
    (alongSet_congr (d₂.glued.src.isRealization.rep_mem _ _ hξ₂) (hae.mono fun _ h => h.symm)).1
  exact d₂.glued.src.ae_rep (entry'.symm w) ξ₂ (fun y => σs 1 y (ξ y)) hξ₂ hae hmem

end QFactoredConstruction

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
