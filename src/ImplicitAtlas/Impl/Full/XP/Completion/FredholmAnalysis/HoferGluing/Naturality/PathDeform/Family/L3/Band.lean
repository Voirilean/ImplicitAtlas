import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Point
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrap

/-! On a fixed support band the comparison maps between two trivializations
of the same geometric family act continuously, also on moving vectors. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult (entries)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold

section Band
variable {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (m : FloerTargetModel x Y)

def band (R : ℝ) : Submodule ℝ Y where
  carrier := {a | ∃ η : FloerForms x.raw, m.rel a η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0}
  zero_mem' := by
    obtain ⟨η,hη⟩ := m.isRealization.exists_rep 0
    exact ⟨0, by simpa using m.isRealization.rel_smul 0 _ _ hη, fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨α,ha,hα⟩ ⟨β,hb,hβ⟩
    refine ⟨α + β, m.isRealization.rel_add _ _ _ _ ha hb, fun y hy => ?_⟩
    rw [Pi.add_apply, hα y hy, hβ y hy, add_zero]
  smul_mem' := by
    rintro c _ ⟨α,ha,hα⟩
    refine ⟨c • α, m.isRealization.rel_smul c _ _ ha, fun y hy => ?_⟩
    rw [Pi.smul_apply, hα y hy, smul_zero]

theorem ae_tendsto_fast {w : ℕ → Y} {a : Y} {η : ℕ → FloerForms x.raw} {α : FloerForms x.raw}
    (hw : ∀ j, m.rel (w j) (η j)) (ha : m.rel a α)
    (h : ∀ j, ‖w j - a‖ ≤ (1/2 : ℝ)^j) (d : Fin 2) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun j => η j y (planeDir d)) atTop (𝓝 (α y (planeDir d))) := by
  have hsub j := FloerOperatorBound.target_sub m (hw j) ha
  have ht := (Seminorm.alongSeminorm x m.choice (x.raw.k - 1)).2.2.2
    (fun j y => (η j - α) y (planeDir d))
    (fun j => (mem_targetCarrier_iff.1 (m.isRealization.rep_mem _ _ (hsub j))).2.2 d)
    (fun j => (targetNorm_component m.choice (η j - α) d).trans
      ((m.isRealization.norm_rep _ _ (hsub j)).symm.le.trans (h j)))
  filter_upwards [ht] with y hy
  simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using
    hy.add (tendsto_const_nhds (x := α y (planeDir d)))

theorem band_closed (R : ℝ) : IsClosed (band m R : Set Y) := by
  haveI : T2Space x.raw.target.E := t2Space_of_normed
  rw [← closure_subset_iff_isClosed]
  intro a ha
  obtain ⟨α,hα⟩ := m.isRealization.exists_rep a
  choose u hu h using fun n : ℕ => Metric.mem_closure_iff.1 ha ((1/2 : ℝ)^n) (by positivity)
  choose η hη hs using fun i => (show ∃ β, m.rel (u i) β ∧
    ∀ y : PlaneCoord, R ≤ |y 1| → β y = 0 from hu i)
  have hlim := ae_tendsto_fast m hη hα (fun n => by
    rw [← dist_eq_norm, dist_comm]; exact (h n).le)
  let ζ : FloerForms x.raw := fun y => if R ≤ |y 1| then 0 else α y
  have hz : AEEqOnPlane α ζ := by
    filter_upwards [hlim 0, hlim 1] with y h0 h1
    by_cases hy : R ≤ |y 1|
    · simp only [ζ, if_pos hy]
      have he : ∀ d : Fin 2, α y (planeDir d) = 0 := by
        intro d
        have hv : Tendsto (fun j => η j y (planeDir d)) atTop (𝓝 (α y (planeDir d))) := by
          fin_cases d
          · exact h0
          · exact h1
        have hzero : ∀ j, η j y (planeDir d) = 0 := fun j => by rw [hs _ y hy]; rfl
        exact tendsto_nhds_unique hv (tendsto_const_nhds.congr (fun j => (hzero j).symm))
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
        ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [hv, map_add, _root_.map_smul, _root_.map_smul, he, he, smul_zero, smul_zero, add_zero]
      rfl
    · simp only [ζ, if_neg hy]
  exact ⟨ζ, targetModel_rel_of_ae m hα hz, fun y hy => if_pos hy⟩

end Band

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₂ : FloerModelledDatum T p q k δ}
  {t₁ t₂ : FloerTransport m₁ m₂}
  {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
    (fun s => (t₁.path s).1)}
  {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
    (fun s => (t₂.path s).1)}

private lemma sameStage_b_patch_cont
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) (P : FloerPatch (F₁.stage s₀).includeData.1.raw) (s : Interval) :
    ContinuousOn (fun y => entries P.dim P.dim
      (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y)) P.region := by
  let baseT : T.M := P.base
  have hcb := C.continuousOn_bAt hmap s₀ baseT
  have hmap_s : MapsTo (fun y : PlaneCoord => (s, y)) P.region
      {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I baseT).source} := fun y hy =>
    P.inPatch (subset_closure hy)
  have hcomp1 : ContinuousOn (fun y : PlaneCoord =>
      floerFibreCoord baseT baseT (floerPoint (F₁.stage s₀).map y)
        (floerPoint (F₁.stage s₀).map y) (C.bAt s₀ s y : T.E →L[ℝ] T.E)) P.region :=
    hcb.comp (continuous_const.prod_mk continuous_id).continuousOn hmap_s
  have hlin : Continuous (fun M : T.E →L[ℝ] T.E =>
      P.frame.toContinuousLinearMap.comp (M.comp P.frame.symm.toContinuousLinearMap)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖P.frame.toContinuousLinearMap‖₊ * ‖P.frame.symm.toContinuousLinearMap‖₊) fun M₁ M₂ => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
        NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
      calc ‖P.frame.toContinuousLinearMap.comp ((M₁ - M₂).comp P.frame.symm.toContinuousLinearMap)‖
          ≤ ‖P.frame.toContinuousLinearMap‖ * ‖(M₁ - M₂).comp P.frame.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P.frame.toContinuousLinearMap‖ * (‖M₁ - M₂‖ * ‖P.frame.symm.toContinuousLinearMap‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖P.frame.toContinuousLinearMap‖ * ‖P.frame.symm.toContinuousLinearMap‖) * ‖M₁ - M₂‖ := by ring).continuous
  have hmat : ContinuousOn (fun y => patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) P.region :=
    hlin.comp_continuousOn hcomp1
  refine continuousOn_pi.mpr fun p => ?_
  have hent : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) => entries P.dim P.dim M p) := by
    have h1 : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) =>
        M (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ (Fin P.dim → ℝ)
        (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ) : Fin P.dim → ℝ)).continuous
    exact (continuous_apply (finProdFinEquiv.symm p).2).comp h1
  exact hent.comp_continuousOn hmat


theorem comparison_tendsto (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (a : unitInterval) (v : t₁.Y)
    (hv : F₁.Ψ a v ∈ compactSupportTarget (F₁.tgt a)) :
    Tendsto (fun s => C.B s v) (𝓝 a) (𝓝 (C.B a v)) := by
  haveI : CompleteSpace (F₁.Ys a) :=
    (UniformEquiv.mk (F₁.Ψ a).toEquiv (F₁.Ψ a).toContinuousLinearMap.uniformContinuous
      (F₁.Ψ a).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp t₁.completeY
  have h := tendsto_target_of_local_matrix_tendsto (F₁.tgt a) (C.B_at a) (C.bAt a)
    (C.B_at_rep a) (sameStage_b_patch_cont C hmap a) (bAt_patch_tendsto C hmap a) hv
  have h' := ((F₂.Ψ a).symm.continuous.comp (C.f a).continuous).continuousAt.tendsto.comp h
  simpa only [Function.comp_def, SameStageComparison.B_at, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
    SameStageComparison.B] using h'

private theorem continuous_on_moving {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (P : unitInterval → X →L[ℝ] Y) (h : ∀ x, Continuous (fun s => P s x))
    {u : unitInterval → X} (hu : Continuous u) : Continuous fun s => P s (u s) := by
  have hbound : ∀ x, ∃ C, ∀ s, ‖P s x‖ ≤ C := by
    intro x
    obtain ⟨C,hC⟩ := (isCompact_range (h x).norm).bddAbove
    exact ⟨C, fun s => hC (Set.mem_range_self s)⟩
  obtain ⟨M,hM⟩ := banach_steinhaus hbound
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hzero : Tendsto (fun s => P s (u s - u a)) (𝓝 a) (𝓝 0) := by
    have hlim : Tendsto (fun s => M * ‖u s - u a‖) (𝓝 a) (𝓝 0) := by
      have h' : Continuous fun s => M * ‖u s - u a‖ := by fun_prop
      have hh := (h'.continuousAt (x := a)).tendsto
      simp only [sub_self, norm_zero, mul_zero] at hh
      exact hh
    refine squeeze_zero_norm' (Eventually.of_forall fun s => ?_) hlim
    exact ((P s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using
    hzero.add ((h (u a)).continuousAt (x := a)).tendsto

theorem comparison_moving (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (R : ℝ) {u : unitInterval → t₁.Y} (hu : Continuous u)
    (hs : ∀ s, F₁.Ψ 0 (u s) ∈ band (F₁.tgt 0) R) :
    Continuous fun s => C.B s (u s) := by
  let E := band (F₁.tgt 0) R
  haveI : CompleteSpace (F₁.Ys 0) := (datum t₁ F₁ 0).completeY
  haveI : CompleteSpace E := (band_closed (F₁.tgt 0) R).completeSpace_coe
  let Q := (F₁.Ψ 0).symm.toContinuousLinearMap.comp E.subtypeL
  let P := fun s => (C.B s).toContinuousLinearMap.comp Q
  have hP : ∀ x, Continuous (fun s => P s x) := by
    intro x
    refine continuous_iff_continuousAt.2 fun a => comparison_tendsto C hmap a (Q x) ?_
    obtain ⟨η,hη,hR⟩ := x.property
    have e : F₁.Ψ 0 (Q x) = (x : F₁.Ys 0) := (F₁.Ψ 0).apply_symm_apply _
    rw [← e] at hη
    refine ⟨_, F₁.tgt_rep a _ _ hη, R, fun y hy => ?_⟩
    rw [hR y hy, ContinuousLinearMap.comp_zero]
  let w : unitInterval → E := fun s => ⟨F₁.Ψ 0 (u s), hs s⟩
  have hw : Continuous w := ((F₁.Ψ 0).continuous.comp hu).subtype_mk _
  have he : (fun s => C.B s (u s)) = fun s => P s (w s) := by
    funext s
    change _ = C.B s ((F₁.Ψ 0).symm (F₁.Ψ 0 (u s)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact continuous_on_moving P hP hw

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
