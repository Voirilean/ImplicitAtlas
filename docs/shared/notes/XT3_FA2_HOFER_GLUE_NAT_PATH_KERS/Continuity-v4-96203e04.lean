import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalInner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Detection


/-! ## Evaluation -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open Metric

/-- Point evaluation agrees a.e. with every source representative. -/
theorem pointEval_rep {x : FloerOperatorDatum} {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (m : FloerSourceModel x W) {w : W} {ξ : FloerAlong x.raw}
    (hξ : m.rel w ξ) : ∀ᵐ y : PlaneCoord, ξ y = pointEval m y w := by
  have hae : ∀ᵐ z : PlaneCoord, ξ z = pointEval m z w := by
    have hloc : ∀ y : PlaneCoord, ∃ U : Set PlaneCoord, IsOpen U ∧ y ∈ U ∧
        ∀ᵐ z ∂(volume.restrict U), ξ z = pointEval m z w := by
      intro y
      let P := (canonicalPatch x y).1
      let hy := (canonicalPatch x y).2
      refine ⟨P.region, P.isOpen_region, hy, ?_⟩
      have hspec := Classical.choose_spec (exists_continuous_patch_rep m P w)

      filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet, hspec.2 ξ hξ] with z hz hze
      have hzsrc : x.raw.liftMap z ∈ (extChartAt x.raw.target.I P.base).source :=
        P.inPatch (subset_closure hz)
      have ht := pointEval_in_patch m P hz w
      rw [patchPointEval_apply] at ht
      unfold FloerPatch.expr at hze
      have h1 := P.frame.injective (hze.trans ht.symm)
      have h2 := congrArg (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I
        (extChartAt x.raw.target.I P.base).symm
        (extChartAt x.raw.target.I P.base (x.raw.liftMap z))) h1
      have hid := mfderiv_extChartAt_symm_comp' (T := x.raw.target) P.base (x.raw.liftMap z) hzsrc
      rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,hid] at h2
      exact h2
    choose U hUo hyU hUae using hloc
    have hnull_ball : ∀ N : ℕ, volume (closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ pointEval m z w}) = 0 := by
      intro N
      obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : PlaneCoord) N).elim_finite_subcover U hUo
        (fun z _ => Set.mem_iUnion.mpr ⟨z, hyU z⟩)
      have hsub : closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ pointEval m z w} ⊆ ⋃ y ∈ s, (U y ∩ {z | ξ z ≠ pointEval m z w}) := by
        rintro z ⟨hzB, hz0⟩
        obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hs hzB)
        exact Set.mem_iUnion₂.mpr ⟨y, hy, hzy, hz0⟩
      refine measure_mono_null hsub (measure_biUnion_null_iff s.countable_toSet |>.mpr fun y _ => ?_)
      have h := hUae y
      rw [ae_iff, Measure.restrict_apply' (hUo y).measurableSet] at h
      simpa only [Set.inter_comm] using h
    have hnull : volume {z : PlaneCoord | ξ z ≠ pointEval m z w} = 0 := by
      have hsub : {z : PlaneCoord | ξ z ≠ pointEval m z w} ⊆ ⋃ N : ℕ, (closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ pointEval m z w}) := by
        intro z hz
        obtain ⟨N, hN⟩ := exists_nat_ge (dist z 0)
        exact Set.mem_iUnion.mpr ⟨N, mem_closedBall.mpr hN, hz⟩
      exact measure_mono_null hsub (measure_iUnion_null hnull_ball)
    exact ae_iff.mpr hnull

  exact hae
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

theorem continuous_fibre_value (hc : ∀ s, (F.stage s).map = (F.stage 0).map)
    (y : PlaneCoord) (f : unitInterval → T.E) (hf : Continuous f) :
    Continuous (fun s => F.srcTransport s y (f s)) := by
  let x := floerPoint (F.stage 0).map y
  have hx : x ∈ (extChartAt T.I x).source := mem_extChartAt_source _
  have h := (F.continuous_srcTransport x x).comp_continuous
    (continuous_id.prod_mk (continuous_const (y := y))) (fun s => by
      change x ∈ _ ∧ floerPoint (F.stage s).map y ∈ _
      rw [hc s]; exact ⟨hx,hx⟩)
  simp only [Function.comp_apply,id_eq] at h
  have hmap (s : unitInterval) : floerPoint (F.stage s).map y = x := by rw [hc s]
  change Continuous (fun s => floerFibreCoord x x x (floerPoint (F.stage s).map y)
    (F.srcTransport s y).toContinuousLinearMap) at h
  simp only [hmap] at h
  let d : T.E →L[ℝ] T.E := mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) x
  let e : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm (extChartAt T.I x x)
  have hid : e.comp d = ContinuousLinearMap.id ℝ T.E :=
    mfderiv_extChartAt_symm_comp' (T := T) x x hx
  have ht := e.continuous.comp (h.clm_apply (d.continuous.comp hf))
  apply ht.congr
  intro s
  change e (d (F.srcTransport s y (e (d (f s))))) = _
  have he (v : T.E) : e (d v) = v := DFunLike.congr_fun hid v
  rw [he,he]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Upgrade -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

theorem compact_zero {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : E →L[ℝ] Y) (hf : FiniteDimensional ℝ (operatorKernel A))
    (hs : ∃ Q, SplitBy A Q) (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1)
    (hzero : Tendsto (fun n => A (x n)) atTop (𝓝 0)) :
    ∃ (y : E) (φ : ℕ → ℕ), A y = 0 ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  obtain ⟨Q,hQ⟩ := hs
  let P := project A Q
  have hP (v : E) : A (P v) = 0 := by
    change A (v - Q (A v)) = 0
    rw [map_sub,hQ,sub_self]
  let b : ℕ → operatorKernel A := fun n => ⟨P (x n), hP _⟩
  haveI : FiniteDimensional ℝ (operatorKernel A) := hf
  haveI : FirstCountableTopology (operatorKernel A) := UniformSpace.firstCountableTopology _
  have hb (n : ℕ) : b n ∈ Metric.closedBall (0 : operatorKernel A) ‖P‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (P.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n))
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall (0 : operatorKernel A) ‖P‖).tendsto_subseq hb
  refine ⟨y.1,φ,y.2,hφ,?_⟩
  have hr := (Q.continuous.tendsto 0).comp (hzero.comp hφ.tendsto_atTop)
  rw [map_zero] at hr
  have hsum := (continuous_subtype_val.tendsto y |>.comp hy).add hr
  rw [add_zero] at hsum
  refine hsum.congr (fun n => ?_)
  change x (φ n) - Q (A (x (φ n))) + Q (A (x (φ n))) = x (φ n)
  exact sub_add_cancel _ _


theorem compact_fredholm (D : FloerModelledDatum T p q k δ) (hpre : FloerGluingPreglue)
    (x : ℕ → D.W) (hx : ∀ n, ‖x n‖ ≤ 1)
    (ht : Tendsto (fun n => D.op (x n)) atTop (𝓝 0)) :
    ∃ (y : D.W) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  obtain ⟨C⟩ := hpre.2 D
  let B : Aux C.n →L[ℝ] D.Y :=
    letI : T2Space (Aux C.n) := t2Space_of_normed
    C.L.toContinuousLinearMap
  let A := B.comp (ContinuousLinearMap.fst ℝ _ D.W) + D.op.comp (ContinuousLinearMap.snd ℝ (Aux C.n) _)
  haveI := D.completeW
  haveI := D.completeY
  have hf : FiniteDimensional ℝ (operatorKernel A) := stabilized_finite D.op C.L D.fredholm
  have hs : ∃ Q, SplitBy A Q := exists_right_inverse D.op D.fredholm C.L C.surj
  have hz : Tendsto (fun n => A (0,x n)) atTop (𝓝 0) :=
    ht.congr fun n => by change D.op (x n) = B 0 + D.op (x n); rw [map_zero,zero_add]
  obtain ⟨y,φ,_,hs,h⟩ := compact_zero A hf hs (fun n => (0,x n))
    (fun n => by rw [Prod.norm_def,norm_zero];exact max_le zero_le_one (hx n)) hz
  exact ⟨y.2,φ,hs,h.snd_nhds⟩

theorem strong_of_evaluations (D : FloerModelledDatum T p q k δ) (hpre : FloerGluingPreglue)
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (u : unitInterval → D.W)
    (a : unitInterval) (hA : ContinuousAt A a) (ha : A a = D.op)
    (hu : ContinuousAt (fun s => A s (u s)) a)
    (he : ∀ s : ℕ → unitInterval, Tendsto s atTop (𝓝 a) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => pointEval D.src y (u (s n))) atTop
        (𝓝 (pointEval D.src y (u a)))) :
    ContinuousAt u a := by
  by_contra hn
  rw [Metric.continuousAt_iff] at hn
  push_neg at hn
  obtain ⟨ε,hε,hn⟩ := hn
  let e : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  choose s hs hs' using fun n => hn (e n) (by unfold e; positivity)
  have ht : Tendsto s atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let v := fun n => u (s n) - u a
  have hv (n : ℕ) : ε ≤ ‖v n‖ := by simpa only [dist_eq_norm] using hs' n
  let r := fun n => ‖v n‖⁻¹
  let x := fun n => r n • v n
  have hx (n : ℕ) : ‖x n‖ = 1 := by
    rw [show x n = r n • v n from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hε.trans_le (hv n)).ne'
  have hsmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℕ → E) (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => r n • f n) atTop (𝓝 0) := by
    have hb := hf.norm.const_mul ε⁻¹
    rw [norm_zero,mul_zero] at hb
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hb)
    intro n
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hε (hv n)) (norm_nonneg _)
  have hc : ContinuousAt (fun s => A s (u a)) a := by
    exact (show Continuous (fun f : D.W →L[ℝ] D.Y => f (u a)) from
      continuous_id.clm_apply continuous_const).continuousAt.comp hA
  have h1 := (hu.tendsto.comp ht).sub (hc.tendsto.comp ht)
  rw [sub_self] at h1
  have h2 : Tendsto (fun n => A (s n) (x n)) atTop (𝓝 0) :=
    (hsmall _ h1).congr fun n => by simp only [Function.comp_apply,x,v,_root_.map_smul,map_sub]
  have h3 : Tendsto (fun n => (A a - A (s n)) (x n)) atTop (𝓝 0) := by
    have hb := (tendsto_const_nhds (x := A a) |>.sub (hA.tendsto.comp ht)).norm
    rw [sub_self,norm_zero] at hb
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hb)
    intro n
    simpa only [hx,mul_one] using (A a - A (s n)).le_opNorm (x n)
  have hz : Tendsto (fun n => D.op (x n)) atTop (𝓝 0) := by
    rw [←ha]
    simpa only [ContinuousLinearMap.sub_apply,sub_add_cancel,add_zero] using h3.add h2
  obtain ⟨w,φ,hφ,hw⟩ := compact_fredholm D hpre x (fun n => (hx n).le) hz
  haveI : T2Space ℝ := t2Space_of_normed
  haveI : T2Space T.E := t2Space_of_normed
  haveI : T2Space D.stage.includeData.1.raw.target.E := t2Space_of_normed
  have hnorm : ‖w‖ = 1 := tendsto_nhds_unique hw.norm
    (tendsto_const_nhds.congr fun n => (hx (φ n)).symm)
  obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep w
  have hae : AEEqOnPlane ξ 0 := by
    filter_upwards [he s ht,pointEval_rep D.src hξ] with y hy hξy
    have hlim := hy.sub_const (pointEval D.src y (u a))
    rw [sub_self] at hlim
    have hh : Tendsto (fun n => pointEval D.src y (x n)) atTop (𝓝 0) :=
      (hsmall _ hlim).congr fun n => by simp only [x,v,map_sub,_root_.map_smul]
    exact hξy.trans (tendsto_nhds_unique ((pointEval D.src y).continuous.tendsto w |>.comp hw)
      (hh.comp hφ.tendsto_atTop))
  have hw0 := D.src.rel_injective (sourceModel_rel_of_ae _ hξ hae)
    (show D.src.rel 0 0 by simpa using D.src.isRealization.rel_smul 0 _ _ hξ)
  rw [hw0,norm_zero] at hnorm
  exact zero_ne_one hnorm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Trace -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def Physical (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (w : t.W) (s : unitInterval) (y : PlaneCoord) : T.E :=
  F.srcTransport s y (pointEval (F.src 0) y (F.Φ 0 w))

theorem physical_rel (w : t.W) (s : unitInterval) :
    (F.src s).rel (F.Φ s w) (Physical F w s) := by
  obtain ⟨ξ,hξ⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
  apply sourceModel_rel_of_ae _ (F.src_rep s _ _ hξ)
  filter_upwards [pointEval_rep (F.src 0) hξ] with y hy
  simp only [Physical,hy]
  rfl

theorem physical_cont (hc : ∀ s, (F.stage s).map = (F.stage 0).map)
    (w : unitInterval → t.W) (hw : Continuous w) (y : PlaneCoord) :
    Continuous (fun s => Physical F (w s) s y) :=
  continuous_fibre_value (F := F) hc y _
    ((pointEval (F.src 0) y).continuous.comp ((F.Φ 0).continuous.comp hw))

private theorem compare_equation {d : ℝ} {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k d R') (hp : S.path = S'.path) (hm : S.map = S'.map)
    (C : FloerConnectionData S'.includeData.1.raw) :
    ∃ C' : FloerConnectionData S.includeData.1.raw, ∀ ξ η,
      FloerWeakEquation C' .trajectory ξ η ↔ FloerWeakEquation C .trajectory ξ η := by
  cases S
  cases S'
  dsimp only at hp hm
  subst hp
  subst hm
  exact ⟨⟨C.lc,C.smooth,C.changes,C.symmetric,C.metric⟩,fun _ _ =>
    ⟨fun h P => h ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩,
     fun h P => h ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩⟩⟩


def HasBand (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (w : unitInterval → t.W) : Prop :=
  ∃ R η, Supported (T := T) R η ∧
    ∀ s, (F.tgt s).rel (F.Ψ s ((t.path s).1 (w s))) (η s)

theorem trace_cont (hpre : FloerGluingPreglue) (hc : ∀ s, (F.stage s).map = (F.stage 0).map)
    (w : unitInterval → t.W) (hw : Continuous w) (hband : HasBand F w)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ F.minWeight) (a : unitInterval) :
    ∃ (D : FloerModelledDatum T p q k d) (u : unitInterval → D.W),
      D.stage.map = (F.stage 0).map ∧ D.stage.path = (F.stage a).path ∧
      (∀ s, D.src.rel (u s) (Physical F (w s) s)) ∧ ContinuousAt u a := by
  obtain ⟨O,hO,hv⟩ := regular_view F hd hd' (fun s t => (hc s).trans (hc t).symm) a
  obtain ⟨γ,hγ,h0,he,hγO,ρ,hρ,hid⟩ := localize a hO
  obtain ⟨d',D,σ,hdd,hp,hm,hσ,⟨R,X,A,hX,hX',hA,hA'⟩,hstab⟩ := hv γ hγ h0 he hγO
  subst d'
  have hD (s : unitInterval) : (F.stage s).map = D.stage.map :=
    (hc s).trans (hm.trans (hc _)).symm
  choose u hu using fun s => source_transfer (datum t F s) D (hD s)
    (hd'.trans (F.minWeight_le s)) _ _ (physical_rel (F := F) (w s) s)
  refine ⟨D,u,hm.trans (hc _),by rw [←h0];exact hp,hu,?_⟩
  let s₀ := ρ a
  have hs : γ s₀ = γ 0 := hid.self_of_nhds.trans h0.symm
  have hA₀ : A s₀ = D.op := by
    have hpush (η : Form T) : push (σ s₀) η = η := by
      funext y
      ext v
      change (σ s₀ y).toContinuousLinearMap (η y v) = η y v
      rw [hσ,hs]
      let J := (F.stage (γ 0)).path.J (y 1)
      let x := floerPoint (F.stage (γ 0)).map y
      let j : T.E →L[ℝ] T.E := J.endo x
      have hsq : j (j (η y v)) = -(η y v) := J.sq x (η y v)
      change (1/2 : ℝ) • (η y v - j (j (η y v))) = η y v
      rw [hsq,sub_neg_eq_add,smul_add,← add_smul]
      norm_num
    ext x
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep x
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (A s₀ x)
    obtain ⟨C,hC⟩ := hA' s₀
    obtain ⟨C',hC'⟩ := compare_equation D.stage (X s₀) (by rw [hp,hX,hs]) ((hD (γ s₀)).symm.trans (hX' s₀).symm) C
    have hx := (hC x ξ η hξ hη).2
    rw [hpush η] at hx
    exact D.tgt.rel_injective hη ((D.models.2 C' x ξ hξ η
      (D.tgt.isRealization.rep_mem _ _ hη)).mpr ((hC' ξ η).mpr hx))
  obtain ⟨B,η,hB,hη⟩ := hband
  have hηc : Carries F γ (η ∘ γ) :=
    ⟨(fun s => (t.path s).1 (w s)) ∘ γ,
      (((continuous_subtype_val.comp t.path.continuous).clm_apply hw).comp hγ),fun s => hη _⟩
  obtain ⟨v,hv,hv'⟩ := (hstab B (η ∘ γ) (fun s => hB _)).mp hηc
  have heq (s : unitInterval) : A s (u (γ s)) = v s := by
    obtain ⟨α,hα⟩ := D.tgt.isRealization.exists_rep (A s (u (γ s)))
    obtain ⟨C,hC⟩ := hA' s
    obtain ⟨C',hC'⟩ := compare_equation (F.stage (γ s)) (X s) (hX s).symm (hX' s).symm C
    have hh := hη (γ s)
    rw [F.path_eq,conjugated_apply,ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    have huniq := floerWeakEquation_unique_ae C ((D.src.choice.tube true).frame (0 : FloerTime)).symm
      (hC _ _ _ (hu _) hα).2 ((hC' _ _).mp ((F.models (γ s)).weak C' (physical_rel _ _) hh))
    refine D.tgt.rel_injective (targetModel_rel_of_ae _ hα ?_) (hv' s)
    filter_upwards [huniq] with y hy
    ext z
    have hyy := congrArg (fun f : PlaneCoord →L[ℝ] T.E => f z) hy
    apply (σ s y).injective
    change σ s y (α y z) = η (γ s) y z at hyy
    change σ s y (α y z) = σ s y ((σ s y).symm (η (γ s) y z))
    rw [ContinuousLinearEquiv.apply_symm_apply,hyy]
  have hstrong : ContinuousAt (u ∘ γ) s₀ := by
    apply strong_of_evaluations D hpre A _ _ hA.continuousAt hA₀
    · rw [show (fun s => A s ((u ∘ γ) s)) = v from funext heq]; exact hv.continuousAt
    intro s ht
    filter_upwards [pointEval_rep D.src (hu (γ s₀)),ae_all_iff.mpr
      (fun n => pointEval_rep D.src (hu (γ (s n))))] with y hy hy'
    simp only [Function.comp_apply,← hy,← hy']
    exact ((physical_cont (F := F) hc w hw y).comp hγ).continuousAt.tendsto.comp ht
  have hloc : ∀ᶠ s in 𝓝 a, ((u ∘ γ) ∘ ρ) s = u s := by
    filter_upwards [hid] with s h
    simp [h]
  exact (hstrong.comp (hρ.continuousAt (x := a))).congr hloc

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Band -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

theorem hasBand_of_neg (w : unitInterval → t.W) (b : unitInterval → t.Y)
    (R : ℝ) (hb : ∀ s, b s + (t.path s).1 (w s) = 0)
    (hR : ∀ s, ∃ η : Form T, (F.tgt s).rel (F.Ψ s (b s)) η ∧
      ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) : HasBand F w := by
  choose η hη h using hR
  refine ⟨R,fun s => -η s,?_,?_⟩
  · intro s y hy
    simp [h s y hy]
  intro s
  have hneg := (F.tgt s).isRealization.rel_smul (-1:ℝ) _ _ (hη s)
  rw [neg_one_smul,neg_one_smul,← map_neg,← eq_neg_of_add_eq_zero_right (hb s)] at hneg
  exact hneg

theorem broken_band (U : UniformCompactStab t F)
    (x : unitInterval → Aux U.n × t.W)
    (hx : ∀ s, U.L (x s).1 + (t.path s).1 (x s).2 = 0) :
    HasBand F (fun s => (x s).2) :=
  hasBand_of_neg _ (fun s => U.L (x s).1) U.R_supp hx
    (fun s => supported_rep U s (x s).1)

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

open Local

theorem glued_band {L : ℝ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    {F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun s => (t₃.path s).1)}
    (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)
    (x : unitInterval → Aux (U₁.n + U₂.n) × t₃.W)
    (hx : ∀ s, H.L₃ s (x s).1 + (t₃.path s).1 (x s).2 = 0) :
    HasBand F₃ (fun s => (x s).2) := by
  let R := max U₁.R_supp U₂.R_supp + |L|
  apply hasBand_of_neg _ (fun s => H.L₃ s (x s).1) R hx
  intro s
  obtain ⟨⟨a,b⟩,he⟩ := (auxJoinEquiv U₁.n U₂.n).surjective (x s).1
  change Fin.append a b = _ at he
  obtain ⟨η,hη,hηs⟩ := supported_rep U₁ s a
  obtain ⟨ζ,hζ,hζs⟩ := supported_rep U₂ s b
  rw [← he]
  refine ⟨_,H.glued_rel s a b η ζ hη hζ,?_⟩
  intro y hy
  have h1 : U₁.R_supp ≤ |(y - !₂[0,L]) 1| := by
    change U₁.R_supp ≤ |y 1 - L|
    have hb := abs_add_le (y 1 - L) L
    rw [sub_add_cancel] at hb
    unfold R at hy
    linarith [le_max_left U₁.R_supp U₂.R_supp]
  have h2 : U₂.R_supp ≤ |(y + !₂[0,L]) 1| := by
    change U₂.R_supp ≤ |y 1 + L|
    have hb := abs_sub (y 1 + L) L
    rw [add_sub_cancel_right] at hb
    unfold R at hy
    linarith [le_max_right U₁.R_supp U₂.R_supp]
  simp only [hηs _ h1,hζs _ h2,smul_zero,add_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Graph -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open ImplicitAtlas.Full.EL.FloerGluingAssoc
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

/-- The same narrow cutoff interpreted on any fixed models with compatible
maps is continuous. Point evaluations close its graph independently of
all multiplier norm estimates. -/
theorem narrow_clm {r : FloerEnd T}
    (D : FloerModelledDatum T p q k δ) (Z : FloerModelledDatum T q r k δ)
    (G : FloerModelledDatum T p r k δ)
    (R : ℕ) (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt Z R)
    (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (hm : ShiftMap D.stage.map G.stage.map true c L)
    (hm' : ShiftMap Z.stage.map G.stage.map false c L) :
    ∃ P : D.W × Z.W →L[ℝ] G.W,
      ∀ (u : D.W) (w : Z.W) (ξ ζ : PlaneCoord → T.E), D.src.rel u ξ → Z.src.rel w ζ →
        G.src.rel (P (u,w)) (narrow true L ξ + narrow false L ζ) := by
  haveI := D.completeW
  haveI := Z.completeW
  haveI := G.completeW
  let E := D.W × Z.W
  let W₃ := G.W
  haveI : T2Space T.E := t2Space_of_normed
  let a : PlaneCoord → (D.W →L[ℝ] T.E) := pointEval D.src
  let b : PlaneCoord → (Z.W →L[ℝ] T.E) := pointEval Z.src
  let A : PlaneCoord → (E →L[ℝ] T.E) := fun y =>
    floerCut (orient true (y 1)) • (a (y-axial true L)).comp
      (ContinuousLinearMap.fst ℝ D.W Z.W) +
    floerCut (orient false (y 1)) • (b (y-axial false L)).comp
      (ContinuousLinearMap.snd ℝ D.W Z.W)
  let B : PlaneCoord → (G.W →L[ℝ] T.E) := pointEval G.src
  let Graph : E × W₃ → Prop := fun x => ∀ᵐ y : PlaneCoord, B y x.2 = A y x.1
  have hiff (u : D.W) (w : Z.W) (v : W₃) (ξ ζ : PlaneCoord → T.E)
      (hu : D.src.rel u ξ) (hw : Z.src.rel w ζ) :
      Graph ((u,w),v) ↔ G.src.rel v (narrow true L ξ + narrow false L ζ) := by
    obtain ⟨α,hα⟩ := G.src.isRealization.exists_rep v
    have h1 := Seminorm.ae_shift (-axial true L) (pointEval_rep D.src hu)
    have h2 := Seminorm.ae_shift (-axial false L) (pointEval_rep Z.src hw)
    have h3 : ∀ᵐ y : PlaneCoord, (narrow true L ξ + narrow false L ζ) y = A y (u,w) := by
      filter_upwards [h1,h2] with y hy hy'
      simp only [Pi.add_apply,narrow,sub_eq_add_neg,hy,hy']
      rfl
    constructor
    · intro h
      refine sourceModel_rel_of_ae _ hα ?_
      filter_upwards [h,pointEval_rep G.src hα,h3] with y h hy hy'
      exact hy.trans (h.trans hy'.symm)
    · intro h
      filter_upwards [pointEval_rep G.src h,h3] with y hy hy'
      exact hy.symm.trans hy'
  let Γ : Submodule ℝ (E × W₃) :=
    { carrier := {p | Graph p}
      add_mem' := fun {a b} ha hb => by
        change Graph a at ha
        change Graph b at hb
        change Graph (a+b)
        filter_upwards [ha,hb] with y h1 h2
        simp only [Prod.fst_add,Prod.snd_add,map_add,h1,h2]
      zero_mem' := by
        change Graph 0
        filter_upwards with y
        simp
      smul_mem' := fun c {a} ha => by
        change Graph a at ha
        change Graph (c • a)
        filter_upwards [ha] with y h1
        simp only [Prod.smul_fst,Prod.smul_snd,_root_.map_smul,h1] }
  have hΓ_closed : IsClosed (Γ : Set (E × W₃)) := by
    haveI : FirstCountableTopology (E × W₃) := UniformSpace.firstCountableTopology _
    refine IsSeqClosed.isClosed fun u p hu htend => ?_
    change Graph p
    have hall : ∀ᵐ y : PlaneCoord, ∀ n, B y (u n).2 = A y (u n).1 :=
      ae_all_iff.mpr fun n => hu n
    filter_upwards [hall] with y hy
    exact tendsto_nhds_unique ((B y).continuous.tendsto _ |>.comp htend.snd_nhds)
      (((A y).continuous.tendsto _ |>.comp htend.fst_nhds).congr fun n => (hy n).symm)
  haveI : CompleteSpace Γ := hΓ_closed.completeSpace_coe
  let π₁ : Γ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E W₃).comp Γ.subtypeL
  have hker : LinearMap.ker (π₁ : Γ →ₗ[ℝ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    apply Subtype.ext
    have h1 : a.1.1 = b.1.1 := hab

    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep a.1.1.1
    obtain ⟨ζ,hζ⟩ := Z.src.isRealization.exists_rep a.1.1.2
    have ha := (hiff _ _ a.1.2 ξ ζ hξ hζ).mp a.2
    have hb : Graph (a.1.1,b.1.2) := by rw [h1]; exact b.2
    exact Prod.ext h1 (G.src.rel_injective ha ((hiff _ _ _ _ _ hξ hζ).mp hb))
  have hrange : LinearMap.range (π₁ : Γ →ₗ[ℝ] E) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨u,w⟩
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep u
    obtain ⟨ζ,hζ⟩ := Z.src.isRealization.exists_rep w
    obtain ⟨v,hv⟩ := narrow_exists D Z G rfl rfl R hs hs' c L hc hL hm hm' hξ hζ
    exact ⟨⟨((u,w),v),(hiff _ _ _ _ _ hξ hζ).mpr hv⟩,rfl⟩
  let e₁ : Γ ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective π₁ hker hrange
  let f : E →L[ℝ] W₃ := ((ContinuousLinearMap.snd ℝ E W₃).comp Γ.subtypeL).comp e₁.symm.toContinuousLinearMap

  refine ⟨f, fun u w ξ ζ hu hw => (hiff _ _ _ _ _ hu hw).mp ?_⟩
  have hπ : π₁ (e₁.symm (u,w)) = (u,w) :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply π₁ hker hrange (u,w)
  change Graph ((u,w),(e₁.symm (u,w)).1.2)
  have h := (show Graph (e₁.symm (u,w)).1 from (e₁.symm (u,w)).2)
  change Graph ((e₁.symm (u,w)).1.1,(e₁.symm (u,w)).1.2) at h
  rw [show (e₁.symm (u,w)).1.1 = (u,w) from hπ] at h
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Variation -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom
  (exists_l2InnerVal_bound)

theorem bounded_form (D : FloerModelledDatum T p q k δ) :
    ∃ B : D.W →L[ℝ] D.W →L[ℝ] ℝ, ∀ u v, B u v = l2InnerVal D u v := by
  obtain ⟨C,_,hC⟩ := exists_l2InnerVal_bound D
  let i : D.W →ₗ[ℝ] (⊤ : Submodule ℝ D.W) :=
    (LinearMap.id : D.W →ₗ[ℝ] D.W).codRestrict ⊤ (fun _ => Submodule.mem_top)
  let B := (l2Inner D).compl₁₂ i i
  exact ⟨B.mkContinuous₂ C (fun u v => by
    rw [Real.norm_eq_abs]; exact hC u v),fun _ _ => rfl⟩

theorem energy_continuous (D : FloerModelledDatum T p q k δ) : Continuous (energy D) := by
  obtain ⟨B,h⟩ := bounded_form D
  exact (B.continuous.clm_apply continuous_id).congr (fun x => h x x)

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

open Local

theorem energy_varying {d : ℝ} (D : FloerModelledDatum T p q k d)
    (a : unitInterval) (hm : ∀ s, D.stage.map = (F.stage s).map)
    (hp : D.stage.path = (F.stage a).path)
    (u : unitInterval → D.W) (v : ∀ s, F.Ws s)
    (hu : ContinuousAt u a)
    (hrep : ∀ s, ∃ ξ : PlaneCoord → T.E, D.src.rel (u s) ξ ∧ (F.src s).rel (v s) ξ) :
    ContinuousAt (fun s => energy (datum t F s) (v s)) a := by
  let γ := minStage (F := F)
  have hbd (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝 a, |energy (datum t F s) (v s) - energy D (u s)| ≤ ε * energy D (u s) := by
    obtain ⟨U,hU,ha,h⟩ := floerMetric_uniform_close_of_stage_cont γ minStage_cont a hε
    filter_upwards [hU.mem_nhds ha] with s hs
    obtain ⟨ξ,hξ,hξ'⟩ := hrep s
    let G := datum t F s
    have h1 : Integrable (density D ξ) (volume.restrict fundStrip) :=
      floerMetric_integrableOn D _ _ _ _ hξ hξ
    have h2 : Integrable (density G ξ) (volume.restrict fundStrip) :=
      floerMetric_integrableOn G _ _ _ _ hξ' hξ'
    have hh (y : PlaneCoord) : ‖density G ξ y - density D ξ y‖ ≤ ε * density D ξ y := by
      let x := floerPoint D.stage.map y
      have h3 := h s hs (y 1) x (ξ y) (ξ y)
      rw [mul_assoc, Real.mul_self_sqrt (floerMetric_nonneg' _ _ _ _)] at h3
      have hg : density G ξ y = (γ s).includeData.1.raw.floerMetric (y 1) x (ξ y) (ξ y) := by
        change T.σ.omega (floerPoint (F.stage s).map y) (ξ y)
          (((F.stage s).path.J (y 1)).endo (floerPoint (F.stage s).map y) (ξ y)) = _
        rw [← hm s];rfl
      have hd : density D ξ y = (γ a).includeData.1.raw.floerMetric (y 1) x (ξ y) (ξ y) := by
        change T.σ.omega x (ξ y) ((D.stage.path.J (y 1)).endo x (ξ y)) = _
        rw [hp];rfl
      rw [Real.norm_eq_abs,hg,hd]
      exact h3
    rw [show energy (datum t F s) (v s) = ∫ y in fundStrip, density G ξ y from
      l2InnerVal_eq G _ _ _ _ hξ' hξ',show energy D (u s) = ∫ y in fundStrip, density D ξ y from
      l2InnerVal_eq D _ _ _ _ hξ hξ,←integral_sub h2 h1,←integral_mul_left,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (h2.sub h1).norm (h1.const_mul ε) hh)
  have he : ContinuousAt (fun s => energy D (u s)) a :=
    (energy_continuous D).continuousAt.comp hu
  have heq : energy (datum t F a) (v a) = energy D (u a) := by
    obtain ⟨ξ,hξ,hξ'⟩ := hrep a
    unfold energy
    rw [l2InnerVal_eq _ _ _ _ _ hξ' hξ',l2InnerVal_eq _ _ _ _ _ hξ hξ]
    refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
    change T.σ.omega (floerPoint (F.stage a).map y) (ξ y)
      (((F.stage a).path.J (y 1)).endo (floerPoint (F.stage a).map y) (ξ y)) =
      T.σ.omega (floerPoint D.stage.map y) (ξ y)
      ((D.stage.path.J (y 1)).endo (floerPoint D.stage.map y) (ξ y))
    rw [hm a,hp]
  unfold ContinuousAt
  dsimp only; rw [heq]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := energy D (u a) + 1
  have hC : 0 < C := by unfold C; linarith [energy_nonneg D (u a)]
  have hε' : 0 < ε/2/C := by positivity
  filter_upwards [hbd _ hε',he.tendsto.eventually (gt_mem_nhds (show energy D (u a) < C by
    unfold C;linarith)), Metric.tendsto_nhds.mp he.tendsto (ε/2) (by positivity)] with s hs hsc hsa
  have hle : ε/2/C * energy D (u s) ≤ ε/2 := (mul_le_mul_of_nonneg_left hsc.le hε'.le).trans_eq
    (div_mul_cancel₀ _ hC.ne')
  exact (dist_triangle _ (energy D (u s)) _).trans_lt (by
    rw [Real.dist_eq]; linarith)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## Polarize -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)

theorem energy_polar_identity (D : FloerModelledDatum T p q k δ) (x y : D.W) :
    l2InnerVal D x y = (energy D x + energy D y - energy D (x-y))/2 := by
  let a : (⊤ : Submodule ℝ D.W) := ⟨x,Submodule.mem_top⟩
  let b : (⊤ : Submodule ℝ D.W) := ⟨y,Submodule.mem_top⟩
  change l2Inner D a b = (l2Inner D a a + l2Inner D b b - l2Inner D (a-b) (a-b))/2
  simp only [map_sub,LinearMap.sub_apply,l2Inner_symm D b a]
  ring

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

theorem pairing_cont_at {d : ℝ} (D : FloerModelledDatum T p q k d)
    (a : unitInterval) (hm : ∀ s, D.stage.map = (F.stage s).map)
    (hp : D.stage.path = (F.stage a).path)
    (x z : unitInterval → D.W) (u v : ∀ s, F.Ws s)
    (hx : ContinuousAt x a) (hz : ContinuousAt z a)
    (hu : ∀ s, ∃ ξ : PlaneCoord → T.E, D.src.rel (x s) ξ ∧ (F.src s).rel (u s) ξ)
    (hv : ∀ s, ∃ ξ : PlaneCoord → T.E, D.src.rel (z s) ξ ∧ (F.src s).rel (v s) ξ) :
    ContinuousAt (fun s => l2InnerVal (datum t F s) (u s) (v s)) a := by
  have h1 := energy_varying D a hm hp x u hx hu
  have h2 := energy_varying D a hm hp z v hz hv
  have h3 := energy_varying D a hm hp (fun s => x s - z s) (fun s => u s - v s)
    (hx.sub hz) (fun s => by
      obtain ⟨ξ,hξ,hξ'⟩ := hu s
      obtain ⟨ζ,hζ,hζ'⟩ := hv s
      exact ⟨ξ-ζ,rel_diff D hξ hζ,rel_diff (datum t F s) hξ' hζ'⟩)
  simp_rw [energy_polar_identity]
  exact ((h1.add h2).sub h3).div_const _

private theorem src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h
  cases hξ
  rfl

theorem same_model_equiv (D G : FloerModelledDatum T p q k δ)
    (hp : D.stage.path = G.stage.path) (hm : D.stage.map = G.stage.map) :
    ∃ e : D.W ≃L[ℝ] G.W, ∀ u ξ, D.src.rel u ξ → G.src.rel (e u) ξ := by
  have hd := stage_includeData_eq D.stage G.stage rfl hp hm
  let ms : FloerSourceModel G.stage.includeData.1 D.W := hd ▸ D.src
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.1 G.stage.includeData.1 D.W G.W ms G.src
  exact ⟨e,fun u ξ hξ => he u ξ ((src_rel_cast hd HEq.rfl).mpr hξ)⟩

theorem actual_metric_cont (hpre : FloerGluingPreglue)
    (hc : ∀ s, (F.stage s).map = (F.stage 0).map)
    (x y : unitInterval → t.W) (hx : Continuous x) (hy : Continuous y)
    (hbx : HasBand F x) (hby : HasBand F y) :
    Continuous (fun s => l2InnerVal (datum t F s) (F.Φ s (x s)) (F.Φ s (y s))) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨D,u,hm,hp,hu,huc⟩ := trace_cont hpre hc x hx hbx F.minWeight_pos le_rfl a
  obtain ⟨D',v,hm',hp',hv',hvc⟩ := trace_cont hpre hc y hy hby F.minWeight_pos le_rfl a
  obtain ⟨e,he⟩ := same_model_equiv D' D (hp'.trans hp.symm) (hm'.trans hm.symm)
  exact pairing_cont_at D a (fun s => hm.trans (hc s).symm) hp u (e ∘ v)
    (fun s => F.Φ s (x s)) (fun s => F.Φ s (y s)) huc (e.continuous.continuousAt.comp hvc)
    (fun s => ⟨_,hu s,physical_rel _ _⟩) (fun s => ⟨_,he _ _ (hv' s),physical_rel _ _⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

/-! ## NormControl -/
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

/-- Operator-norm continuity on the range of continuous projections of
finite rank can be tested on fixed vectors. No compactness of the full
source unit ball is required. -/
theorem continuous_of_projected {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : unitInterval → (E →L[ℝ] E)) (T : unitInterval → (E →L[ℝ] F))
    (hP : Continuous P) (hT : ∀ s, (T s).comp (P s) = T s)
    (hfin : ∀ s, FiniteDimensional ℝ (LinearMap.range (P s).toLinearMap))
    (hc : ∀ x, Continuous fun s => T s x) : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro a
  let K := LinearMap.range (P a).toLinearMap
  haveI : FiniteDimensional ℝ K := hfin a
  haveI : T2Space K := t2Space_of_normed
  haveI : Module.Free ℝ K := Module.Free.of_divisionRing ℝ _
  let b := Module.finBasis ℝ K
  let B : E →L[ℝ] K := (P a).codRestrict K fun x => ⟨x,rfl⟩
  let C := fun i => (b.coord i).toContinuousLinearMap.comp B
  have hh : Continuous (fun s => (T s).comp (P a)) := by
    have hsum : Continuous (fun s => ∑ i, (C i).smulRight (T s (b i).1)) :=
      continuous_finset_sum _ fun i _ => (ContinuousLinearMap.smulRightL ℝ E F (C i)).continuous.comp
        (hc (b i).1)
    refine hsum.congr fun s => ?_
    ext x
    simp only [ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    have h := congrArg (fun v : K => T s v.1) (b.sum_repr (B x))
    simp only [Submodule.coe_sum,SetLike.val_smul,map_sum,_root_.map_smul] at h
    exact h
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hp := hP.continuousAt (x := a)
  have ht := hh.continuousAt (x := a)
  rw [Metric.continuousAt_iff] at hp ht
  have hpos : 0 < ‖T a‖ + 1 := by positivity
  obtain ⟨r,hr,hr'⟩ := hp (min (1/2) (ε/4/(‖T a‖+1))) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := ht (ε/4) (by positivity)
  refine ⟨min r δ,lt_min hr hδ,fun s hs => ?_⟩
  have hh₁ := hr' (lt_min_iff.mp hs).1
  have hh₂ := hδ' (lt_min_iff.mp hs).2
  rw [dist_eq_norm] at hh₁ hh₂ ⊢
  have he : T s - T a = (T s).comp (P a) - (T a).comp (P a) +
      (T s).comp (P s - P a) := by
    rw [ContinuousLinearMap.comp_sub,hT,hT];abel
  have htr : ‖T s‖ ≤ ‖T s - T a‖ + ‖T a‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T s - T a) (T a)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hh₁
  have hbd : ‖T s - T a‖ ≤ ‖(T s).comp (P a) - (T a).comp (P a)‖ +
      (‖T s - T a‖ + ‖T a‖) * ‖P s - P a‖ := by
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left
      (((T s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right htr (norm_nonneg _))) _)
  linarith [mul_le_mul_of_nonneg_left ha.le (norm_nonneg (T s - T a)),
    (lt_div_iff₀ hpos).mp hb,norm_nonneg (P s - P a)]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
