import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.RotationBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.View
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner

/-!
# Operators for the left endpoint of iterated Floer gluing

Pardon, Appendix C.13, (C.13.5), (C.13.22)–(C.13.24).
The closed-graph and finite-dimensional arguments below adapt the private
lemmas in EndpointCompare.RightCompare to the common three-piece interface.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.ShiftOps

open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime AlmostComplexStructure)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (l2InnerVal l2InnerVal_eq l2Inner l2Inner_nonneg l2Inner_pos floerMetric_integrableOn)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)

attribute [-instance]
  TopologicalSpace.NoetherianSpace.compactSpace
  AlexandrovDiscrete.toLocallyCompactSpace
  Scott.topologicalSpace
  TripleGluingFamily.instW TripleGluingFamily.instSW
  TripleGluingFamily.instY TripleGluingFamily.instSY
  TripleGluingFamily.completeW TripleGluingFamily.completeY
  FloerTransport.instW FloerTransport.instSW
  FloerTransport.instY FloerTransport.instSY
  FloerTransport.completeW FloerTransport.completeY

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3 (floerWeakEquation_unique_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd (mkNormChoice)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue (exists_end_log_small)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet alongSet_change alongSet_congr alongNorm_eq_zero mem_targetCarrier_iff
   targetNorm_component component componentSpace sourceSpace four_le_order four_le_pred_order
   inward tube_local tail_glue)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

private lemma target_rep_ae' {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {w : m.Y}
    {η₁ η₂ : FloerForms m.stage.includeData.1.raw}
    (h1 : m.tgt.rel w η₁) (h2 : m.tgt.rel w η₂) :
    AEEqOnPlane η₁ η₂ := by
  have hsub : m.tgt.rel 0 (η₁ - η₂) := by
    have h := m.tgt.isRealization.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂) h1
      (m.tgt.isRealization.rel_smul (-1) w η₂ h2)
    simpa only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] using h
  have hnorm0 : m.tgt.choice.targetNorm (η₁ - η₂) = 0 := by
    rw [← m.tgt.isRealization.norm_rep 0 (η₁ - η₂) hsub, norm_zero]
  have hcomp0 : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (η₁ - η₂) y (planeDir d) = 0 := fun d => by
    have hcd : (componentSpace m.tgt.choice).nrm
        (component m.stage.includeData.1 d (η₁ - η₂)) = 0 := by
      have hle := targetNorm_component m.tgt.choice (η₁ - η₂) d
      have hnn : 0 ≤ (componentSpace m.tgt.choice).nrm
          (component m.stage.includeData.1 d (η₁ - η₂)) := by
        unfold componentSpace FloerModels.alongCarrier FloerNormChoice.alongNorm
        exact add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      linarith
    have hc := (Seminorm.alongSeminorm m.stage.includeData.1 m.tgt.choice (k - 1)).2.2.2
      (fun _ => component m.stage.includeData.1 d (η₁ - η₂))
      (fun _ => (mem_targetCarrier_iff.1 (m.tgt.isRealization.rep_mem 0 _ hsub)).2.2 d)
      (fun _ => by
        change (componentSpace m.tgt.choice).nrm
            (component m.stage.includeData.1 d (η₁ - η₂)) ≤ _
        rw [hcd]; positivity)
    filter_upwards [hc] with y hy
    exact tendsto_nhds_unique tendsto_const_nhds hy
  filter_upwards [hcomp0 0, hcomp0 1] with y h0 h1
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun u => ?_)
  have hu : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  conv_lhs => rw [hu]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  change u 0 • (η₁ - η₂) y (planeDir 0) + u 1 • (η₁ - η₂) y (planeDir 1) = 0
  rw [h0, h1, smul_zero, smul_zero, add_zero]

/-- Closed-graph constructor for continuous linear cutoff-shift maps on `FloerSourceModel`. -/
private lemma mkCutShiftSource
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (φ : ℝ → ℝ) (c : ℝ)
    (hmem : ∀ ξ ∈ m_src.src.choice.sourceCarrier,
      (fun y : PlaneCoord => φ (y 1) • ξ (y + !₂[0, c])) ∈ m_dst.src.choice.sourceCarrier) :
    ∃ L : m_src.W →L[ℝ] m_dst.W,
      ∀ (w : m_src.W) (ξ : PlaneCoord → T.E),
        m_src.src.rel w ξ → m_dst.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c])) := by
  set v : PlaneCoord := !₂[0, c]
  have hex : ∀ w : m_src.W, ∃ u : m_dst.W, ∀ ξ,
      m_src.src.rel w ξ → m_dst.src.rel u (fun y => φ (y 1) • ξ (y + v)) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := m_src.src.isRealization.exists_rep w
    have hm0 := hmem ξ₀ (m_src.src.isRealization.rep_mem w ξ₀ hξ₀)
    obtain ⟨u, hu⟩ := m_dst.src.isRealization.surj _ hm0
    refine ⟨u, fun ξ hξ => ?_⟩
    have hae := sourceModel_rel_ae_eq m_src.src hξ₀ hξ
    have hae' : AEEqOnPlane (fun y => φ (y 1) • ξ₀ (y + v)) (fun y => φ (y 1) • ξ (y + v)) := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hae] with y hy
      rw [hy]
    exact m_dst.src.ae_rep u _ _ hu hae' (hmem ξ (m_src.src.isRealization.rep_mem w ξ hξ))
  choose fn hfn using hex
  let L0 : m_src.W →ₗ[ℝ] m_dst.W :=
    { toFun := fn
      map_add' := fun w₁ w₂ => by
        obtain ⟨ξ₁, hξ₁⟩ := m_src.src.isRealization.exists_rep w₁
        obtain ⟨ξ₂, hξ₂⟩ := m_src.src.isRealization.exists_rep w₂
        have h12 := hfn (w₁ + w₂) (ξ₁ + ξ₂) (m_src.src.isRealization.rel_add _ _ _ _ hξ₁ hξ₂)
        have hsum : (fun y : PlaneCoord => φ (y 1) • (ξ₁ + ξ₂) (y + v)) =
            (fun y => φ (y 1) • ξ₁ (y + v)) + (fun y => φ (y 1) • ξ₂ (y + v)) := by
          ext y; simp [smul_add]
        rw [hsum] at h12
        exact m_dst.src.rel_injective h12
          (m_dst.src.isRealization.rel_add _ _ _ _ (hfn w₁ ξ₁ hξ₁) (hfn w₂ ξ₂ hξ₂))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := m_src.src.isRealization.exists_rep w
        have hr := hfn (r • w) (r • ξ) (m_src.src.isRealization.rel_smul r _ _ hξ)
        have hsm : (fun y : PlaneCoord => φ (y 1) • (r • ξ) (y + v)) =
            r • (fun y => φ (y 1) • ξ (y + v)) := by
          ext y; rw [Pi.smul_apply, Pi.smul_apply, smul_comm]
        rw [hsm] at hr
        exact m_dst.src.rel_injective hr
          (m_dst.src.isRealization.rel_smul r _ _ (hfn w ξ hξ)) }
  have hcont : Continuous L0 := by
    refine L0.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by simpa using hu.sub_const w
    set z : m_dst.W := y - L0 w
    have hLv : Tendsto (fun n => L0 (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]; exact hy.sub_const (L0 w)
    have hev : ∀ n : ℕ, ∀ᶠ j in atTop,
        ‖u j - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L0 (u j - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
      ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => m_src.src.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨ζ, hζ⟩ := m_dst.src.isRealization.exists_rep z
    have ha_conv : ∀ᵐ x : PlaneCoord, Tendsto (fun n => a n x) atTop (𝓝 0) :=
      (Seminorm.alongSeminorm m_src.stage.includeData.1 m_src.src.choice k).2.2.2 a
        (fun n => m_src.src.isRealization.rep_mem _ _ (ha n))
        (fun n => by
          change m_src.src.choice.sourceNorm (a n) ≤ (1 / 2 : ℝ) ^ n
          rw [← m_src.src.isRealization.norm_rep _ _ (ha n)]
          exact (hψ n).1)
    let a' : ℕ → PlaneCoord → T.E := a
    let ζ' : PlaneCoord → T.E := ζ
    let diffRep : ℕ → PlaneCoord → T.E := fun n x =>
      φ (x 1) • a' n (x + v) - ζ' x
    have hdiff_rel : ∀ n, m_dst.src.rel (L0 (u (ψ n) - w) - z) (diffRep n) := fun n => by
      have h1 := hfn (u (ψ n) - w) (a n) (ha n)
      have h2 := m_dst.src.isRealization.rel_smul (-1) z ζ hζ
      have h3 := m_dst.src.isRealization.rel_add _ _ _ _ h1 h2
      have hsub_fn : (fun x : PlaneCoord => φ (x 1) • a' n (x + v)) +
          (-1 : ℝ) • ζ' = diffRep n := by
        ext x; simp [diffRep, sub_eq_add_neg]
      rw [hsub_fn, neg_one_smul, ← sub_eq_add_neg] at h3
      exact h3
    have hd_conv : ∀ᵐ x : PlaneCoord,
        Tendsto (fun n => diffRep n x) atTop (𝓝 0) :=
      (Seminorm.alongSeminorm m_dst.stage.includeData.1 m_dst.src.choice k).2.2.2
        diffRep
        (fun n => m_dst.src.isRealization.rep_mem _ _ (hdiff_rel n))
        (fun n => by
          change m_dst.src.choice.sourceNorm (diffRep n) ≤ (1 / 2 : ℝ) ^ n
          rw [← m_dst.src.isRealization.norm_rep _ _ (hdiff_rel n)]
          exact (hψ n).2)
    have hζ0 : ∀ᵐ x : PlaneCoord, ζ x = 0 := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha_conv,
        hd_conv] with x hax hdx
      have hsm : Tendsto (fun n => φ (x 1) • a' n (x + v)) atTop (𝓝 0) := by
        simpa only [smul_zero] using hax.const_smul (φ (x 1))
      have hsub := hsm.sub hdx
      simp only [diffRep, sub_sub_cancel, sub_zero] at hsub
      exact tendsto_nhds_unique tendsto_const_nhds hsub
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, m_dst.src.isRealization.norm_rep z ζ hζ]
      exact alongNorm_eq_zero hζ0
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L0, hcont⟩, hfn⟩

/-- Closed-graph constructor for continuous linear cutoff-shift maps on `FloerTargetModel`. -/
private lemma mkCutShiftTarget
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (φ : ℝ → ℝ) (c : ℝ)
    (hmem : ∀ η ∈ m_src.tgt.choice.targetCarrier,
      (fun y : PlaneCoord => φ (y 1) • η (y + !₂[0, c])) ∈ m_dst.tgt.choice.targetCarrier) :
    ∃ L : m_src.Y →L[ℝ] m_dst.Y,
      ∀ (w : m_src.Y) (η : FloerForms m_src.stage.includeData.1.raw),
        m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c])) := by
  set v : PlaneCoord := !₂[0, c]
  have hex : ∀ w : m_src.Y, ∃ u : m_dst.Y, ∀ η,
      m_src.tgt.rel w η → m_dst.tgt.rel u (fun y => φ (y 1) • η (y + v)) := by
    intro w
    obtain ⟨η₀, hη₀⟩ := m_src.tgt.isRealization.exists_rep w
    have hm0 := hmem η₀ (m_src.tgt.isRealization.rep_mem w η₀ hη₀)
    obtain ⟨u, hu⟩ := m_dst.tgt.isRealization.surj _ hm0
    refine ⟨u, fun η hη => ?_⟩
    have hae := target_rep_ae' m_src hη₀ hη
    have hae' : AEEqOnPlane (fun y => φ (y 1) • η₀ (y + v)) (fun y => φ (y 1) • η (y + v)) := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hae] with y hy
      rw [hy]
    exact m_dst.tgt.ae_rep u _ _ hu hae' (hmem η (m_src.tgt.isRealization.rep_mem w η hη))
  choose fn hfn using hex
  let L0 : m_src.Y →ₗ[ℝ] m_dst.Y :=
    { toFun := fn
      map_add' := fun w₁ w₂ => by
        obtain ⟨η₁, hη₁⟩ := m_src.tgt.isRealization.exists_rep w₁
        obtain ⟨η₂, hη₂⟩ := m_src.tgt.isRealization.exists_rep w₂
        have h12 := hfn (w₁ + w₂) (η₁ + η₂) (m_src.tgt.isRealization.rel_add _ _ _ _ hη₁ hη₂)
        have hsum : (fun y : PlaneCoord => φ (y 1) • (η₁ + η₂) (y + v)) =
            (fun y => φ (y 1) • η₁ (y + v)) + (fun y => φ (y 1) • η₂ (y + v)) := by
          ext y u; simp [smul_add]
        rw [hsum] at h12
        exact m_dst.tgt.rel_injective h12
          (m_dst.tgt.isRealization.rel_add _ _ _ _ (hfn w₁ η₁ hη₁) (hfn w₂ η₂ hη₂))
      map_smul' := fun r w => by
        obtain ⟨η, hη⟩ := m_src.tgt.isRealization.exists_rep w
        have hr := hfn (r • w) (r • η) (m_src.tgt.isRealization.rel_smul r _ _ hη)
        have hsm : (fun y : PlaneCoord => φ (y 1) • (r • η) (y + v)) =
            r • (fun y => φ (y 1) • η (y + v)) := by
          ext y u
          change φ (y 1) • (r • (η (y + v) u)) = r • (φ (y 1) • (η (y + v) u))
          exact smul_comm _ _ _
        rw [hsm] at hr
        exact m_dst.tgt.rel_injective hr
          (m_dst.tgt.isRealization.rel_smul r _ _ (hfn w η hη)) }
  have hcont : Continuous L0 := by
    refine L0.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by simpa using hu.sub_const w
    set z : m_dst.Y := y - L0 w
    have hLv : Tendsto (fun n => L0 (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]; exact hy.sub_const (L0 w)
    have hev : ∀ n : ℕ, ∀ᶠ j in atTop,
        ‖u j - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L0 (u j - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
      ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => m_src.tgt.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨θ, hθ⟩ := m_dst.tgt.isRealization.exists_rep z
    let a' : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] T.E) := a
    let θ' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := θ
    let diffRep : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
      fun n x => φ (x 1) • a' n (x + v) - θ' x
    have hdiff_rel : ∀ n, m_dst.tgt.rel (L0 (u (ψ n) - w) - z) (diffRep n) := fun n => by
      have h1 := hfn (u (ψ n) - w) (a n) (ha n)
      have h2 := m_dst.tgt.isRealization.rel_smul (-1) z θ hθ
      have h3 := m_dst.tgt.isRealization.rel_add _ _ _ _ h1 h2
      have hsub_fn : (fun x : PlaneCoord => φ (x 1) • a' n (x + v)) +
          (-1 : ℝ) • θ' = diffRep n := by
        ext x w'; simp [diffRep, sub_eq_add_neg]
      rw [hsub_fn, neg_one_smul, ← sub_eq_add_neg] at h3
      exact h3
    have hθ0 : ∀ d : Fin 2, ∀ᵐ x : PlaneCoord, θ x (planeDir d) = 0 := fun d => by
      have ha_conv : ∀ᵐ x : PlaneCoord, Tendsto (fun n => a n x (planeDir d)) atTop (𝓝 0) :=
        (Seminorm.alongSeminorm m_src.stage.includeData.1 m_src.tgt.choice (k - 1)).2.2.2
          (fun n => component m_src.stage.includeData.1 d (a n))
          (fun n => (mem_targetCarrier_iff.1 (m_src.tgt.isRealization.rep_mem _ _ (ha n))).2.2 d)
          (fun n => (targetNorm_component m_src.tgt.choice (a n) d).trans
            (by rw [← m_src.tgt.isRealization.norm_rep _ _ (ha n)]; exact (hψ n).1))
      have hd_conv : ∀ᵐ x : PlaneCoord,
          Tendsto (fun n => diffRep n x (planeDir d)) atTop (𝓝 0) :=
        (Seminorm.alongSeminorm m_dst.stage.includeData.1 m_dst.tgt.choice (k - 1)).2.2.2
          (fun n => component m_dst.stage.includeData.1 d (diffRep n))
          (fun n => (mem_targetCarrier_iff.1 (m_dst.tgt.isRealization.rep_mem _ _ (hdiff_rel n))).2.2 d)
          (fun n => (targetNorm_component m_dst.tgt.choice _ d).trans
            (by rw [← m_dst.tgt.isRealization.norm_rep _ _ (hdiff_rel n)]; exact (hψ n).2))
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha_conv,
        hd_conv] with x hax hdx
      have hsm : Tendsto (fun n => φ (x 1) • a' n (x + v) (planeDir d)) atTop (𝓝 0) := by
        simpa only [smul_zero] using hax.const_smul (φ (x 1))
      have hsub := hsm.sub hdx
      simp only [diffRep, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        sub_sub_cancel, sub_zero] at hsub
      exact tendsto_nhds_unique tendsto_const_nhds hsub
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, m_dst.tgt.isRealization.norm_rep z θ hθ]
      unfold FloerNormChoice.targetNorm
      exact Finset.sum_eq_zero fun d _ => alongNorm_eq_zero (hθ0 d)
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L0, hcont⟩, hfn⟩


/-- A prescribed tube can be used on one end by increasing the compact core. -/
private lemma useTube (X : FloerCylinderInput) (c : FloerNormChoice X) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) :
    ∃ c' : FloerNormChoice X, c'.tube b = A := by
  obtain ⟨N, hN, hA⟩ := exists_end_log_small X.map b A (ρ := 1) one_pos
  let T : ∀ j : Bool, FloerTube (floerOrbitAt X.p X.q j) :=
    fun j => if h : j = b then h ▸ A else c.tube j
  have hT : ∀ j, X.map.inTube j (T j) (max N c.cut) := by
    intro j y hy
    dsimp only [T]
    split_ifs with h
    · subst j
      exact (hA (y 0 : FloerTime) (y 1) ((le_max_left _ _).trans hy)).1
    · exact c.inTube j y ((le_max_right _ _).trans hy)
  refine ⟨mkNormChoice X _ (hN.trans (le_max_left _ _)) T hT, ?_⟩
  change T b = A
  simp [T]

private lemma sub_shift (y : PlaneCoord) (c : ℝ) :
    y - !₂[0, -c] = y + !₂[0, c] := by
  ext j; fin_cases j <;> simp [sub_eq_add_neg]

private lemma supp_of_zero_cover {φ : ℝ → ℝ} {U Jset : Set ℝ}
    (ho : IsOpen U) (hc : ∀ s, s ∈ U ∨ s ∈ Jset) (hz : ∀ s ∈ U, φ s = 0) :
    tsupport φ ⊆ Jset := by
  have h : Function.support φ ⊆ Uᶜ := fun s hs hu => hs (hz s hu)
  exact (closure_minimal h ho.isClosed_compl).trans fun s hs => (hc s).resolve_left hs

section Cut

variable {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
  (a : FloerModelledDatum T p₁ q₁ k δ) (b : FloerModelledDatum T p₂ q₂ k δ)
  (φ : ℝ → ℝ) (c : ℝ) (Jset : Set ℝ)

/-- One criterion for both half-lines and for a bounded band. On a surviving
end the two orbits agree, so the models may use the same tube there. -/
private lemma along_cut
    (hφ : ContDiff ℝ ∞ φ) (ho : IsOpen Jset) (hs : tsupport φ ⊆ Jset)
    (hu : ∀ t s, s ∈ Jset → b.stage.map.u (t, s) = a.stage.map.u (t, s + c))
    (hp : (∃ R, ∀ s ≥ R, φ s = 0) ∨ (p₁ = p₂ ∧ ∃ R, ∀ s ≥ R, φ s = 1))
    (hq : (∃ R, ∀ s ≤ R, φ s = 0) ∨ (q₁ = q₂ ∧ ∃ R, ∀ s ≤ R, φ s = 1))
    (A : FloerNormChoice a.stage.includeData.1.raw) (B : FloerNormChoice b.stage.includeData.1.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    {f : FloerAlong a.stage.includeData.1.raw}
    (hf : f ∈ alongSet a.stage.includeData.1 A m) :
    (fun y : PlaneCoord => φ (y 1) • f (y + !₂[0, c])) ∈ alongSet b.stage.includeData.1 B m := by
  let v : PlaneCoord := !₂[0, c]
  let g : FloerAlong b.stage.includeData.1.raw := fun y => φ (y 1) • f (y + v)
  have hper : IsPeriodicAE g := by
    filter_upwards [Seminorm.ae_shift v hf.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [g, h1, hc, hy]
  have hloc : b.stage.includeData.1.raw.IsLocalSobolev m g := by
    have h := isLocalSobolev_shiftCutoff (T := T)
      (X_a := a.stage.includeData.1.raw) (X_b := b.stage.includeData.1.raw)
      rfl rfl m (-c) hφ ho hs (fun s h t => by
        rw [sub_neg_eq_add]; exact hu t s h) (f := f) hf.2.1
    simpa only [sub_shift] using h
  have hI : ∀ s, φ s = 1 → s ∈ Jset := fun s h =>
    hs (subset_closure (show s ∈ Function.support φ from fun he => one_ne_zero (h.symm.trans he)))
  refine ⟨hper, hloc, fun e => ?_⟩
  cases e
  · rcases hq with ⟨R, hR⟩ | ⟨rfl, R, hR⟩
    · refine isFloerTail_of_zero_far (x := b.stage.includeData.1) hm hmk B false g hper hloc
        (-R) fun y hy => ?_
      have hr : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      simp only [g, hr, hR _ (show -y 1 ≤ R by linarith), zero_smul]
    · obtain ⟨A', hA'⟩ := useTube _ A false (B.tube false)
      have hf' := alongSet_change A A' m hm hmk hf
      refine isFloerTail_of_shift_far_any (x_a := a.stage.includeData.1)
        (x_b := b.stage.includeData.1) rfl rfl rfl hm hmk false HEq.rfl A' B
        (heq_of_eq hA') (-c) (hf'.2.2 false) hper hloc (-R) fun y hy => ?_
      have h1 := hR (-y 1) (by linarith)
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
      refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
      · change b.stage.map.u ((y 0 : FloerTime), -(y 1)) =
          a.stage.map.u (((y + !₂[0, -c]) 0 : FloerTime), -((y + !₂[0, -c]) 1))
        rw [hu _ _ (hI _ h1)]
        simp [neg_add, add_comm]
      · have hr : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        have he : reflectAt false (y + !₂[0, -c]) = reflectAt false y + v := by
          ext i; fin_cases i <;> simp [reflectAt, planeDir, v]; ring
        simp only [g, hr, h1, he, one_smul, v]
  · rcases hp with ⟨R, hR⟩ | ⟨rfl, R, hR⟩
    · refine isFloerTail_of_zero_far (x := b.stage.includeData.1) hm hmk B true g hper hloc
        R fun y hy => ?_
      simp only [g, reflectAt, ↓reduceIte, hR _ hy, zero_smul]
    · obtain ⟨A', hA'⟩ := useTube _ A true (B.tube true)
      have hf' := alongSet_change A A' m hm hmk hf
      refine isFloerTail_of_shift_far_any (x_a := a.stage.includeData.1)
        (x_b := b.stage.includeData.1) rfl rfl rfl hm hmk true HEq.rfl A' B
        (heq_of_eq hA') (-c) (hf'.2.2 true) hper hloc R fun y hy => ?_
      simp only [↓reduceIte, neg_neg]
      refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
      · change b.stage.map.u ((y 0 : FloerTime), y 1) =
          a.stage.map.u (((y + !₂[0, c]) 0 : FloerTime), (y + !₂[0, c]) 1)
        rw [hu _ _ (hI _ (hR _ hy))]
        simp
      · simp only [g, reflectAt, ↓reduceIte, hR _ hy, one_smul, v]

private lemma source_cut
    (hφ : ContDiff ℝ ∞ φ) (ho : IsOpen Jset) (hs : tsupport φ ⊆ Jset)
    (hu : ∀ t s, s ∈ Jset → b.stage.map.u (t, s) = a.stage.map.u (t, s + c))
    (hp : (∃ R, ∀ s ≥ R, φ s = 0) ∨ (p₁ = p₂ ∧ ∃ R, ∀ s ≥ R, φ s = 1))
    (hq : (∃ R, ∀ s ≤ R, φ s = 0) ∨ (q₁ = q₂ ∧ ∃ R, ∀ s ≤ R, φ s = 1)) :
    ∃ L : a.W →L[ℝ] b.W, ∀ (w : a.W) (ξ : PlaneCoord → T.E),
      a.src.rel w ξ → b.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c])) :=
  mkCutShiftSource a b φ c fun _ h =>
    along_cut a b φ c Jset hφ ho hs hu hp hq a.src.choice b.src.choice
      (four_le_order a.stage.includeData.1) le_rfl h

private lemma target_cut
    (hφ : ContDiff ℝ ∞ φ) (ho : IsOpen Jset) (hs : tsupport φ ⊆ Jset)
    (hu : ∀ t s, s ∈ Jset → b.stage.map.u (t, s) = a.stage.map.u (t, s + c))
    (hp : (∃ R, ∀ s ≥ R, φ s = 0) ∨ (p₁ = p₂ ∧ ∃ R, ∀ s ≥ R, φ s = 1))
    (hq : (∃ R, ∀ s ≤ R, φ s = 0) ∨ (q₁ = q₂ ∧ ∃ R, ∀ s ≤ R, φ s = 1))
    (hJ : ∀ s ∈ Jset, b.stage.path.J s = a.stage.path.J (s + c)) :
    ∃ L : a.Y →L[ℝ] b.Y, ∀ (w : a.Y) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      a.tgt.rel w η → b.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c])) := by
  refine mkCutShiftTarget a b φ c fun η hη => ?_
  set v : PlaneCoord := !₂[0, c]
  rw [mem_targetCarrier_iff] at hη ⊢
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [Seminorm.ae_shift v hη.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [h1, hc, hy]
  · filter_upwards [Seminorm.ae_shift v hη.2.1] with y hy u
    change φ (y 1) • (η (y + v) (planeRot u)) =
      -((b.stage.path.J (y 1)).endo (b.stage.map.outward true y)
        (φ (y 1) • (η (y + v) u)))
    by_cases h0 : φ (y 1) = 0
    · rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
    have hi : y 1 ∈ Jset := hs (subset_closure (show y 1 ∈ Function.support φ from h0))
    have h1 : (y + v) 1 = y 1 + c := by simp [v]
    have hpt : b.stage.map.outward true y = a.stage.map.outward true (y + v) := by
      change b.stage.map.u ((y 0 : FloerTime), y 1) =
        a.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
      have he : (y + v) 0 = y 0 := by simp [v]
      rw [he, h1, hu _ _ hi]
    have hJy : b.stage.path.J (y 1) = a.stage.path.J ((y + v) 1) := by
      rw [h1]; exact hJ _ hi
    rw [hJy, hpt, _root_.map_smul, hy u, smul_neg]
    rfl
  · exact along_cut a b φ c Jset hφ ho hs hu hp hq a.tgt.choice b.tgt.choice
      (four_le_pred_order a.stage.includeData.1) (Nat.sub_le k 1) (hη.2.2 d)

end Cut

-- The neck label and complex structure need not be constant across the
-- support. Only the values where the derivative is nonzero are used.
private lemma weakEquation_cutShift
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (q : ℝ → FloerEnd T) (Jq : ℝ → AlmostComplexStructure T.I T.M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (I_zero I_match : Set ℝ) (hI_zero : IsOpen I_zero) (hI_match : IsOpen I_match)
    (hcov : ∀ s : ℝ, s ∈ I_zero ∨ s ∈ I_match)
    (hφ0 : ∀ s ∈ I_zero, φ s = 0)
    (hH : ∀ s ∈ I_match, m_dst.stage.path.H s = m_src.stage.path.H (s + c))
    (hJ : ∀ s ∈ I_match, m_dst.stage.path.J s = m_src.stage.path.J (s + c))
    (hu : ∀ y : PlaneCoord, y 1 ∈ I_match →
      m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + !₂[0, c]))
    (hneck : ∀ y : PlaneCoord, deriv φ (y 1) ≠ 0 →
      m_dst.stage.path.J (y 1) = Jq (y 1) ∧ m_dst.stage.map.outward true y = (q (y 1)).loop (y 0 : FloerTime))
    {w_src : m_src.W} {w_dst : m_dst.W}
    {ξ_s : PlaneCoord → T.E}
    {η_s η_d : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ_s : m_src.src.rel w_src ξ_s)
    (hξ_d : m_dst.src.rel w_dst (fun y => φ (y 1) • ξ_s (y + !₂[0, c])))
    (hη_s : m_src.tgt.rel (m_src.op w_src) η_s)
    (hη_d : m_dst.tgt.rel (m_dst.op w_dst) η_d) :
    ∀ᵐ y : PlaneCoord,
      η_d y = φ (y 1) • η_s (y + !₂[0, c]) +
        deriv φ (y 1) • endpointProjDs (q (y 1)) (Jq (y 1)) y (ξ_s (y + !₂[0, c])) := by
  classical
  set v : PlaneCoord := !₂[0, c]
  have hv0 : v 0 = 0 := by simp [v]
  let X_s : FloerCylinderInput := m_src.stage.includeData.1.raw
  let X_d : FloerCylinderInput := m_dst.stage.includeData.1.raw
  obtain ⟨C_s⟩ := m_src.models.1
  obtain ⟨C_d⟩ := m_dst.models.1
  have hws : FloerWeakEquation C_s .trajectory ξ_s η_s :=
    (m_src.models.2 C_s w_src ξ_s hξ_s η_s (m_src.tgt.isRealization.rep_mem _ _ hη_s)).mp hη_s
  have hwd : FloerWeakEquation C_d .trajectory (fun y => φ (y 1) • ξ_s (y + v)) η_d :=
    (m_dst.models.2 C_d w_dst _ hξ_d η_d (m_dst.tgt.isRealization.rep_mem _ _ hη_d)).mp hη_d
  let c0 : FloerNormChoice X_d := m_dst.src.choice
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let ef := (c0.patch j0).frame
  have hag : ∀ s ∈ I_match,
      HEq (X_d.path.H s) (X_s.path.H (s - -c)) ∧
      HEq (X_d.path.J s) (X_s.path.J (s - -c)) ∧
      ∀ t : FloerTime, HEq (X_d.map.u (t, s)) (X_s.map.u (t, s - -c)) := by
    intro s hs
    rw [sub_neg_eq_add]
    refine ⟨heq_of_eq (hH _ hs), heq_of_eq (hJ _ hs), fun t => heq_of_eq ?_⟩
    induction t using QuotientAddGroup.induction_on with
    | H t =>
      let y : PlaneCoord := !₂[t, s]
      have he := hu y hs
      change m_dst.stage.map.u ((t : FloerTime), s) =
        m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1) at he
      have h1 : (y + v) 1 = s + c := by simp [v, y]
      have h0 : (y + v) 0 = t := by simp [v, y]
      rw [h0, h1] at he
      exact he
  have hw := floerWeakEquation_shiftCutoff (x_a := m_src.stage.includeData.1)
    (x_b := m_dst.stage.includeData.1) rfl C_s C_d (-c) hφ hI_match
    (supp_of_zero_cover hI_zero hcov hφ0) hag
    (m_src.src.isRealization.rep_mem _ _ hξ_s).2.1 le_rfl hws
  dsimp only at hw
  simp only [sub_shift] at hw
  filter_upwards [floerWeakEquation_unique_ae C_d ef hwd hw] with y hy
  rw [hy]
  congr 1
  by_cases hd : deriv φ (y 1) = 0
  · simp only [commForm, hd, zero_div, zero_smul]
  obtain ⟨hj, hu'⟩ := hneck y hd
  change (deriv φ (y 1) / 2) •
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight (ξ_s (y + v)) -
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight
        (show T.E from (m_dst.stage.path.J (y 1)).endo (m_dst.stage.map.outward true y) (ξ_s (y + v)))) = _
  rw [hj, hu']
  unfold endpointProjDs
  rw [smul_smul, mul_one_div]

/-- The reconstruction controls the ambient norm. No completeness of the
piece spaces, or smallness of the ambient operator norm, is needed. -/
private lemma solve {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (N : Y → ℝ) (K : ℝ) (hK : 0 ≤ K) (hdom : ∀ y, ‖y‖ ≤ K * N y)
    (hneg : ∀ y, N (-y) = N y) (hsub : ∀ y z, N (y - z) ≤ N y + N z)
    (E : Y →L[ℝ] Y) (hE : ∀ y, N (E y) ≤ 1 / 2 * N y) (y : Y) :
    ∃ z : Y, z + E z = y ∧ N z ≤ 2 * N y := by
  let u : ℕ → Y := fun n => (fun x => -E x)^[n] y
  have hstep (n : ℕ) : u (n+1) = -E (u n) := Function.iterate_succ_apply' _ _ _
  have hN (n : ℕ) : N (u n) ≤ (1 / 2 : ℝ)^n * N y := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [hstep, hneg, pow_succ', mul_assoc]
      exact (hE _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable u := Summable.of_norm_bounded _ ((hg.mul_right (N y)).mul_left K)
    fun n => (hdom _).trans (mul_le_mul_of_nonneg_left (hN n) hK)
  let z := ∑' n, u n
  have he : z + E z = y := by
    have h : ∀ n, E (u n) = -u (n+1) := fun n => by rw [hstep, neg_neg]
    unfold z
    rw [E.map_tsum hs]
    simp_rw [h]
    rw [tsum_neg, tsum_eq_zero_add hs, add_neg_cancel_right]
    rfl
  have hz : y - E z = z := by rw [← he, add_sub_cancel_right]
  have hb := hsub y (E z)
  rw [hz] at hb
  exact ⟨z, he, by linarith [hE z]⟩

private lemma solve₂ :
    ∀ {Y Y₁ Y₂ : Type}
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      (S₁ : Y →L[ℝ] Y₁) (S₂ : Y →L[ℝ] Y₂)
      (R₁ : Y₁ →L[ℝ] Y) (R₂ : Y₂ →L[ℝ] Y)
      (E : Y →L[ℝ] Y),
      (∀ y : Y, R₁ (S₁ y) + R₂ (S₂ y) = y) →
      (∀ y : Y, ‖S₁ (E y)‖ + ‖S₂ (E y)‖ ≤ (1 / 2 : ℝ) * (‖S₁ y‖ + ‖S₂ y‖)) →
      ∀ y₀ : Y,
        ∃ ζ : Y, ζ + E ζ = y₀ ∧ ‖S₁ ζ‖ + ‖S₂ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖)
    := by
  intro Y A B _ _ _ _ _ _ _ S T R P E hsplit
  refine solve (fun y => ‖S y‖ + ‖T y‖) (‖R‖ + ‖P‖) (by positivity) ?_ ?_ ?_ E
  · intro y
    calc
      ‖y‖ = ‖R (S y) + P (T y)‖ := by rw [hsplit]
      _ ≤ ‖R‖ * ‖S y‖ + ‖P‖ * ‖T y‖ :=
        (norm_add_le _ _).trans (add_le_add (R.le_opNorm _) (P.le_opNorm _))
      _ ≤ _ := by
        dsimp only
        nlinarith [mul_nonneg (norm_nonneg R) (norm_nonneg (T y)),
          mul_nonneg (norm_nonneg P) (norm_nonneg (S y))]
  · intro y; simp only [map_neg, norm_neg]
  · intro y z
    simp only [map_sub]
    linarith [norm_sub_le (S y) (S z), norm_sub_le (T y) (T z)]

private lemma solve₃ :
    ∀ {Y Y₁ Y₂ Y₃ : Type}
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
      (S₁ : Y →L[ℝ] Y₁) (S₂ : Y →L[ℝ] Y₂) (S₃ : Y →L[ℝ] Y₃)
      (R₁ : Y₁ →L[ℝ] Y) (R₂ : Y₂ →L[ℝ] Y) (R₃ : Y₃ →L[ℝ] Y)
      (E : Y →L[ℝ] Y),
      (∀ y : Y, R₁ (S₁ y) + R₂ (S₂ y) + R₃ (S₃ y) = y) →
      (∀ y : Y,
        ‖S₁ (E y)‖ + ‖S₂ (E y)‖ + ‖S₃ (E y)‖ ≤ (1 / 2 : ℝ) * (‖S₁ y‖ + ‖S₂ y‖ + ‖S₃ y‖)) →
      ∀ y₀ : Y,
        ∃ ζ : Y, ζ + E ζ = y₀ ∧
          ‖S₁ ζ‖ + ‖S₂ ζ‖ + ‖S₃ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖ + ‖S₃ y₀‖)
    := by
  intro Y A B C _ _ _ _ _ _ _ _ _ S T U R P Q E hsplit
  refine solve (fun y => ‖S y‖ + ‖T y‖ + ‖U y‖) (‖R‖ + ‖P‖ + ‖Q‖) (by positivity) ?_ ?_ ?_ E
  · intro y
    calc
      ‖y‖ = ‖R (S y) + P (T y) + Q (U y)‖ := by rw [hsplit]
      _ ≤ ‖R‖ * ‖S y‖ + ‖P‖ * ‖T y‖ + ‖Q‖ * ‖U y‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (R.le_opNorm _) (P.le_opNorm _))) (Q.le_opNorm _))
      _ ≤ _ := by
        dsimp only
        simp only [mul_add, add_mul]
        linarith [mul_nonneg (norm_nonneg R) (norm_nonneg (T y)),
          mul_nonneg (norm_nonneg P) (norm_nonneg (S y)),
          mul_nonneg (norm_nonneg R) (norm_nonneg (U y)),
          mul_nonneg (norm_nonneg P) (norm_nonneg (U y)),
          mul_nonneg (norm_nonneg Q) (norm_nonneg (S y)),
          mul_nonneg (norm_nonneg Q) (norm_nonneg (T y))]
  · intro y; simp only [map_neg, norm_neg]
  · intro y z
    simp only [map_sub]
    linarith [norm_sub_le (S y) (S z), norm_sub_le (T y) (T z), norm_sub_le (U y) (U z)]

private lemma floerMetric_nonneg' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (v : F.target.E) :
    0 ≤ F.floerMetric s x v v := by
  by_cases hv : v = 0
  · subst hv; simp [FloerCylinderInput.floerMetric]
  · exact (F.floerMetric_pos s x v hv).le

private lemma floerMetric_smul_left' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x (a • v) w = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma floerMetric_smul_right' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x v (a • w) = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, smul_eq_mul]

private def stripSet : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}

private lemma integrableOn_comp_add_strip {f : PlaneCoord → ℝ} (v : PlaneCoord) (hv0 : v 0 = 0)
    (hf : IntegrableOn f stripSet volume) :
    IntegrableOn (fun y : PlaneCoord => f (y + v)) stripSet volume ∧
    ∫ y in stripSet, f (y + v) = ∫ z in stripSet, f z := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' stripSet = stripSet := by
    ext y
    change (0 ≤ (y + v) 0 ∧ (y + v) 0 < 1) ↔ (0 ≤ y 0 ∧ y 0 < 1)
    have h0 : (y + v) 0 = y 0 := by simp [hv0]
    rw [h0]
  have hres : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict stripSet) (volume.restrict stripSet) := by
    have h1 := hmp.restrict_preimage_emb hme stripSet
    rwa [hpre] at h1
  exact ⟨(hres.integrable_comp_emb hme).2 hf, hres.integral_comp hme f⟩

private lemma cut_l2 :
    ∀ {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
      (φ : ℝ → ℝ) (c : ℝ)
      (_hφ_le : ∀ s : ℝ, |φ s| ≤ 1)
      (_hJ : ∀ s : ℝ, φ s ≠ 0 → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (_hmap : ∀ (t : FloerTime) (s : ℝ), φ s ≠ 0 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c))
      {w_src : m_src.W} {w_dst : m_dst.W}
      (_hrel : ∀ ξ, m_src.src.rel w_src ξ →
        m_dst.src.rel w_dst (fun y => φ (y 1) • ξ (y + !₂[0, c]))),
      floerL2NormSq m_dst w_dst ≤ floerL2NormSq m_src w_src
    := by
  intro T p₁ q₁ p₂ q₂ k δ a b φ c hφ hJ hu w z hr
  obtain ⟨ξ, hξ⟩ := a.src.isRealization.exists_rep w
  let v : PlaneCoord := !₂[0, c]
  let f : PlaneCoord → ℝ := fun y =>
    a.stage.includeData.1.raw.floerMetric (y 1) (floerPoint a.stage.map y) (ξ y) (ξ y)
  obtain ⟨hfi, hfe⟩ := integrableOn_comp_add_strip (f := f) v (by simp [v])
    (floerMetric_integrableOn a w w ξ ξ hξ hξ)
  have he : (∫ y in stripSet, f (y + v)) = floerL2NormSq a w :=
    hfe.trans (l2InnerVal_eq a w w ξ ξ hξ hξ).symm
  change l2InnerVal b z z ≤ _
  rw [l2InnerVal_eq b z z _ _ (hr _ hξ) (hr _ hξ), ← he]
  refine integral_mono (floerMetric_integrableOn b z z _ _ (hr _ hξ) (hr _ hξ)) hfi ?_
  intro y
  have hnn : 0 ≤ f (y + v) := floerMetric_nonneg' _ _ _ _
  change b.stage.includeData.1.raw.floerMetric (y 1) (floerPoint b.stage.map y)
    (φ (y 1) • ξ (y + v)) (φ (y 1) • ξ (y + v)) ≤ f (y + v)
  rw [floerMetric_smul_left' b.stage.includeData.1.raw _ _ (φ (y 1)) (ξ (y + v)),
    floerMetric_smul_right' b.stage.includeData.1.raw _ _ (φ (y 1)) (ξ (y + v)) (ξ (y + v))]
  by_cases h : φ (y 1) = 0
  · rw [h, zero_mul]; exact hnn
  have h1 : (y + v) 1 = y 1 + c := by simp [v]
  have hJy : b.stage.path.J (y 1) = a.stage.path.J ((y + v) 1) := by
    rw [h1]; exact hJ _ h
  have hp : floerPoint b.stage.map y = floerPoint a.stage.map (y + v) := by
    change b.stage.map.u ((y 0 : FloerTime), y 1) =
      a.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
    have h0 : (y + v) 0 = y 0 := by simp [v]
    rw [h0, h1, hu _ _ h]
  have hm : b.stage.includeData.1.raw.floerMetric (y 1) (floerPoint b.stage.map y)
      (ξ (y + v)) (ξ (y + v)) = f (y + v) := by
    change T.σ.omega (floerPoint b.stage.map y) _
      ((b.stage.path.J (y 1)).endo (floerPoint b.stage.map y) _) =
      T.σ.omega (floerPoint a.stage.map (y + v)) _
      ((a.stage.path.J ((y + v) 1)).endo (floerPoint a.stage.map (y + v)) _)
    rw [hp, hJy]
  rw [hm, ← mul_assoc, ← sq]
  exact mul_le_of_le_one_left hnn (by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hφ (y 1)) 2)

private lemma add_l2 {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (u v : m.W) :
    floerL2NormSq m (u + v) ≤ 2 * floerL2NormSq m u + 2 * floerL2NormSq m v := by
  let x : (⊤ : Submodule ℝ m.W) := ⟨u, Submodule.mem_top⟩
  let y : (⊤ : Submodule ℝ m.W) := ⟨v, Submodule.mem_top⟩
  have h := l2Inner_nonneg m (x - y)
  change l2Inner m (x + y) (x + y) ≤ 2 * l2Inner m x x + 2 * l2Inner m y y
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
  linarith

/-! ### Uniformization on the stabilized kernel -/
section PureFinDim

attribute [-instance]
  FloerModelledDatum.instW FloerModelledDatum.instSW
  FloerModelledDatum.instY FloerModelledDatum.instSY
  FloerModelledDatum.completeW FloerModelledDatum.completeY
  FloerTarget.group FloerTarget.space FloerTarget.topB
  FloerTarget.top FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

private lemma exists_quad_lower_bound_pure {K : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ)
    (hpos : ∀ x : K, x ≠ 0 → 0 < Real.sqrt (B x x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, c * ‖x‖ ≤ Real.sqrt (B x x) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  have hcont : Continuous (fun x : K => Real.sqrt (B x x)) := by
    refine Real.continuous_sqrt.comp ?_
    let b := Module.finBasis ℝ K
    have hform : (fun x : K => B x x) = fun x =>
        ∑ i, ∑ j, ((b.repr x i) * (b.repr x j)) * B (b i) (b j) := by
      ext x
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum B, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hform]
    refine continuous_finset_sum Finset.univ fun i _ =>
      continuous_finset_sum Finset.univ fun j _ => ?_
    exact ((((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional).mul
      (((Finsupp.lapply j).comp b.repr.toLinearMap).continuous_of_finiteDimensional)).mul continuous_const
  by_cases hS : (Metric.sphere (0 : K) 1).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : K) 1).exists_isMinOn hS hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx₀
      norm_num at hx₀
    have hc_pos : 0 < Real.sqrt (B x₀ x₀) := hpos x₀ hx₀_ne
    refine ⟨Real.sqrt (B x₀ x₀), hc_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [Real.sqrt_nonneg]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u : K := (‖x‖⁻¹) • x
      have hu : u ∈ Metric.sphere (0 : K) 1 := by
        dsimp only [u]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx,
          inv_mul_cancel₀ hnx.ne']
      have hle : Real.sqrt (B x₀ x₀) ≤ Real.sqrt (B u u) := hmin hu
      have hscale : Real.sqrt (B u u) = ‖x‖⁻¹ * Real.sqrt (B x x) := by
        have hBu : B u u = (‖x‖⁻¹) ^ 2 * B x x := by
          dsimp only [u]
          rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
          ring
        rw [hBu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnx.le)]
      rw [hscale] at hle
      exact (le_inv_mul_iff₀ hnx).mp hle |> fun h => by rwa [mul_comm]
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [Real.sqrt_nonneg]
    · exfalso
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact hS ⟨(‖x‖⁻¹) • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx,
          inv_mul_cancel₀ hnx.ne']⟩

private lemma exists_basis_coord_bound_pure {K : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] :
    ∃ (rdim : ℕ) (b : Basis (Fin rdim) ℝ K) (Ccoord : Fin rdim → ℝ),
      (∀ j : Fin rdim, 0 < Ccoord j) ∧
      ∀ (j : Fin rdim) (x : K), |b.repr x j| ≤ Ccoord j * ‖x‖ := by
  let rdim := Module.finrank ℝ K
  let b : Basis (Fin rdim) ℝ K := Module.finBasis ℝ K
  have hcoord_bd : ∀ j : Fin rdim, ∃ Cj : ℝ, 0 < Cj ∧ ∀ x : K, |b.repr x j| ≤ Cj * ‖x‖ := by
    intro j
    let L0 : K →ₗ[ℝ] ℝ := (Finsupp.lapply j).comp b.repr.toLinearMap
    let L : K →L[ℝ] ℝ := ⟨L0, L0.continuous_of_finiteDimensional⟩
    refine ⟨‖L‖ + 1, by positivity, fun x => ?_⟩
    have h1 := L.le_opNorm x
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (by nlinarith [norm_nonneg x])
  choose Ccoord hCcoord_pos hCcoord using hcoord_bd
  exact ⟨rdim, b, Ccoord, hCcoord_pos, hCcoord⟩

end PureFinDim

section Kernel
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m)

private lemma kernel_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ x : stabilizedKernel m.op C.L,
      d * ‖x‖ ≤ Real.sqrt (stabilizedL2NormSq m C.n x.1) := by
  haveI := stabilized_finite m.op C.L m.fredholm
  let pr : stabilizedKernel m.op C.L →ₗ[ℝ] Aux C.n :=
    (LinearMap.fst ℝ (Aux C.n) m.W).comp (LinearMap.ker (stabilizedValue m.op C.L)).subtype
  let pw : stabilizedKernel m.op C.L →ₗ[ℝ] (⊤ : Submodule ℝ m.W) :=
    ((LinearMap.snd ℝ (Aux C.n) m.W).comp (LinearMap.ker (stabilizedValue m.op C.L)).subtype).codRestrict
      ⊤ (fun _ => Submodule.mem_top)
  let B := (FloerGluingAssoc.stdAuxInnerProduct C.n).inner.compl₁₂ pr pr + (l2Inner m).compl₁₂ pw pw
  have hd : ∀ x : stabilizedKernel m.op C.L, B x x = stabilizedL2NormSq m C.n x.1 := by
    intro x
    change (∑ i : Fin C.n, x.1.1 i * x.1.1 i) + floerL2NormSq m x.1.2 = _
    simp only [stabilizedL2NormSq, sq]
  obtain ⟨d, hd0, h⟩ := exists_quad_lower_bound_pure B fun v hv => by
    rw [hd, Real.sqrt_pos]
    have h1 : 0 ≤ ∑ i : Fin C.n, (v.1.1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩ :=
      l2Inner_nonneg m _
    change 0 < (∑ i : Fin C.n, (v.1.1 i) ^ 2) +
      l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩
    by_contra hle
    have hsum0 : (∑ i : Fin C.n, (v.1.1 i) ^ 2) = 0 := by linarith
    have hl20 : l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩ = 0 := by linarith
    have hv1 : v.1.1 = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hv2 : v.1.2 = 0 := congrArg Subtype.val ((l2Inner_pos m ⟨v.1.2, Submodule.mem_top⟩).mp hl20)
    exact hv (Subtype.ext (Prod.ext hv1 hv2))
  exact ⟨d, hd0, fun x => by rw [← hd]; exact h x⟩

private def weightedDs (e : FloerEnd T) (J : AlmostComplexStructure T.I T.M)
    (r : ℝ) (z : PlaneCoord) : T.E →ₗ[ℝ] (PlaneCoord →L[ℝ] T.E) where
  toFun v := r • endpointProjDs e J z v
  map_add' v w := by
    ext t
    simp only [endpointProjDs, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.add_apply, map_add, smul_add]
    module
  map_smul' a v := by
    ext t
    simp only [endpointProjDs, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smulRight_apply, _root_.map_smul, RingHom.id_apply]
    module

/-- Sum a finite family of represented images. The supplied target may
have an arbitrary representative, so the last equality is only a.e. -/
private lemma sum_rep {n : ℕ} (v : Fin n → stabilizedKernel m.op C.L) (u : Fin n → m.Y)
    (A : PlaneCoord → T.E →ₗ[ℝ] (PlaneCoord →L[ℝ] T.E))
    (hu : ∀ i ξ, m.src.rel (v i).1.2 ξ → m.tgt.rel (u i) (fun z => A z (ξ z)))
    (r : Fin n → ℝ) (x : stabilizedKernel m.op C.L) (hx : ∑ i, r i • v i = x)
    (y : m.Y) (ξ : PlaneCoord → T.E) (θ : PlaneCoord → PlaneCoord →L[ℝ] T.E)
    (hξ : m.src.rel x.1.2 ξ) (hθ : m.tgt.rel y θ)
    (he : ∀ᵐ z : PlaneCoord, θ z = A z (ξ z)) : y = ∑ i, r i • u i := by
  classical
  have hsum (s : Finset (Fin n)) :
      ∃ η, m.src.rel (∑ i ∈ s, r i • v i).1.2 η ∧
        m.tgt.rel (∑ i ∈ s, r i • u i) (fun z => A z (η z)) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨η, hη⟩ := m.src.isRealization.exists_rep 0
      obtain ⟨τ, hτ⟩ := m.tgt.isRealization.exists_rep 0
      refine ⟨0, ?_, ?_⟩
      · simpa only [Finset.sum_empty, zero_smul] using m.src.isRealization.rel_smul 0 0 η hη
      · simpa only [Finset.sum_empty, zero_smul, Pi.zero_apply, map_zero] using
          m.tgt.isRealization.rel_smul 0 0 τ hτ
    | @insert j s hj ih =>
      obtain ⟨η, hη, ht⟩ := ih
      obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep (v j).1.2
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine ⟨r j • ζ + η, m.src.isRealization.rel_add _ _ _ _
        (m.src.isRealization.rel_smul _ _ _ hζ) hη, ?_⟩
      have eq : (fun z => A z ((r j • ζ + η) z)) =
          r j • (fun z => A z (ζ z)) + (fun z => A z (η z)) := by
        funext z; simp only [Pi.add_apply, Pi.smul_apply, map_add, _root_.map_smul]
      rw [eq]
      exact m.tgt.isRealization.rel_add _ _ _ _
        (m.tgt.isRealization.rel_smul _ _ _ (hu j _ hζ)) ht
  obtain ⟨η, hη, ht⟩ := hsum Finset.univ
  rw [hx] at hη
  refine m.tgt.rel_injective hθ (m.tgt.ae_rep _ _ _ ht ?_ (m.tgt.isRealization.rep_mem _ _ hθ))
  filter_upwards [sourceModel_rel_ae_eq m.src hη hξ, he] with z hz hz'
  exact (congrArg (A z) hz).trans hz'.symm

end Kernel

private lemma self_tail (H : EndpointLeftIterTubeProjBundle) :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m)
      {R₀ : ℕ} (_hSmooth : IsSmoothEndConstantAt m R₀)
      (b_end : Bool) {ψ : ℝ → ℝ} (_hψ : ContDiff ℝ ∞ ψ)
      (_hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0)
      {ε : ℝ} (_hε : 0 < ε),
      let e : FloerEnd T := floerOrbitAt p q b_end
      let Je : AlmostComplexStructure T.I T.M := if b_end then m.stage.path.plus else m.stage.path.minus
      ∃ c₀ : ℝ, (R₀ : ℝ) + 4 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        ∀ (x : stabilizedKernel m.op C.L) (y : m.Y) (ξ : PlaneCoord → T.E)
          (θ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          m.src.rel x.1.2 ξ →
          m.tgt.rel y θ →
          (∀ᵐ z : PlaneCoord, θ z = ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z)) →
          ‖y‖ ≤ ε * Real.sqrt (stabilizedL2NormSq m C.n x.1)
    := by
  intro T p q k δ m C R₀ hSmooth b ψ hψ hs ε hε
  let e := floerOrbitAt p q b
  let J := if b then m.stage.path.plus else m.stage.path.minus
  let A := fun (c : ℝ) (z : PlaneCoord) => weightedDs e J (ψ ((if b then z 1 else -z 1) - c)) z
  haveI := stabilized_finite m.op C.L m.fredholm
  obtain ⟨d, hd, hl⟩ := kernel_lower m C
  obtain ⟨n, v, K, hK, hk⟩ :=
    exists_basis_coord_bound_pure (K := stabilizedKernel m.op C.L)
  let B := ∑ i, K i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (hK i).le
  let ρ := ε * d / (B + 1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hp (i : Fin n) : ∃ R : ℝ, ∀ c ≥ R, ∃ u : m.Y,
      (∀ ξ, m.src.rel (v i).1.2 ξ → m.tgt.rel u (fun z => A c z (ξ z))) ∧ ‖u‖ ≤ ρ := by
    obtain ⟨R, _, hR⟩ :=
      H.selfTailProjDs_tendsto_zero m hSmooth b hψ hs (v i).1.2 hρ
    exact ⟨R, hR⟩
  choose R hR using hp
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  refine ⟨max ((R₀ : ℝ) + 4) M, le_max_left _ _, fun c hc => ?_⟩
  choose u hu hub using fun i => hR i c
    ((hM (Set.mem_range_self i)).trans ((le_max_right _ _).trans hc))
  intro x y ξ θ hξ hθ hθ'
  rw [sum_rep m C v u (A c) hu (fun i => v.repr x i) x (v.sum_repr x) y ξ θ hξ hθ hθ']
  have hbudget : B * ρ ≤ ε * d := by
    calc
      B * ρ ≤ (B + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = ε * d := mul_div_cancel₀ _ (by positivity : B + 1 ≠ 0)
  calc
    ‖∑ i, v.repr x i • u i‖ ≤ ∑ i, ‖v.repr x i • u i‖ := norm_sum_le _ _
    _ ≤ ∑ i, K i * (ρ * ‖x‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hk i x) (hub i) (norm_nonneg _) (mul_nonneg (hK i).le
        (norm_nonneg _))).trans_eq (by ring)
    _ = B * ρ * ‖x‖ := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ ε * d * ‖x‖ := mul_le_mul_of_nonneg_right hbudget (norm_nonneg x)
    _ ≤ ε * Real.sqrt (stabilizedL2NormSq m C.n x.1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl x) hε.le

private lemma supp_right {φ : ℝ → ℝ} {a : ℝ} (h : ∀ s ≤ a, φ s = 0) :
    tsupport φ ⊆ Ioi (a - 1) :=
  supp_of_zero_cover (U := Iio a) isOpen_Iio
    (fun s => by simp only [mem_Iio, mem_Ioi]; by_cases hs : s < a <;> first | exact Or.inl hs | exact Or.inr (by linarith))
    fun s hs => h _ (le_of_lt hs)

private lemma supp_left {φ : ℝ → ℝ} {b : ℝ} (h : ∀ s ≥ b, φ s = 0) :
    tsupport φ ⊆ Iio (b + 1) :=
  supp_of_zero_cover (U := Ioi b) isOpen_Ioi
    (fun s => by simp only [mem_Iio, mem_Ioi]; by_cases hs : b < s <;> first | exact Or.inl hs | exact Or.inr (by linarith))
    fun s hs => h _ (le_of_lt hs)

private lemma supp_band {φ : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ≤ a, φ s = 0) (g : ∀ s ≥ b, φ s = 0) :
    tsupport φ ⊆ Ioo (a - 1) (b + 1) :=
  fun _ hs => ⟨supp_right h hs, supp_left g hs⟩

/-- The operators and bounds needed in both stages of left iterated gluing. -/
theorem proved : EndpointLeftIterShiftOpsStep := by
  intro H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, @weakEquation_cutShift, @solve₂, @solve₃,
    @self_tail H, @cut_l2, @add_l2, @target_rep_ae'⟩
  · intro T p q₁ q₂ k δ a b φ hφ l r c hz ho hu
    exact source_cut a b φ c _ hφ isOpen_Ioi (supp_right hz)
      (fun t s hs => hu t s (le_of_lt hs)) (.inr ⟨rfl, r, ho⟩) (.inl ⟨l, hz⟩)
  · intro T p₁ p₂ q k δ a b φ hφ r l c hz ho hu
    exact source_cut a b φ c _ hφ isOpen_Iio (supp_left hz)
      (fun t s hs => hu t s (le_of_lt hs)) (.inl ⟨r, hz⟩) (.inr ⟨rfl, l, ho⟩)
  · intro T p₁ q₁ p₂ q₂ k δ a b φ hφ l r c hl hr hu
    exact source_cut a b φ c _ hφ isOpen_Ioo (supp_band hl hr)
      (fun t s hs => hu t s hs.1.le hs.2.le) (.inl ⟨r, hr⟩) (.inl ⟨l, hl⟩)
  · intro T p q₁ q₂ k δ a b φ hφ l r c hz ho hJ hu
    exact target_cut a b φ c _ hφ isOpen_Ioi (supp_right hz)
      (fun t s hs => hu t s (le_of_lt hs)) (.inr ⟨rfl, r, ho⟩) (.inl ⟨l, hz⟩)
      (fun s hs => hJ s (le_of_lt hs))
  · intro T p₁ p₂ q k δ a b φ hφ r l c hz ho hJ hu
    exact target_cut a b φ c _ hφ isOpen_Iio (supp_left hz)
      (fun t s hs => hu t s (le_of_lt hs)) (.inl ⟨r, hz⟩) (.inr ⟨rfl, l, ho⟩)
      (fun s hs => hJ s (le_of_lt hs))
  · intro T p₁ q₁ p₂ q₂ k δ a b φ hφ l r c hl hr hJ hu
    exact target_cut a b φ c _ hφ isOpen_Ioo (supp_band hl hr)
      (fun t s hs => hu t s hs.1.le hs.2.le) (.inl ⟨r, hr⟩) (.inl ⟨l, hl⟩)
      (fun s hs => hJ s hs.1.le hs.2.le)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.ShiftOps

end
