import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Band
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

/-- Closed graph argument for a weighted shift on a fixed band.
Only membership of shifted representatives has to be established geometrically. -/
theorem band_transform (R : ℝ) (v : PlaneCoord) (r : PlaneCoord → ℝ)
    (h : ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), η ∈ m.tgt.choice.targetCarrier →
      (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
      (fun y => r y • η (y + v)) ∈ n.tgt.choice.targetCarrier) :
    ∃ A : band m.tgt R →L[ℝ] n.Y, ∀ (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      n.tgt.rel (A x) (fun y => r y • η (y + v)) := by
  let E := band m.tgt R
  haveI : CompleteSpace E := (band_closed m.tgt R).completeSpace_coe
  haveI : T2Space T.E := t2Space_of_normed
  haveI : T2Space m.stage.includeData.1.raw.target.E := t2Space_of_normed
  have hx : ∀ x : E, ∃ z : n.Y, ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m.tgt.rel x η → n.tgt.rel z (fun y => r y • η (y + v)) := by
    intro x
    obtain ⟨α,hα,hR⟩ := x.property
    obtain ⟨z,hz⟩ := n.tgt.isRealization.surj _ (h α (m.tgt.isRealization.rep_mem _ _ hα) hR)
    refine ⟨z, fun η hη => targetModel_rel_of_ae _ hz ?_⟩
    filter_upwards [Seminorm.ae_shift v (targetModel_rel_ae_eq _ hα hη)] with y hy
    rw [hy]
  choose A hA using hx
  let B : E →ₗ[ℝ] n.Y :=
    { toFun := A
      map_add' := by
        intro x y
        obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (x : m.Y)
        obtain ⟨β,hβ⟩ := m.tgt.isRealization.exists_rep (y : m.Y)
        refine n.tgt.rel_injective (hA (x + y) _ (m.tgt.isRealization.rel_add _ _ _ _ hα hβ)) ?_
        simpa only [Pi.add_apply, smul_add, Pi.add_def] using
          n.tgt.isRealization.rel_add _ _ _ _ (hA x α hα) (hA y β hβ)
      map_smul' := by
        intro c x
        obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (x : m.Y)
        refine n.tgt.rel_injective (hA (c • x) _ (m.tgt.isRealization.rel_smul c _ _ hα)) ?_
        simp only [Pi.smul_apply, smul_comm (r _) c]
        exact n.tgt.isRealization.rel_smul c _ _ (hA x α hα) }
  have hc : Continuous B := by
    refine B.continuous_of_seq_closed_graph fun u w z hu hz => ?_
    obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (w : m.Y)
    obtain ⟨β,hβ⟩ := n.tgt.isRealization.exists_rep z
    choose η hη using fun i => m.tgt.isRealization.exists_rep (u i : m.Y)
    have hsub := tendsto_iff_norm_sub_tendsto_zero.1 (E.subtypeL.continuous.continuousAt.tendsto.comp hu)
    have hsub' := tendsto_iff_norm_sub_tendsto_zero.1 hz
    have hev : ∀ j : ℕ, ∀ᶠ i in atTop, ‖(u i : m.Y) - w.val‖ ≤ (1/2 : ℝ)^j ∧
        ‖B (u i) - z‖ ≤ (1/2 : ℝ)^j := by
      intro j
      have hpos : (0 : ℝ) < (1/2 : ℝ)^j := by positivity
      filter_upwards [hsub.eventually (Iic_mem_nhds hpos), hsub'.eventually (Iic_mem_nhds hpos)]
        with i hi hj
      exact ⟨hi,hj⟩
    obtain ⟨φ,_,hφ⟩ := extraction_forall_of_eventually hev
    have h1 := ae_tendsto_fast m.tgt (fun j => hη (φ j)) hα (fun j => (hφ j).1)
    have h2 := ae_tendsto_fast n.tgt (fun j => hA _ _ (hη (φ j))) hβ (fun j => (hφ j).2)
    have he : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
        (r y • α (y + v)) (planeDir d) = β y (planeDir d) := by
      intro d
      filter_upwards [Seminorm.ae_shift v (h1 d), h2 d] with y hy hy'
      exact tendsto_nhds_unique (hy.const_smul (r y)) hy'
    refine n.tgt.rel_injective hβ (targetModel_rel_of_ae n.tgt (hA w α hα) ?_)
    filter_upwards [he 0, he 1] with y h0 h1'
    refine ContinuousLinearMap.ext fun a => ?_
    have ea : a = a 0 • planeDir 0 + a 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [ea, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      _root_.map_smul]
    exact congrArg₂ (· + ·) (congrArg (a 0 • ·) h0) (congrArg (a 1 • ·) h1')
  exact ⟨⟨B,hc⟩, hA⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
