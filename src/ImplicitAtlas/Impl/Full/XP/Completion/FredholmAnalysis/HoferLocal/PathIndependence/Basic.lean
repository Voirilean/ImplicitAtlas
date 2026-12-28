import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.CompactReduction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.Basic

/-!
# Path independence of Floer orientation transport ([FH93, Theorem 2])

Parent reduction for `XT3_FA2_HOFER_LOCAL_FH93`:
1. Reduces `t₁.orientation h = t₂.orientation h` to triviality of the self-transport loop
   `transportConcat t₁ (transportRev t₂)` via `HoferLocal.Coherence`.
2. Conjugates an arbitrary self-transport loop to a fixed-weight, end-fixed smooth unitary loop
   `L : FloerUnitaryLoop m₀` via `UnitaryLoop.proved`.
3. Identifies `pathTransport h L.path` with `compactComparison` via `CompactReduction.proved` and
   `DeterminantFamily.determinantFamilyAnalysis` (`TransportLaws`).
4. Concludes triviality of the resulting gauge monodromy via `GaugeSign.proved`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

private def unitaryLoopToGauge {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (L : FloerUnitaryLoop m) :
    FloerEndFixedUnitaryGauge m where
  smooth_map := L.smooth_map
  e := L.gaugeW
  f := L.gaugeY
  g := L.family.srcTransport 1
  g_periodic := L.transport_periodic 1
  g_smooth := by
    intro x₀
    have h := L.transport_smooth_in_y 1 x₀ x₀
    rw [L.family.map_one] at h
    simpa only [and_self] using h
  g_complex := by
    intro y v
    have h := L.transport_complex 1 y v
    rwa [L.family.path_one, L.family.map_one] at h
  g_symp := by
    intro y v w
    have h := L.transport_symp 1 y v w
    rwa [L.family.map_one] at h
  endCut := L.endCut
  g_end := L.transport_end_id 1
  src_rep := by
    letI := L.family.normedWs
    letI := L.family.spaceWs
    intro w ξ hξ
    obtain ⟨ξ₀, hξ₀⟩ := m.src.isRealization.exists_rep w
    have h0 : (L.family.src 0).rel (L.family.Φ 0 (L.gaugeW w)) ξ :=
      L.family.entry_rep (L.gaugeW w) ξ hξ
    have h1 : (L.family.src 1).rel (L.family.Φ 1 (L.gaugeW w))
        (fun y => L.family.srcTransport 1 y (ξ y)) :=
      L.family.src_rep 1 (L.gaugeW w) ξ h0
    have h1' : (L.family.src 1).rel (L.family.Φ 1 (L.gaugeW w)) ξ₀ :=
      L.family.entry_rep' w ξ₀ hξ₀
    have hae : AEEqOnPlane ξ₀ (fun y => L.family.srcTransport 1 y (ξ y)) :=
      sourceModel_rel_ae_eq (L.family.src 1) h1' h1
    exact sourceModel_rel_of_ae m.src hξ₀ hae
  tgt_rep := by
    letI := L.family.normedYs
    letI := L.family.spaceYs
    intro w η hη
    obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep w
    have h0 : (L.family.tgt 0).rel (L.family.Ψ 0 (L.gaugeY w)) η :=
      L.family.exit_rep (L.gaugeY w) η hη
    have h1 : (L.family.tgt 1).rel (L.family.Ψ 1 (L.gaugeY w))
        (fun y => (L.family.tgtTransport 1 y : T.E →L[ℝ] T.E).comp (η y)) :=
      L.family.tgt_rep 1 (L.gaugeY w) η h0
    have h1' : (L.family.tgt 1).rel (L.family.Ψ 1 (L.gaugeY w)) η₀ :=
      L.family.exit_rep' w η₀ hη₀
    have hae : AEEqOnPlane η₀
        (fun y => (L.family.srcTransport 1 y : T.E →L[ℝ] T.E).comp (η y)) := by
      have hae0 := targetModel_rel_ae_eq (L.family.tgt 1) h1' h1
      filter_upwards [hae0] with y hy
      rw [hy, L.transport_eq 1 y]
    exact targetModel_rel_of_ae m.tgt hη₀ hae

private theorem unitaryLoop_orientation_eq_refl (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (L : FloerUnitaryLoop m) :
    L.toTransport.orientation h = LinearEquiv.refl ℤ m.orientation := by
  obtain ⟨_, _, _, h₀, gComp, hl₀⟩ := determinantFamilyAnalysis
  have hcompAll : ∀ s : unitInterval,
      IsCompactOperator (fun w => ((L.path s).val - (L.path 0).val) w) :=
    CompactReduction.proved T p q k δ m L
  have h0eq : (L.path 0).val =
      conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y) :=
    congrArg Subtype.val L.path.source
  have h1eq : (L.path 1).val = conjugated m.op L.gaugeW L.gaugeY :=
    congrArg Subtype.val L.path.target
  have hk_path : IsCompactOperator
      (fun w => ((⟨conjugated m.op L.gaugeW L.gaugeY, L.conj1.fredholm⟩ : Locus m.W m.Y).val -
        (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), L.conj0.fredholm⟩ : Locus m.W m.Y).val) w) := by
    simpa only [h0eq, h1eq] using hcompAll 1
  have hk_all : ∀ s : unitInterval,
      IsCompactOperator
        (fun w => ((L.path s).val -
          (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
            (ContinuousLinearEquiv.refl ℝ m.Y), L.conj0.fredholm⟩ : Locus m.W m.Y).val) w) := by
    intro s
    simpa only [h0eq] using hcompAll s
  have hpt_indep : pathTransport h L.path = pathTransport h₀ L.path :=
    carries_unique (pathTransport_spec h L.path) (pathTransport_spec h₀ L.path)
  have hpt_cmp : pathTransport h₀ L.path =
      compactComparison h₀ gComp
        ⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), L.conj0.fredholm⟩
        ⟨conjugated m.op L.gaugeW L.gaugeY, L.conj1.fredholm⟩ hk_path :=
    (hl₀ _ _ L.path).2.2.2 hk_path hk_all
  have hgauge := GaugeSign.proved h₀ gComp T p q k δ m (unitaryLoopToGauge L)
    L.conj0 L.conj1 hk_path
  unfold FloerTransport.orientation FloerUnitaryLoop.toTransport
  dsimp only
  rw [hpt_indep, hpt_cmp]
  exact hgauge

theorem proved : ∀ h : FamilyDet.PathLifting, FloerTransportPathIndependent h := by
  intro h T p q k δ m m' t₁ t₂
  let t₂' : FloerTransport m' m := transportRev t₂
  let tloop : FloerTransport m m := transportConcat t₁ t₂'
  have ht₂' : t₂'.orientation h = (t₂.orientation h).symm := rev_orientation h t₂
  have htloop : tloop.orientation h = (t₁.orientation h).trans (t₂'.orientation h) :=
    concat_orientation h t₁ t₂'
  obtain ⟨δ₀, m₀, L, e, hconj⟩ := UnitaryLoop.proved h T p q k δ m tloop
  have htriv : tloop.orientation h = LinearEquiv.refl ℤ m.orientation := by
    rw [hconj, unitaryLoop_orientation_eq_refl h L]
    ext x
    simp
  apply LinearEquiv.ext
  intro x
  have h1 : (t₂.orientation h).symm ((t₁.orientation h) x) = x := by
    have hx := LinearEquiv.congr_fun (htloop.symm.trans htriv) x
    simpa only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, ht₂'] using hx
  have h2 := congrArg (t₂.orientation h) h1
  simpa using h2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence
end
