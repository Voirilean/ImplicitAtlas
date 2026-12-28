import ImplicitAtlas.Specs.Full.EL.FloerPulledFormula
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
# Reduction of the patch part (C.13.2) to the local formula and the coefficient estimate

The representative of `pull D x w` along the reference map is, in a chart of `u₀`, the explicit
first order expression `floerPulledValue` of a representative of `w` (`FloerTransportedJetFormula`);
the variation in `x` of this expression is small in `W^{k-1,2}` near `x₁` on finitely many basic
neighbourhoods (`FloerPulledDifferenceEstimate`), in terms of the `W^{k,2}` norm of the source
representative on a slightly larger region, which is bounded by `‖w‖` (`patchBound`).
-/

noncomputable section
open Filter Topology MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Manifold ContDiff ENNReal

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by simp⟩

private theorem zero_weakDeriv (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => 0) := by
  refine ⟨?_, ?_, fun φ _ => by simp⟩ <;>
    exact continuous_const.locallyIntegrable.locallyIntegrableOn U

private theorem zero_word (U : Set PlaneCoord) : ∀ w : List PlaneCoord,
    chartWeakDerivWord U w (fun _ => (0 : ℝ)) (fun _ => 0)
  | [] => Filter.EventuallyEq.rfl
  | v :: w => ⟨fun _ => 0, zero_word U w, zero_weakDeriv U v⟩

private theorem zero_enorm (U : Set PlaneCoord) (k : ℕ) :
    chartSobolevENorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
  have hj : HasChartWeakJet U k 2 (fun _ => (0 : ℝ)) (fun _ _ => 0) := fun ab _ =>
    ⟨zero_word U _, zero_memℒp⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h : chartSobolevNormPow U k 2 (fun _ => (0 : ℝ)) = 0 := by
    refine le_antisymm (le_trans (iInf₂_le _ hj) ?_) (zero_le _)
    simp [chartJetNormPow, h2, ENNReal.zero_rpow_of_pos (two_pos : (0 : ℝ) < 2)]
  unfold chartSobolevENorm
  rw [h, h2]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

private theorem exists_weak {n : ℕ} {V : Set PlaneCoord} {k : ℕ} (hk : 0 < k)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsChartSobolevVec V k 2 f) :
    ∃ D : Fin 2 → PlaneCoord → Fin n → ℝ, ∀ i, chartWeakDerivVec V (planeDir i) f (D i) := by
  choose G hG using hf
  exact ⟨fun d y i => G i (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.unitMultiIndex d) y,
    fun d i =>
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.unit_weakDeriv
        hk (hG i) d⟩

private theorem continuous_outward {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) : Continuous (u.outward true) := by
  change Continuous fun y : PlaneCoord => u.u ((y 0 : FloerTime), y 1)
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  exact u.u.continuous.comp ((continuous_quotient_mk'.comp h0).prod_mk h1)

/-- A region of compact closure mapped into a chart by two maps has a slightly larger one. -/
private theorem exists_thicken {T : FloerTarget} {p q : FloerEnd T}
    (u v : FloerCylinderMap T p q) (a : T.M) (V : Set PlaneCoord) (hc : IsCompact (closure V))
    (hu : u.inPatch a V) (hv : v.inPatch a V) :
    ∃ V' : Set PlaneCoord, IsOpen V' ∧ closure V ⊆ V' ∧ IsCompact (closure V') ∧
      u.inPatch a V' ∧ v.inPatch a V' := by
  have hO : IsOpen (u.outward true ⁻¹' (extChartAt T.I a).source ∩
      v.outward true ⁻¹' (extChartAt T.I a).source) :=
    ((isOpen_extChartAt_source a).preimage (continuous_outward u)).inter
      ((isOpen_extChartAt_source a).preimage (continuous_outward v))
  obtain ⟨ε, hε, hsub⟩ := hc.exists_cthickening_subset_open hO (fun y hy => ⟨hu hy, hv hy⟩)
  have hcl : closure (Metric.thickening ε (closure V)) ⊆ Metric.cthickening ε (closure V) :=
    Metric.closure_thickening_subset_cthickening _ _
  refine ⟨Metric.thickening ε (closure V), Metric.isOpen_thickening,
    Metric.self_subset_thickening hε _,
    hc.cthickening.of_isClosed_subset isClosed_closure hcl,
    fun y hy => (hsub (hcl hy)).1, fun y hy => (hsub (hcl hy)).2⟩

set_option maxHeartbeats 1000000 in
/-- **The patch part of the operator difference**, from the local formula and the estimate of the
variation of its coefficients. -/
theorem of_parts (hJet : FloerTransportedJetFormula) (hEst : FloerPulledDifferenceEstimate) :
    FloerOperatorDifferenceCore := by
  intro T p q k δ x₀ U
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  intro hU hx₀ g D hD x₁ ε hε
  obtain ⟨R0, s0, rfl⟩ := FloerStage.covers x₀
  suffices h : ∀ (j : Fin g.toTrivialization.tgtRef.choice.m) (d : Fin 2), ∀ᶠ x in 𝓝 x₁,
      ∀ (w : g.W) (η η₁ : FloerForms s0.includeData.1.raw),
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x w) η →
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x₁ w) η₁ →
          chartSobolevNormVec (g.toTrivialization.tgtRef.choice.patch j).region (k - 1) 2
              ((g.toTrivialization.tgtRef.choice.patch j).expr
                (fun y => (η y - η₁ y) (planeDir d))) ≤ ε * ‖w‖ by
    have hall := eventually_all.2 fun j => eventually_all.2 (h j)
    filter_upwards [hall] with x hx w η η₁ hη hη₁ j d
    exact hx j d w η η₁ hη hη₁
  intro j d
  obtain ⟨x₁v, hx₁U⟩ := x₁
  obtain ⟨R1, s1, rfl⟩ := FloerStage.covers x₁v
  set P := g.toTrivialization.tgtRef.choice.patch j with hPdef
  have hk6 : 6 ≤ k := s0.small.1
  have hk1 : 0 < k := by omega
  have hin0 : s0.map.inPatch P.base P.region := P.inPatch
  have hin1 : s1.map.inPatch P.base P.region := by
    obtain ⟨_, _, hm, hpat⟩ := g.same_tgt_choice ⟨s1.includeData, hx₁U⟩
    have h := hpat (j.cast hm.symm)
    dsimp only at h
    obtain ⟨hb, hr, -⟩ := h
    have hin := ((g.toTrivialization.tgtModel ⟨s1.includeData, hx₁U⟩).choice.patch
      (j.cast hm.symm)).inPatch
    have e : (j.cast hm.symm).cast hm = j := by ext; rfl
    rw [e] at hb hr
    have hb' : ((g.toTrivialization.tgtModel ⟨s1.includeData, hx₁U⟩).choice.patch
        (j.cast hm.symm)).base = P.base := hb
    have hr' : ((g.toTrivialization.tgtModel ⟨s1.includeData, hx₁U⟩).choice.patch
        (j.cast hm.symm)).region = P.region := hr
    rw [hb', hr'] at hin
    exact hin
  obtain ⟨V', hV'o, hVV', hV'c, hin0', hin1'⟩ :=
    exists_thicken s0.map s1.map P.base P.region P.isCompact_closure hin0 hin1
  have hb : ∀ y, Function.Bijective (g.transport.complexMap (s0.path.J (y 1)) (s1.path.J (y 1))
      (s0.map.outward true y) (s1.map.outward true y)) := by
    intro y
    have h := g.tgtTransport_eq ⟨s1.includeData, hx₁U⟩ y
    let τ : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport ⟨s1.includeData, hx₁U⟩ y
    have e : ∀ v, g.transport.complexMap (s0.path.J (y 1)) (s1.path.J (y 1))
        (s0.map.outward true y) (s1.map.outward true y) v = τ v := fun v => (h v).symm
    exact ⟨fun a b hab => τ.injective ((e a).symm.trans (hab.trans (e b))),
      fun c => ⟨τ.symm c, (e _).trans (τ.apply_symm_apply c)⟩⟩
  let P' : FloerPatch s0.includeData.1.raw :=
    ⟨P.base, P.dim, P.frame, V', hV'o, hV'c, hin0'⟩
  obtain ⟨Cb, hCb, hbound⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.patchBound
      s0.includeData.1 g.toTrivialization.srcRef.choice k
      (show 4 ≤ k by omega) (le_refl k) P'
  have hε' : 0 < ε / (Cb + 1) := by positivity
  obtain ⟨S, hS, hest⟩ := hEst T p q k δ g.transport s0.path s1.path s1.small s0.map s1.map
    s0.weighted s1.weighted (fun y => g.inDiagNbhd ⟨s1.includeData, hx₁U⟩ y) hb P.base P.region V'
    P.isOpen_region hV'o ⟨P.isCompact_closure, hVV'⟩ hV'c hin0' hin1' P.dim P.frame
    (ε / (Cb + 1)) hε'
  let S0 : Set (FloerPair T p q) := {z | z.2.inPatch P.base V' ∧
    ∀ i, chartSobolevENorm V' k 2 (fun y => z.2.coord P.base P.frame y i -
      s1.map.coord P.base P.frame y i) < ENNReal.ofReal 1}
  have hS0 : FloerBasic k δ (fun _ => Set.univ) 0 S0 :=
    .core s1.map s1.weighted P.base V' hV'o hV'c hin1' P.dim P.frame 1 one_pos
  have hS0mem : (s1.path, s1.map) ∈ S0 := by
    refine ⟨hin1', fun i => ?_⟩
    simp only [sub_self, zero_enorm, ENNReal.ofReal_one]
    exact zero_lt_one
  -- the neighbourhood of `x₁`
  let O : Set (FloerParameterFiber T p q k δ) :=
    {x | (∀ t ∈ S, (x.castPath, x.castMap) ∈ t) ∧ (x.castPath, x.castMap) ∈ S0}
  have hO : IsOpen O := by
    refine isOpen_iSup_iff.2 fun R => isOpen_coinduced.2 ?_
    have hgen : IsOpen[TopologicalSpace.generateFrom
        {t : Set (FloerPair T p q) | FloerBasic k δ (fun _ => Set.univ) 0 t}]
        ((⋂ t ∈ S, t) ∩ S0) := by
      letI := TopologicalSpace.generateFrom
        {t : Set (FloerPair T p q) | FloerBasic k δ (fun _ => Set.univ) 0 t}
      exact (isOpen_biInter_finset fun t ht =>
        TopologicalSpace.isOpen_generateFrom_of_mem (hS t ht).1).inter
        (TopologicalSpace.isOpen_generateFrom_of_mem hS0)
    refine ⟨_, hgen, ?_⟩
    ext a
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have hmem : s1.includeData ∈ O := ⟨fun t ht => (hS t ht).2, hS0mem⟩
  have hnhds : {x : U | x.1 ∈ O} ∈ 𝓝 (⟨s1.includeData, hx₁U⟩ : U) :=
    (hO.preimage continuous_subtype_val).mem_nhds hmem
  filter_upwards [hnhds] with x hx w η η₁ hη hη₁
  obtain ⟨xv, hxU⟩ := x
  obtain ⟨R, s, rfl⟩ := FloerStage.covers xv
  have hxS : ∀ t ∈ S, (s.path, s.map) ∈ t := hx.1
  have hin : s.map.inPatch P.base V' := hx.2.1
  -- the source representative
  obtain ⟨ξ, hξ⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
  have hξc := g.toTrivialization.srcRef.isRealization.rep_mem _ _ hξ
  have hξn := g.toTrivialization.srcRef.isRealization.norm_rep _ _ hξ
  have hχ : IsChartSobolevVec V' k 2 (P'.expr ξ) := hξc.2.1 P'
  have hU0 : IsChartSobolevVec V' k 2 (s0.map.coord P.base P.frame) :=
    s0.weighted.1 P.base V' hV'o hV'c hin0' P.dim P.frame
  have hUx : IsChartSobolevVec V' k 2 (s.map.coord P.base P.frame) :=
    s.weighted.1 P.base V' hV'o hV'c hin P.dim P.frame
  have hU1 : IsChartSobolevVec V' k 2 (s1.map.coord P.base P.frame) :=
    s1.weighted.1 P.base V' hV'o hV'c hin1' P.dim P.frame
  obtain ⟨U₀, hdU0⟩ := exists_weak hk1 hU0
  obtain ⟨Ux, hdUx⟩ := exists_weak hk1 hUx
  obtain ⟨U1, hdU1⟩ := exists_weak hk1 hU1
  obtain ⟨dχ, hdχ⟩ := exists_weak hk1 hχ
  -- the local formula at a point of `U`
  have jet : ∀ (Ry : ℕ) (sy : FloerStage T p q k δ Ry) (hy : sy.includeData ∈ U),
      sy.map.inPatch P.base V' → ∀ (Uy : Fin 2 → PlaneCoord → Fin P.dim → ℝ),
      IsChartSobolevVec V' k 2 (sy.map.coord P.base P.frame) →
      (∀ i, chartWeakDerivVec V' (planeDir i) (sy.map.coord P.base P.frame) (Uy i)) →
      ∀ (C : FloerConnectionData ⟨T, p, q, sy.path, sy.map, k, δ, sy.small⟩)
        (η₀ : FloerForms s0.includeData.1.raw),
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D ⟨sy.includeData, hy⟩ w) η₀ →
        FloerWeakEquation C .trajectory
          (floerTransportSection (g.toTrivialization.srcTransport ⟨sy.includeData, hy⟩) ξ)
          (floerTransportForm (g.toTrivialization.tgtTransport ⟨sy.includeData, hy⟩) η₀) →
        ∀ᵐ y ∂(volume.restrict V'),
          P.frame (T.toCoords P.base (s0.map.outward true y) (η₀ y (planeDir d))) =
            floerPulledCoords C g.transport s0.path s0.map P.base P.frame U₀ Uy (P'.expr ξ) dχ
              d y := by
    intro Ry sy hy hiny Uy hsy hdUy C η₀ _ hweak
    have h := hJet ⟨T, p, q, sy.path, sy.map, k, δ, sy.small⟩ C g.transport s0.path s0.map
      (g.toTrivialization.srcTransport ⟨sy.includeData, hy⟩)
      (g.toTrivialization.tgtTransport ⟨sy.includeData, hy⟩)
      (fun y v => g.srcTransport_eq ⟨sy.includeData, hy⟩ y v)
      (fun y v => g.tgtTransport_eq ⟨sy.includeData, hy⟩ y v)
      (fun y => g.inDiagNbhd ⟨sy.includeData, hy⟩ y)
      P.base V' hV'o hV'c hin0' hiny ξ η₀ P.dim P.frame (P'.expr ξ) (fun _ => rfl)
      U₀ Uy dχ hU0 hsy hχ hdU0 hdUy hdχ hweak d
    filter_upwards [h] with y hy'
    exact congrArg P.frame hy'
  have weak : ∀ (y : U) (C : FloerConnectionData y.1.1.raw) (η₀ : FloerForms s0.includeData.1.raw),
      g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D y w) η₀ →
      FloerWeakEquation C .trajectory
        (floerTransportSection (g.toTrivialization.srcTransport y) ξ)
        (floerTransportForm (g.toTrivialization.tgtTransport y) η₀) := by
    intro y C η₀ h
    have ht := g.toTrivialization.tgt_rep y _ _ h
    have e : g.toTrivialization.tgtIso y (g.toTrivialization.pull D y w) =
        D y (g.toTrivialization.srcIso y w) := by
      simp [FloerTrivialization.pull]
    rw [e] at ht
    exact RealizesFloerDerivativeOn.weak (hD y) C (g.toTrivialization.src_rep y w ξ hξ) ht
  obtain ⟨Cx⟩ : Nonempty (FloerConnectionData ⟨T, p, q, s.path, s.map, k, δ, s.small⟩) :=
    (hD ⟨s.includeData, hxU⟩).1
  obtain ⟨C1⟩ : Nonempty (FloerConnectionData ⟨T, p, q, s1.path, s1.map, k, δ, s1.small⟩) :=
    (hD ⟨s1.includeData, hx₁U⟩).1
  have hjx := jet R s hxU hin Ux hUx hdUx Cx η hη (weak ⟨s.includeData, hxU⟩ Cx η hη)
  have hj1 := jet R1 s1 hx₁U hin1' U1 hU1 hdU1 C1 η₁ hη₁ (weak ⟨s1.includeData, hx₁U⟩ C1 η₁ hη₁)
  have hae : P.expr (fun y => (η y - η₁ y) (planeDir d)) =ᵐ[volume.restrict P.region]
      fun y => floerPulledCoords Cx g.transport s0.path s0.map P.base P.frame U₀ Ux (P'.expr ξ)
          dχ d y -
        floerPulledCoords C1 g.transport s0.path s0.map P.base P.frame U₀ U1 (P'.expr ξ)
          dχ d y := by
    have hsub : P.region ⊆ V' := subset_closure.trans hVV'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hjx,
      ae_restrict_of_ae_restrict_of_subset hsub hj1] with y h h'
    rw [← h, ← h']
    change P.frame (T.toCoords P.base (s0.map.outward true y)
      (η y (planeDir d) - η₁ y (planeDir d))) = _
    rw [map_sub, map_sub]
  have hres := hest s.path s.small s.map s.weighted hxS hin
    (fun y => g.inDiagNbhd ⟨s.includeData, hxU⟩ y) Cx C1 (P'.expr ξ) U₀ Ux U1 dχ hχ hdU0 hdUx
    hdU1 hdχ d
  have hnorm : chartSobolevNormVec P.region (k - 1) 2
        (P.expr (fun y => (η y - η₁ y) (planeDir d))) =
      chartSobolevNormVec P.region (k - 1) 2 (fun y =>
        floerPulledCoords Cx g.transport s0.path s0.map P.base P.frame U₀ Ux (P'.expr ξ) dχ d y -
          floerPulledCoords C1 g.transport s0.path s0.map P.base P.frame U₀ U1 (P'.expr ξ)
            dχ d y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region
      P.isOpen_region (k - 1) 2 two_exp _ (fun y => P.expr (fun z => (η z - η₁ z) (planeDir d)) y i)
      (hae.symm.mono fun y h => congrFun h i) (hres.1 i)
    exact h.2.2.symm
  have hsrc : chartSobolevNormVec V' k 2 (P'.expr ξ) ≤ Cb * ‖w‖ := by
    have h := hbound ξ hξc.1 hξc.2.1 hξc.2.2
    rw [hξn]
    exact h
  change chartSobolevNormVec P.region (k - 1) 2
    (P.expr (fun y => (η y - η₁ y) (planeDir d))) ≤ ε * ‖w‖
  rw [hnorm]
  refine hres.2.trans ((mul_le_mul_of_nonneg_left hsrc hε'.le).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hε.le (norm_nonneg w)]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core
end
