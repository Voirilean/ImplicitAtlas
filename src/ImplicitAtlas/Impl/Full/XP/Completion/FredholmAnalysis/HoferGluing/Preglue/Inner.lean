import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.MetricCont

/-!
# Full `L²` inner product on any `FloerModelledDatum`

For any `m : FloerModelledDatum T p q k δ`, every pair of elements `x, z : m.W` represented by
`ξ, ζ : PlaneCoord → T.E` has `y ↦ floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y)`
integrable on the fundamental strip `{y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}`.
This provides `L2Sub = ⊤` together with the symmetric positive-definite `L²` inner product
required by `FloerGluingDiagram`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (exists_largeCut_choice)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 800000

section TubeGeometry

/-- Every `FloerTube` contains a uniform closed ball `closedBall 0 ρ ⊆ A.dom t` around `0`. -/
theorem exists_tube_ball {T : FloerTarget} {p : FloerEnd T} (A : FloerTube p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t := by
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ)) ⊆
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact A.zero _
  obtain ⟨_, V₂, _, hV₂, hIcc, h0, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton A.openDom hsub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hV₂ 0 (h0 rfl)
  refine ⟨r₁ / 2, by positivity, fun t v hv => ?_⟩
  have hlift : ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : FloerTime) = t := by
    induction t using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨x - ↑⌊x⌋, ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      change -(x - ↑⌊x⌋) + x ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨⌊x⌋, ?_⟩
      dsimp; rw [zsmul_eq_mul, mul_one]; linarith [Int.floor_add_fract x]
  obtain ⟨r, hr, rfl⟩ := hlift
  have hv1 : v ∈ ball (0 : Fin A.n → ℝ) r₁ := by
    rw [mem_ball_zero_iff]; linarith
  exact hprod (Set.mk_mem_prod (hIcc hr) (hball₁ hv1))

/-- Along either end of a `FloerCylinderMap`, `A.log` eventually stays in a ball of radius `ρ / 2`. -/
theorem exists_end_log_small {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (t : FloerTime) (r : ℝ), N ≤ r →
      u.u (t, if b then r else -r) ∈ A.image t ∧
      ‖A.log t (u.u (t, if b then r else -r))‖ ≤ ρ / 2 := by
  have hlog_cont : ContinuousOn (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2)
      {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} := A.smoothLog.continuousOn
  have hopen : IsOpen {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime) ∧
      ‖A.log (z.1 : FloerTime) z.2‖ < ρ / 2} :=
    hlog_cont.norm.isOpen_inter_preimage A.openImage isOpen_Iio
  have hgraph_open : IsOpen {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧
      ‖A.log z.2 z.1‖ < ρ / 2} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, t⟩ ⟨hx1, hx2⟩
    induction t using QuotientAddGroup.induction_on with
    | H r =>
      obtain ⟨J, W, hJ, hW, hrJ, hxW, hJW⟩ := isOpen_prod_iff.1 hopen r x ⟨hx1, hx2⟩
      have hqopen : IsOpen ((fun a : ℝ => (a : FloerTime)) '' J) :=
        QuotientAddGroup.isOpenMap_coe J hJ
      refine Filter.mem_of_superset (IsOpen.mem_nhds (hW.prod hqopen) ⟨hxW, ⟨r, hrJ, rfl⟩⟩) ?_
      rintro ⟨x', t'⟩ ⟨hx'W, ⟨r', hr'J, rfl⟩⟩
      exact hJW (Set.mk_mem_prod hr'J hx'W)
  have hdiag : ∀ t : FloerTime, ((floerOrbitAt p q b).loop t, t) ∈
      {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ρ / 2} := fun t => by
    refine ⟨by simpa [A.center] using (A.log_exp t 0 (A.zero t)).1, ?_⟩
    rw [A.log_center, norm_zero]; positivity
  cases b with
  | true =>
    have hev := tendstoLoop_of_angle (u := u.u) (γ := p.loop) (l := atTop) u.positive
      _ hgraph_open hdiag
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨max M 0, le_max_right _ _, fun t r hr => ?_⟩
    have h2 := hM r ((le_max_left M 0).trans hr) t
    exact ⟨h2.1, h2.2.le⟩
  | false =>
    have hev := tendstoLoop_of_angle (u := u.u) (γ := q.loop) (l := atBot) u.negative
      _ hgraph_open hdiag
    obtain ⟨M, hM⟩ := eventually_atBot.1 hev
    refine ⟨max (-M) 0, le_max_right _ _, fun t r hr => ?_⟩
    have h2 := hM (-r) (by linarith [le_max_left (-M) 0]) t
    exact ⟨h2.1, h2.2.le⟩

end TubeGeometry

section L2InnerProduct

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The fundamental strip `{y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}` of one time period. -/
def fundStrip : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}

theorem measurableSet_fundStrip : MeasurableSet fundStrip :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet

/-- A periodic a.e. function that vanishes a.e. on `fundStrip` vanishes a.e. on `PlaneCoord`. -/
theorem ae_zero_of_ae_zero_fundStrip {α : Type*} [Zero α] {f : PlaneCoord → α}
    (hper : IsPeriodicAE f) (hstrip : ∀ᵐ y ∂(volume.restrict fundStrip), f y = 0) :
    ∀ᵐ y : PlaneCoord, f y = 0 := by
  have hper_nat : ∀ n : ℕ, ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0) = f y := by
    intro n
    induction n with
    | zero => filter_upwards with y; simp
    | succ n ih =>
      have h1 : ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0 + planeDir 0) =
          f (y + (n : ℝ) • planeDir 0) :=
        (measurePreserving_add_right (volume : Measure PlaneCoord) ((n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hper
      filter_upwards [ih, h1] with y hy1 hy2
      have hadd : y + ((n + 1 : ℕ) : ℝ) • planeDir 0 = y + (n : ℝ) • planeDir 0 + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hadd, hy2, hy1]
  have hneg_one : ∀ᵐ y : PlaneCoord, f (y + (-1 : ℝ) • planeDir 0) = f y := by
    have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) ((-1 : ℝ) • planeDir 0)
    filter_upwards [hmp.quasiMeasurePreserving.ae hper] with y hy
    have hadd : y + (-1 : ℝ) • planeDir 0 + planeDir 0 = y := by
      rw [neg_one_smul]; abel
    rw [hadd] at hy
    exact hy.symm
  have hper_neg : ∀ n : ℕ, ∀ᵐ y : PlaneCoord, f (y + (-(n : ℝ)) • planeDir 0) = f y := by
    intro n
    induction n with
    | zero => filter_upwards with y; simp
    | succ n ih =>
      have h1 : ∀ᵐ y : PlaneCoord, f (y + (-(n : ℝ)) • planeDir 0 + (-1 : ℝ) • planeDir 0) =
          f (y + (-(n : ℝ)) • planeDir 0) :=
        (measurePreserving_add_right (volume : Measure PlaneCoord) ((-(n : ℝ)) • planeDir 0)).quasiMeasurePreserving.ae hneg_one
      filter_upwards [ih, h1] with y hy1 hy2
      have hadd : y + (-((n + 1 : ℕ) : ℝ)) • planeDir 0 =
          y + (-(n : ℝ)) • planeDir 0 + (-1 : ℝ) • planeDir 0 := by
        have hcast : (-((n + 1 : ℕ) : ℝ)) = -(n : ℝ) + (-1 : ℝ) := by push_cast; ring
        rw [hcast, add_smul, add_assoc]
      rw [hadd, hy2, hy1]
  have hper_z : ∀ n : ℤ, ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0) = f y := by
    intro n
    cases n with
    | ofNat m => simpa using hper_nat m
    | negSucc m =>
      have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc]
      rw [hcast]
      exact hper_neg (m + 1)
  have hstrip' : ∀ᵐ y : PlaneCoord, y ∈ fundStrip → f y = 0 :=
    (ae_restrict_iff' measurableSet_fundStrip).1 hstrip
  have hshift : ∀ n : ℤ, ∀ᵐ y : PlaneCoord,
      y + (n : ℝ) • planeDir 0 ∈ fundStrip → f (y + (n : ℝ) • planeDir 0) = 0 := fun n =>
    (measurePreserving_add_right (volume : Measure PlaneCoord) ((n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hstrip'
  filter_upwards [ae_all_iff.2 hper_z, ae_all_iff.2 hshift] with y hp hs
  let n : ℤ := -⌊y 0⌋
  have hmem : y + (n : ℝ) • planeDir 0 ∈ fundStrip := by
    simp only [fundStrip, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, planeDir,
      EuclideanSpace.single_apply, ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (y 0)], by linarith [Int.lt_floor_add_one (y 0)]⟩
  rw [← hp n]
  exact hs n hmem

/-- `AEStronglyMeasurable` and `L²`-integrability of components of a `W^{k,2}` vector on a patch. -/
private theorem isChartSobolevVec_L2 {n k : ℕ} {U : Set PlaneCoord} (_hU : IsOpen U)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsChartSobolevVec U k 2 f) (i : Fin n) :
    AEStronglyMeasurable (fun y => f y i) (volume.restrict U) ∧
      IntegrableOn (fun y => (f y i) ^ 2) U volume := by
  obtain ⟨G, hG⟩ := hf i
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  obtain ⟨hw, hlp⟩ := hG (0, 0) h00
  have hae : (fun y => f y i) =ᵐ[volume.restrict U] G (0, 0) := hw
  refine ⟨hlp.aestronglyMeasurable.congr hae.symm, ?_⟩
  have hlt : (∫⁻ y in U, ‖(G (0, 0) y) ^ 2‖ₑ) < ⊤ := by
    have hsn := hlp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hsn
    simp only [ENNReal.toReal_ofNat] at hsn
    have hpow := ENNReal.rpow_lt_top_of_nonneg (y := (2 : ℝ)) (by norm_num) hsn.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hpow
    rw [ENNReal.rpow_two, enorm_pow]
  have hsq : IntegrableOn (fun y => (G (0, 0) y) ^ 2) U volume :=
    ⟨hlp.aestronglyMeasurable.pow 2, by simpa [HasFiniteIntegral] using hlt⟩
  exact hsq.congr (hae.symm.mono fun _ hy => by dsimp only; rw [hy])

/-- `AEStronglyMeasurable` and unweighted `L²`-integrability of a weighted tail on `endPeriod M`. -/
private theorem isFloerTail_L2 {n k : ℕ} {δ N M : ℝ} (hδ : 0 ≤ δ) (_hN : 0 ≤ N) (hNM : N ≤ M)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f) (i : Fin n) :
    AEStronglyMeasurable (fun y => f y i) (volume.restrict (endPeriod M)) ∧
      IntegrableOn (fun y => (f y i) ^ 2) (endPeriod M) volume := by
  obtain ⟨G, hG, hfin⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  obtain ⟨hw, -, hmeas⟩ := hG i (0, 0) h00
  have hae_sub : volume.restrict (endPeriod M) ≤ volume.restrict (endStrip N) := by
    refine Measure.restrict_mono_ae ?_
    have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
      have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
          (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -N]) ⁻¹'
            (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
        ext y; simp [add_neg_eq_zero]
      rw [htr, measure_preimage_add_right]
      refine Measure.addHaar_submodule volume _ fun htop => ?_
      have hmem1 : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
        rw [htop]; trivial
      simp [planeDir] at hmem1
    filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyM
    exact lt_of_le_of_ne (hNM.trans hyM.2.2) (Ne.symm hy)
  have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
    ae_mono hae_sub hw
  have hmG : AEStronglyMeasurable (G i (0, 0)) (volume.restrict (endPeriod M)) :=
    hmeas.mono_measure hae_sub
  refine ⟨hmG.congr hae.symm, ?_⟩
  have hfin_i : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
    have h1 := Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) h00
    have h2 := Finset.single_le_sum
      (f := fun i' => ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (h1.trans h2) hfin
  have hmeas_M : MeasurableSet (endPeriod M) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hlt : (∫⁻ y in endPeriod M, ‖(G i (0, 0) y) ^ 2‖ₑ) < ⊤ := by
    have hsub : endPeriod M ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNM.trans hy.2.2⟩
    calc ∫⁻ y in endPeriod M, ‖(G i (0, 0) y) ^ 2‖ₑ
        ≤ ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          refine setLIntegral_mono' hmeas_M fun y hy => ?_
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
          nlinarith [sq_nonneg (G i (0, 0) y)]
      _ ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          lintegral_mono_set hsub
      _ < ⊤ := hfin_i
  have hintG : IntegrableOn (fun y => (G i (0, 0) y) ^ 2) (endPeriod M) volume :=
    ⟨hmG.pow 2, by simpa [HasFiniteIntegral] using hlt⟩
  exact hintG.congr (hae.symm.mono fun _ hy => by dsimp only; rw [hy])

/-- Integrability of a bounded-coefficient bilinear form `y ↦ a y * u y * v y` for `u, v ∈ L²`. -/
private theorem integrableOn_weighted_mul {S : Set PlaneCoord} (hSm : MeasurableSet S)
    {a u v : PlaneCoord → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_m : AEStronglyMeasurable a (volume.restrict S))
    (ha_b : ∀ y ∈ S, ‖a y‖ ≤ C)
    (hu_m : AEStronglyMeasurable u (volume.restrict S)) (hu_sq : IntegrableOn (fun y => (u y) ^ 2) S volume)
    (hv_m : AEStronglyMeasurable v (volume.restrict S)) (hv_sq : IntegrableOn (fun y => (v y) ^ 2) S volume) :
    IntegrableOn (fun y => a y * u y * v y) S volume := by
  have hmeas : AEStronglyMeasurable (fun y => a y * u y * v y) (volume.restrict S) :=
    (ha_m.mul hu_m).mul hv_m
  have hdom : IntegrableOn (fun y => C * ((u y) ^ 2 + (v y) ^ 2)) S volume :=
    (hu_sq.add hv_sq).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hSm] with y hy
  have h1 : ‖a y * u y * v y‖ = ‖a y‖ * (|u y| * |v y|) := by
    simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
  have h2 : |u y| * |v y| ≤ (u y) ^ 2 + (v y) ^ 2 := by
    nlinarith [sq_nonneg (|u y| - |v y|), sq_abs (u y), sq_abs (v y), abs_nonneg (u y), abs_nonneg (v y)]
  rw [h1]
  exact mul_le_mul (ha_b y hy) h2 (by positivity) hC

/-- `IntegrableOn` of the pointwise `floerMetric` pairing on any `FloerPatch`. -/
private theorem floerMetric_integrableOn_patch (F : FloerCylinderInput)
    (P : FloerPatch F) {ξ ζ : FloerAlong F}
    (hξ : IsChartSobolevVec P.region F.k 2 (P.expr ξ))
    (hζ : IsChartSobolevVec P.region F.k 2 (P.expr ζ)) :
    IntegrableOn (fun y : PlaneCoord => F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y))
      P.region volume := by
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  letI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  let u_coord : PlaneCoord → F.target.E := fun y => F.localChart P.base (F.liftMap y)
  have hu_cont : ContinuousOn u_coord (closure P.region) := by
    have hl : Continuous F.liftMap := Tube.outward_cont F.map true
    exact (continuousOn_extChartAt P.base).comp hl.continuousOn (fun y hy => by
      simpa [extChartAt_source] using P.inPatch hy)
  let M : Fin P.dim → Fin P.dim → PlaneCoord → ℝ := fun i j y =>
    gAt F (y 1) P.base (u_coord y) (P.frame.symm (Pi.single i 1)) (P.frame.symm (Pi.single j 1))
  have hM_cont : ∀ i j, ContinuousOn (M i j) (closure P.region) := fun i j =>
    continuousOn_gAt_scalar F P.base
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
      hu_cont continuousOn_const continuousOn_const
      fun y hy => (F.localChart P.base).map_source (P.inPatch hy)
  have hξL2 := fun i => isChartSobolevVec_L2 P.isOpen_region hξ i
  have hζL2 := fun i => isChartSobolevVec_L2 P.isOpen_region hζ i
  have hterm : ∀ i j : Fin P.dim,
      IntegrableOn (fun y => M i j y * P.expr ξ y i * P.expr ζ y j) P.region volume := by
    intro i j
    obtain ⟨C, hC⟩ := P.isCompact_closure.exists_bound_of_continuousOn (hM_cont i j)
    exact integrableOn_weighted_mul P.isOpen_region.measurableSet (le_max_right C 0)
      ((hM_cont i j).mono subset_closure |>.aestronglyMeasurable P.isOpen_region.measurableSet)
      (fun y hy => (hC y (subset_closure hy)).trans (le_max_left _ _))
      (hξL2 i).1 (hξL2 i).2 (hζL2 j).1 (hζL2 j).2
  have hsum_int : IntegrableOn
      (fun y => ∑ i : Fin P.dim, ∑ j : Fin P.dim, M i j y * P.expr ξ y i * P.expr ζ y j)
      P.region volume :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hterm i j
  refine hsum_int.congr ?_
  filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
  have hsrc : F.liftMap y ∈ (F.localChart P.base).source := P.inPatch (subset_closure hy)
  have htar : u_coord y ∈ (F.localChart P.base).target := (F.localChart P.base).map_source hsrc
  have hleft : (F.localChart P.base).symm (u_coord y) = F.liftMap y :=
    (F.localChart P.base).left_inv hsrc
  have hfrom : ∀ f : FloerAlong F, F.fromCoords P.base (u_coord y) (P.frame.symm (P.expr f y)) = f y := by
    intro f
    simp only [FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply]
    exact fromCoords_toCoords F P.base (by simpa [extChartAt_source] using hsrc) (f y)
  have hv_exp : ∀ v : Fin P.dim → ℝ,
      P.frame.symm v = ∑ i : Fin P.dim, v i • P.frame.symm (Pi.single i 1) := fun v => by
    have h1 : v = ∑ i : Fin P.dim, v i • (Pi.single i (1 : ℝ) : Fin P.dim → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    simp only [map_sum, _root_.map_smul]
  have heq_g : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y) =
      gAt F (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y)) (P.frame.symm (P.expr ζ y)) := by
    rw [← metricAt_eq F (y 1) P.base htar, FloerCylinderInput.metricAt, hfrom ξ, hfrom ζ, hleft]
  rw [heq_g, hv_exp (P.expr ξ y), hv_exp (P.expr ζ y)]
  simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [M]; ring

/-- `IntegrableOn` of the pointwise `floerMetric` pairing on either end (`b = true` or `b = false`). -/
private theorem floerMetric_integrableOn_end (m : FloerModelledDatum T p q k δ)
    (b : Bool) {M : ℝ} (hM_cut : m.src.choice.cut ≤ M) (hM_R : (m.R : ℝ) ≤ M)
    {ρ : ℝ} (hρ : ∀ t v, ‖v‖ ≤ ρ → v ∈ (m.src.choice.tube b).dom t)
    (hsmall : ∀ (t : FloerTime) (r : ℝ), M ≤ r →
      m.stage.map.u (t, if b then r else -r) ∈ (m.src.choice.tube b).image t ∧
      ‖(m.src.choice.tube b).log t (m.stage.map.u (t, if b then r else -r))‖ ≤ ρ / 2)
    {ξ ζ : FloerAlong m.stage.includeData.1.raw}
    (hξ : ξ ∈ m.src.choice.sourceCarrier) (hζ : ζ ∈ m.src.choice.sourceCarrier) :
    IntegrableOn (fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y))
      (if b then endPeriod M else {y ∈ fundStrip | y 1 ≤ -M}) volume := by
  let F := m.stage.includeData.1.raw
  let A := m.src.choice.tube b
  let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
  have hJ_const : ∀ y ∈ endPeriod M, F.path.J ((reflectAt b y) 1) = F.path.J s₀ := by
    intro y hy
    cases b with
    | true =>
      have hy1 : (m.R : ℝ) ≤ y 1 := hM_R.trans hy.2.2
      change m.stage.path.J (y 1) = m.stage.path.J (m.R : ℝ)
      rw [(m.stage.right (y 1) hy1).2, (m.stage.right (m.R : ℝ) le_rfl).2]
    | false =>
      have hy1 : -(y 1) ≤ -(m.R : ℝ) := neg_le_neg (hM_R.trans hy.2.2)
      have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      change m.stage.path.J ((reflectAt false y) 1) = m.stage.path.J (-(m.R : ℝ))
      rw [hr, (m.stage.left (-(y 1)) hy1).2, (m.stage.left (-(m.R : ℝ)) le_rfl).2]
  let Kset : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc 0 1 ×ˢ closedBall 0 ρ
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 ρ)
  have hK_sub : Kset ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    exact hρ _ v (by simpa [mem_closedBall_zero_iff] using hv)
  have hmeas_M : MeasurableSet (endPeriod M) :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
  have hδ0 : 0 ≤ δ := m.stage.small.2.1.le
  have hξL2 := fun i => isFloerTail_L2 hδ0 m.src.choice.zero_le_cut hM_cut (hξ.2.2 b) i
  have hζL2 := fun i => isFloerTail_L2 hδ0 m.src.choice.zero_le_cut hM_cut (hζ.2.2 b) i
  have hlog_cont : ContinuousOn (fun y : PlaneCoord => (y 0, F.map.logAt b A y)) (endPeriod M) := by
    have hout : Continuous (F.map.outward b) := Tube.outward_cont F.map b
    have hpair : Continuous (fun y : PlaneCoord => (y 0, F.map.outward b y)) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk hout
    have hlog : ContinuousOn (fun y : PlaneCoord => F.map.logAt b A y) (endPeriod M) :=
      A.smoothLog.continuousOn.comp hpair.continuousOn fun y hy => (hsmall _ _ hy.2.2).1
    exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod hlog
  have hlog_K : ∀ y ∈ endPeriod M, (y 0, F.map.logAt b A y) ∈ Kset := by
    intro y hy
    refine ⟨⟨hy.1, hy.2.1.le⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsm := (hsmall (y 0 : FloerTime) (y 1) hy.2.2).2
    have hρ0 : 0 ≤ ρ := by
      linarith [norm_nonneg (A.log (y 0 : FloerTime) (m.stage.map.u ((y 0 : FloerTime), if b then y 1 else -y 1)))]
    exact hsm.trans (by linarith)
  have hterm : ∀ i j : Fin A.n,
      IntegrableOn (fun y => tubeMetricEntry F A s₀ i j (y 0, F.map.logAt b A y) *
        F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j) (endPeriod M) volume := by
    intro i j
    have hE_cont := (continuousOn_tubeMetricEntry F A s₀ i j).mono hK_sub
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hE_cont
    exact integrableOn_weighted_mul hmeas_M (le_max_right C 0)
      ((hE_cont.comp hlog_cont hlog_K).aestronglyMeasurable hmeas_M)
      (fun y hy => (hC _ (hlog_K y hy)).trans (le_max_left _ _))
      (hξL2 i).1 (hξL2 i).2 (hζL2 j).1 (hζL2 j).2
  have hsum_int : IntegrableOn
      (fun y => ∑ i : Fin A.n, ∑ j : Fin A.n,
        tubeMetricEntry F A s₀ i j (y 0, F.map.logAt b A y) *
          F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j)
      (endPeriod M) volume :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hterm i j
  have hint_refl : IntegrableOn
      (fun y => F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
        (ξ (reflectAt b y)) (ζ (reflectAt b y)))
      (endPeriod M) volume := by
    refine hsum_int.congr ?_
    filter_upwards [ae_restrict_mem hmeas_M] with y hy
    have him : F.map.outward b y ∈ A.image (y 0 : FloerTime) := (hsmall _ _ hy.2.2).1
    have hout_eq : floerPoint m.stage.map (reflectAt b y) = F.map.outward b y := by
      cases b with
      | true => rfl
      | false =>
        simp only [floerPoint, FloerCylinderMap.outward, reflectAt, planeDir,
          Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
          Fin.reduceEq, smul_eq_mul, mul_zero, sub_zero, mul_one]
        congr 2; ring
    have hexp : A.exp (y 0 : FloerTime) (F.map.logAt b A y) = F.map.outward b y :=
      (A.exp_log _ _ him).2
    have hxi : mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
        (F.tubeExpr b A ξ y) = ξ (reflectAt b y) := by
      simpa only [FloerCylinderMap.logAt, FloerCylinderInput.tubeExpr] using
        mfderiv_exp_comp_log A (y 0 : FloerTime) him (ξ (reflectAt b y))
    have hze : mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
        (F.tubeExpr b A ζ y) = ζ (reflectAt b y) := by
      simpa only [FloerCylinderMap.logAt, FloerCylinderInput.tubeExpr] using
        mfderiv_exp_comp_log A (y 0 : FloerTime) him (ζ (reflectAt b y))
    rw [← floerMetric_tube_expand F A s₀ (y 0, F.map.logAt b A y) (F.tubeExpr b A ξ y) (F.tubeExpr b A ζ y)]
    rw [hxi, hze, hexp, ← hout_eq]
    unfold FloerCylinderInput.floerMetric
    rw [hJ_const y hy]
  cases b with
  | true => exact hint_refl
  | false =>
    let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
    have href_eq : ∀ y : PlaneCoord, refIso y = reflectAt false y := fun y => by
      ext i
      fin_cases i
      · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, reflectAt, planeDir]
      · simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, reflectAt, planeDir]; ring
    have hmp : MeasurePreserving refIso volume volume := refIso.measurePreserving
    have hpre : refIso ⁻¹' endPeriod M = {y ∈ fundStrip | y 1 ≤ -M} := by
      ext y
      have h0 : (refIso y) 0 = y 0 := by rw [href_eq]; simp [reflectAt, planeDir]
      have h1 : (refIso y) 1 = -(y 1) := by rw [href_eq]; simp [reflectAt, planeDir]; ring
      simp only [Set.mem_preimage, endPeriod, fundStrip, Set.mem_setOf_eq, h0, h1]
      constructor
      · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, by linarith⟩
      · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, by linarith⟩
    have hcomp : IntegrableOn
        ((fun y => F.floerMetric ((reflectAt false y) 1) (floerPoint m.stage.map (reflectAt false y))
          (ξ (reflectAt false y)) (ζ (reflectAt false y))) ∘ refIso)
        (refIso ⁻¹' endPeriod M) volume :=
      (hmp.integrableOn_comp_preimage refIso.toHomeomorph.measurableEmbedding).2 hint_refl
    rw [hpre] at hcomp
    refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
    have hinv : reflectAt false (refIso y) = y := by
      rw [href_eq]; ext i; fin_cases i
      · simp [reflectAt, planeDir]
      · simp [reflectAt, planeDir]; ring
    dsimp only [Function.comp_apply]
    rw [hinv]

/-- Every pair of source representatives of a `FloerModelledDatum` has integrable `floerMetric`
pairing on the fundamental strip `{y | 0 ≤ y 0 ∧ y 0 < 1}`. -/
theorem floerMetric_integrableOn (m : FloerModelledDatum T p q k δ)
    (x z : m.W) (ξ ζ : PlaneCoord → T.E) (hx : m.src.rel x ξ) (hz : m.src.rel z ζ) :
    IntegrableOn (fun y : PlaneCoord =>
      m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y))
      fundStrip volume := by
  have hξ : ξ ∈ m.src.choice.sourceCarrier := m.src.isRealization.rep_mem x ξ hx
  have hζ : ζ ∈ m.src.choice.sourceCarrier := m.src.isRealization.rep_mem z ζ hz
  obtain ⟨ρt, hρt_pos, hρt⟩ := exists_tube_ball (m.src.choice.tube true)
  obtain ⟨ρf, hρf_pos, hρf⟩ := exists_tube_ball (m.src.choice.tube false)
  obtain ⟨Nt, -, hNt⟩ := exists_end_log_small m.stage.map true (m.src.choice.tube true) hρt_pos
  obtain ⟨Nf, -, hNf⟩ := exists_end_log_small m.stage.map false (m.src.choice.tube false) hρf_pos
  let M₀ : ℝ := max (max m.src.choice.cut (m.R : ℝ)) (max Nt Nf)
  obtain ⟨c', hc'⟩ := exists_largeCut_choice m.src.choice M₀
  let M : ℝ := c'.cut
  have hM_cut : m.src.choice.cut ≤ M :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc')
  have hM_R : (m.R : ℝ) ≤ M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nt : Nt ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nf : Nf ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  have hpos := floerMetric_integrableOn_end m true hM_cut hM_R hρt
    (fun t r hr => hNt t r (hM_Nt.trans hr)) hξ hζ
  have hneg := floerMetric_integrableOn_end m false hM_cut hM_R hρf
    (fun t r hr => hNf t r (hM_Nf.trans hr)) hξ hζ
  have hmid_union : IntegrableOn (fun y : PlaneCoord =>
      m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y))
      (⋃ j : Fin c'.m, (c'.patch j).region) volume := by
    have hU : (⋃ j : Fin c'.m, (c'.patch j).region) =
        ⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), (c'.patch j).region := by
      ext y; simp
    rw [hU]
    refine integrableOn_finset_iUnion.2 fun j _ => ?_
    have hlift : floerPoint m.stage.map = m.stage.includeData.1.raw.liftMap := rfl
    rw [hlift]
    exact floerMetric_integrableOn_patch m.stage.includeData.1.raw (c'.patch j)
      (hξ.2.1 (c'.patch j)) (hζ.2.1 (c'.patch j))
  have hsub : fundStrip ⊆
      (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ fundStrip | y 1 ≤ -M} := by
    intro y hy
    by_cases h1 : M ≤ y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, h1⟩)
    · by_cases h2 : y 1 ≤ -M
      · exact Or.inr ⟨hy, h2⟩
      · exact Or.inl (Or.inl (c'.covers ⟨hy.1, hy.2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩))
  exact ((hmid_union.union hpos).union hneg).mono_set hsub

/-- Representative-independent `L²` inner product value on `m.W`. -/
def l2InnerVal (m : FloerModelledDatum T p q k δ) (x z : m.W) : ℝ :=
  let ξ := Classical.choose (m.src.isRealization.exists_rep x)
  let ζ := Classical.choose (m.src.isRealization.exists_rep z)
  ∫ y in fundStrip,
    m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y)

theorem l2InnerVal_eq (m : FloerModelledDatum T p q k δ) (x z : m.W)
    (ξ ζ : PlaneCoord → T.E) (hx : m.src.rel x ξ) (hz : m.src.rel z ζ) :
    l2InnerVal m x z = ∫ y in fundStrip,
      m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y) := by
  unfold l2InnerVal
  have hξ_eq := sourceModel_rel_ae_eq m.src
    (Classical.choose_spec (m.src.isRealization.exists_rep x)) hx
  have hζ_eq := sourceModel_rel_ae_eq m.src
    (Classical.choose_spec (m.src.isRealization.exists_rep z)) hz
  refine setIntegral_congr_ae measurableSet_fundStrip ?_
  filter_upwards [hξ_eq, hζ_eq] with y h1 h2 _
  rw [h1, h2]

/-- The bilinear `L²` inner product on `(⊤ : Submodule ℝ m.W)`. -/
def l2Inner (m : FloerModelledDatum T p q k δ) :
    (⊤ : Submodule ℝ m.W) →ₗ[ℝ] (⊤ : Submodule ℝ m.W) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x z => l2InnerVal m x.1 z.1)
    (fun x₁ x₂ z => by
      dsimp only
      rw [Submodule.coe_add]
      obtain ⟨ξ₁, hξ₁⟩ := m.src.isRealization.exists_rep x₁.1
      obtain ⟨ξ₂, hξ₂⟩ := m.src.isRealization.exists_rep x₂.1
      obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep z.1
      have hadd := m.src.isRealization.rel_add x₁.1 x₂.1 ξ₁ ξ₂ hξ₁ hξ₂
      rw [l2InnerVal_eq m (x₁.1 + x₂.1) z.1 (ξ₁ + ξ₂) ζ hadd hζ,
        l2InnerVal_eq m x₁.1 z.1 ξ₁ ζ hξ₁ hζ, l2InnerVal_eq m x₂.1 z.1 ξ₂ ζ hξ₂ hζ]
      have hi1 := floerMetric_integrableOn m x₁.1 z.1 ξ₁ ζ hξ₁ hζ
      have hi2 := floerMetric_integrableOn m x₂.1 z.1 ξ₂ ζ hξ₂ hζ
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
      simp only [Pi.add_apply, FloerCylinderInput.floerMetric, LinearMap.map_add₂])
    (fun c x z => by
      dsimp only
      rw [SetLike.val_smul]
      obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
      obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep z.1
      have hsm := m.src.isRealization.rel_smul c x.1 ξ hξ
      rw [l2InnerVal_eq m (c • x.1) z.1 (c • ξ) ζ hsm hζ,
        l2InnerVal_eq m x.1 z.1 ξ ζ hξ hζ]
      have hfn : (fun y => m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y)
          ((c • ξ) y) (ζ y)) =
        fun y => c * m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y)
          (ξ y) (ζ y) := by
        ext y; simp only [Pi.smul_apply, FloerCylinderInput.floerMetric, LinearMap.map_smul₂, smul_eq_mul]
      rw [hfn, integral_mul_left, smul_eq_mul])
    (fun x z₁ z₂ => by
      dsimp only
      rw [Submodule.coe_add]
      obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
      obtain ⟨ζ₁, hζ₁⟩ := m.src.isRealization.exists_rep z₁.1
      obtain ⟨ζ₂, hζ₂⟩ := m.src.isRealization.exists_rep z₂.1
      have hadd := m.src.isRealization.rel_add z₁.1 z₂.1 ζ₁ ζ₂ hζ₁ hζ₂
      rw [l2InnerVal_eq m x.1 (z₁.1 + z₂.1) ξ (ζ₁ + ζ₂) hξ hadd,
        l2InnerVal_eq m x.1 z₁.1 ξ ζ₁ hξ hζ₁, l2InnerVal_eq m x.1 z₂.1 ξ ζ₂ hξ hζ₂]
      have hi1 := floerMetric_integrableOn m x.1 z₁.1 ξ ζ₁ hξ hζ₁
      have hi2 := floerMetric_integrableOn m x.1 z₂.1 ξ ζ₂ hξ hζ₂
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
      simp only [Pi.add_apply, FloerCylinderInput.floerMetric, map_add])
    (fun c x z => by
      dsimp only
      rw [SetLike.val_smul]
      obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
      obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep z.1
      have hsm := m.src.isRealization.rel_smul c z.1 ζ hζ
      rw [l2InnerVal_eq m x.1 (c • z.1) ξ (c • ζ) hξ hsm,
        l2InnerVal_eq m x.1 z.1 ξ ζ hξ hζ]
      have hfn : (fun y => m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y)
          (ξ y) ((c • ζ) y)) =
        fun y => c * m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y)
          (ξ y) (ζ y) := by
        ext y; simp only [Pi.smul_apply, FloerCylinderInput.floerMetric, _root_.map_smul, smul_eq_mul]
      rw [hfn, integral_mul_left, smul_eq_mul])

theorem l2Inner_symm (m : FloerModelledDatum T p q k δ)
    (x z : (⊤ : Submodule ℝ m.W)) : l2Inner m x z = l2Inner m z x := by
  obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
  obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep z.1
  change l2InnerVal m x.1 z.1 = l2InnerVal m z.1 x.1
  rw [l2InnerVal_eq m x.1 z.1 ξ ζ hξ hζ, l2InnerVal_eq m z.1 x.1 ζ ξ hζ hξ]
  refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
  exact m.stage.includeData.1.raw.floerMetric_symm _ _ _ _

theorem l2Inner_nonneg (m : FloerModelledDatum T p q k δ)
    (x : (⊤ : Submodule ℝ m.W)) : 0 ≤ l2Inner m x x := by
  obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
  change 0 ≤ l2InnerVal m x.1 x.1
  rw [l2InnerVal_eq m x.1 x.1 ξ ξ hξ hξ]
  refine setIntegral_nonneg measurableSet_fundStrip fun y _ => ?_
  by_cases h0 : ξ y = 0
  · simp [h0, FloerCylinderInput.floerMetric]
  · exact (m.stage.includeData.1.raw.floerMetric_pos _ _ _ h0).le

theorem l2Inner_pos (m : FloerModelledDatum T p q k δ)
    (x : (⊤ : Submodule ℝ m.W)) : l2Inner m x x = 0 ↔ x = 0 := by
  constructor
  · intro hzero
    obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x.1
    change l2InnerVal m x.1 x.1 = 0 at hzero
    rw [l2InnerVal_eq m x.1 x.1 ξ ξ hξ hξ] at hzero
    have hint := floerMetric_integrableOn m x.1 x.1 ξ ξ hξ hξ
    have hnn : 0 ≤ᵐ[volume.restrict fundStrip] fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) := by
      filter_upwards with y
      by_cases h0 : ξ y = 0
      · simp [h0, FloerCylinderInput.floerMetric]
      · exact (m.stage.includeData.1.raw.floerMetric_pos _ _ _ h0).le
    have hae_g : (fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
        =ᵐ[volume.restrict fundStrip] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
    have hae_strip : ∀ᵐ y ∂(volume.restrict fundStrip), ξ y = 0 := by
      filter_upwards [hae_g] with y hy
      by_contra hne
      exact (m.stage.includeData.1.raw.floerMetric_pos _ _ _ hne).ne' hy
    have hper : IsPeriodicAE ξ := (m.src.isRealization.rep_mem x.1 ξ hξ).1
    have hae_all : AEEqOnPlane ξ 0 := ae_zero_of_ae_zero_fundStrip hper hae_strip
    have hrel0 : m.src.rel x.1 0 := sourceModel_rel_of_ae m.src hξ hae_all
    have hrel0' : m.src.rel 0 0 := by
      simpa only [zero_smul] using m.src.isRealization.rel_smul 0 x.1 ξ hξ
    exact Subtype.ext (m.src.rel_injective hrel0 hrel0')
  · rintro rfl
    simp

theorem l2Inner_l2 (m : FloerModelledDatum T p q k δ)
    (x z : m.W) (ξ ζ : PlaneCoord → T.E)
    (hx : x ∈ (⊤ : Submodule ℝ m.W)) (hz : z ∈ (⊤ : Submodule ℝ m.W))
    (hξ : m.src.rel x ξ) (hζ : m.src.rel z ζ) :
    IntegrableOn (fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y))
      fundStrip volume ∧
    l2Inner m ⟨x, hx⟩ ⟨z, hz⟩ = ∫ y in fundStrip,
      m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ζ y) :=
  ⟨floerMetric_integrableOn m x z ξ ζ hξ hζ, l2InnerVal_eq m x z ξ ζ hξ hζ⟩

end L2InnerProduct

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
