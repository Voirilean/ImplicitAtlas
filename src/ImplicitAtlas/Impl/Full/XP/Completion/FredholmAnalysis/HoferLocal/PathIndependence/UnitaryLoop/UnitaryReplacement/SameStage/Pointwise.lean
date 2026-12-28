import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.ChartContinuity

/-!
# Pointwise model comparison for two constant-weight `FloerDataFamily`s over the same stages

Given two `FloerTransport`s `t₁, t₂ : FloerTransport m₁ m₂` witnessed by constant-weight
`FloerDataFamily`s `F₁, F₂` with the same `(path, map)` at every `s ∈ [0, 1]`:

1. At each `s`, `(F₁.stage s).includeData.1 = (F₂.stage s).includeData.1`, so
   `FloerSectionAnalysis.derivativeComparison` yields unique model-comparison equivalences
   `e s : F₁.Ws s ≃L[ℝ] F₂.Ws s`, `f s : F₁.Ys s ≃L[ℝ] F₂.Ys s` intertwining `F₁.op s` and
   `F₂.op s`.
2. Pulling back via `(F₁.Φ s, F₁.Ψ s)` and `(F₂.Φ s, F₂.Ψ s)` gives pointwise Banach
   equivalences `A s : t₁.W ≃L[ℝ] t₂.W`, `B s : t₁.Y ≃L[ℝ] t₂.Y` conjugating `(t₁.path s).val`
   to `(t₂.path s).val`, matching the entry/exit maps at `s = 0, 1`.
3. Re-centering at any `s₀ ∈ [0, 1]` yields self-equivalences `A_at s₀ s`, `B_at s₀ s` on
   `(F₁.Ws s₀, F₁.Ys s₀)` represented on sections/forms by jointly continuous fibre fields
   `aAt s₀ s`, `bAt s₀ s` with `aAt s₀ s₀ = id`, `bAt s₀ s₀ = id`.
4. Any proof of the conjugated `pathTransport` identity for `(A, B)` directly yields
   `t₁.orientation h = t₂.orientation h`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open Filter Topology Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

/-- Helper bypassing `FloerTarget.hausdorff` metavariable search for `T2Space`. -/
theorem t2Space_of_normed {E : Type*} [NormedAddCommGroup E] : T2Space E :=
  ⟨fun x y hne => by
    have hpos : 0 < dist x y := dist_pos.mpr hne
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
      Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have := dist_triangle x z y
    rw [dist_comm x z] at this
    linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy]⟩

/-- Helper bypassing `FloerTarget.hausdorff` metavariable search for `CompleteSpace`. -/
theorem completeSpace_of_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E :=
  haveI : T2Space E := t2Space_of_normed
  FiniteDimensional.complete ℝ E

/-- Helper bypassing `FloerTarget.hausdorff` metavariable search for `finBasis.equivFun.toContinuousLinearEquiv`. -/
def finEquivCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  haveI : T2Space E := t2Space_of_normed
  haveI : T2Space (Fin (Module.finrank ℝ E) → ℝ) := t2Space_of_normed
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-! ### Stage datum equality -/

theorem stage_includeData_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₁ δ₂ : ℝ} {R₁ R₂ : ℕ}
    (s₁ : FloerStage T p q k δ₁ R₁) (s₂ : FloerStage T p q k δ₂ R₂)
    (hδ : δ₁ = δ₂) (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  subst hδ
  cases s₁
  cases s₂
  simp only at hp hm
  subst hp
  subst hm
  rfl

/-! ### Fibre coordinate algebra -/

section FibreCoord

variable {T : FloerTarget}

theorem mfderiv_extChartAt_comp_symm' (x₀ b : T.M)
    (hb : b ∈ (extChartAt T.I x₀).source) :
    (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b).comp
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b)) =
      ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have hopen : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  have hmem : extChartAt T.I x₀ b ∈ (extChartAt T.I x₀).target :=
    (extChartAt T.I x₀).map_source hb
  have hb' : b ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I x₀]
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b :=
    mdifferentiableAt_extChartAt hb'
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₀).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmem).mdifferentiableAt (hopen.mem_nhds hmem)
  have hev : (extChartAt T.I x₀ ∘ (extChartAt T.I x₀).symm) =ᶠ[𝓝 (extChartAt T.I x₀ b)] id := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact (extChartAt T.I x₀).right_inv hz
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, T.E)) (I' := T.I) (I'' := 𝓘(ℝ, T.E))
    (extChartAt T.I x₀ b) (by rwa [(extChartAt T.I x₀).left_inv hb]) h2
  rw [(extChartAt T.I x₀).left_inv hb] at hcomp
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

theorem mfderiv_extChartAt_symm_comp' (x₀ b : T.M)
    (hb : b ∈ (extChartAt T.I x₀).source) :
    (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b)).comp
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b) =
      ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have hopen : IsOpen (extChartAt T.I x₀).source := isOpen_extChartAt_source x₀
  have hopenT : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  have hmem : extChartAt T.I x₀ b ∈ (extChartAt T.I x₀).target :=
    (extChartAt T.I x₀).map_source hb
  have hb' : b ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I x₀]
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b :=
    mdifferentiableAt_extChartAt hb'
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₀).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmem).mdifferentiableAt (hopenT.mem_nhds hmem)
  have hev : ((extChartAt T.I x₀).symm ∘ extChartAt T.I x₀) =ᶠ[𝓝 b] id := by
    filter_upwards [hopen.mem_nhds hb] with z hz
    exact (extChartAt T.I x₀).left_inv hz
  have hcomp := mfderiv_comp (I := T.I) (I' := 𝓘(ℝ, T.E)) (I'' := T.I) b h2 h1
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

theorem floerFibreCoord_comp' (x₁ x₂ x₃ a b c : T.M)
    (hb : b ∈ (extChartAt T.I x₂).source) (σ τ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₃ a c (τ.comp σ) =
      (floerFibreCoord x₂ x₃ b c τ).comp (floerFibreCoord x₁ x₂ a b σ) := by
  unfold floerFibreCoord
  dsimp only
  simp only [ContinuousLinearMap.comp_assoc]
  congr 1
  rw [← ContinuousLinearMap.comp_assoc (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₂).symm _),
    mfderiv_extChartAt_symm_comp' x₂ b hb, ContinuousLinearMap.id_comp]

theorem floerFibreCoord_id' (x₁ a : T.M) (ha : a ∈ (extChartAt T.I x₁).source) :
    floerFibreCoord x₁ x₁ a a (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
  unfold floerFibreCoord
  dsimp only
  rw [ContinuousLinearMap.id_comp]
  exact mfderiv_extChartAt_comp_symm' x₁ a ha

theorem floerFibreCoord_inv' (x₁ x₂ a b : T.M)
    (ha : a ∈ (extChartAt T.I x₁).source) (hb : b ∈ (extChartAt T.I x₂).source)
    (σ : T.E ≃L[ℝ] T.E) :
    IsUnit (floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)) ∧
    floerFibreCoord x₂ x₁ b a (σ.symm : T.E →L[ℝ] T.E) =
      Ring.inverse (floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)) := by
  let L := floerFibreCoord x₁ x₂ a b (σ : T.E →L[ℝ] T.E)
  let R := floerFibreCoord x₂ x₁ b a (σ.symm : T.E →L[ℝ] T.E)
  have hRL : R * L = 1 := by
    change R.comp L = ContinuousLinearMap.id ℝ T.E
    rw [← floerFibreCoord_comp' x₁ x₂ x₁ a b a hb]
    have hcomp : (σ.symm : T.E →L[ℝ] T.E).comp (σ : T.E →L[ℝ] T.E) =
        ContinuousLinearMap.id ℝ T.E := by ext v; exact σ.symm_apply_apply v
    rw [hcomp, floerFibreCoord_id' x₁ a ha]
  have hLR : L * R = 1 := by
    change L.comp R = ContinuousLinearMap.id ℝ T.E
    rw [← floerFibreCoord_comp' x₂ x₁ x₂ b a b ha]
    have hcomp : (σ : T.E →L[ℝ] T.E).comp (σ.symm : T.E →L[ℝ] T.E) =
        ContinuousLinearMap.id ℝ T.E := by ext v; exact σ.apply_symm_apply v
    rw [hcomp, floerFibreCoord_id' x₂ b hb]
  let u : (T.E →L[ℝ] T.E)ˣ := ⟨L, R, hLR, hRL⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change (↑u⁻¹ : T.E →L[ℝ] T.E) = Ring.inverse (↑u : T.E →L[ℝ] T.E)
  rw [Ring.inverse_unit]

/-- Joint continuity in `(s, y)` of the relative fibre transport
`σ₁(s, y) ∘ σ₂(s, y)⁻¹` along the base map `u 0`. -/
theorem continuousOn_relFibre {p q : FloerEnd T}
    (u : unitInterval → FloerCylinderMap T p q)
    (σ₁ σ₂ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (h₁ : FloerFibreContinuous u σ₁) (h₂ : FloerFibreContinuous u σ₂)
    (huc : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (u z.1) z.2))
    (x₀ : T.M) :
    ContinuousOn
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₀ x₀ (floerPoint (u 0) z.2) (floerPoint (u 0) z.2)
          (((σ₁ z.1 z.2).trans (σ₂ z.1 z.2).symm : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E))
      {z : unitInterval × PlaneCoord | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source} := by
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := completeSpace_of_finDim
  intro z₀ hz₀
  let x₂ : T.M := floerPoint (u z₀.1) z₀.2
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source}
  let V : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source}
  have hV_open : IsOpen V := (isOpen_extChartAt_source x₂).preimage huc
  have hz₀V : z₀ ∈ V := mem_extChartAt_source x₂
  let g₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    floerFibreCoord x₀ x₂ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2) (σ₁ z.1 z.2)
  let g₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    floerFibreCoord x₀ x₂ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2) (σ₂ z.1 z.2)
  have hg₁ : ContinuousWithinAt g₁ S z₀ :=
    (h₁ x₀ x₂ z₀ ⟨hz₀, hz₀V⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
  have hg₂ : ContinuousWithinAt g₂ S z₀ :=
    (h₂ x₀ x₂ z₀ ⟨hz₀, hz₀V⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
  have hunit : IsUnit (g₂ z₀) :=
    (floerFibreCoord_inv' x₀ x₂ (floerPoint (u 0) z₀.2) (floerPoint (u z₀.1) z₀.2)
      hz₀ hz₀V (σ₂ z₀.1 z₀.2)).1
  have hg₂_inv : ContinuousWithinAt (fun z => Ring.inverse (g₂ z)) S z₀ := by
    rcases hunit with ⟨u₀, hu₀⟩
    exact (hu₀ ▸ NormedRing.inverse_continuousAt u₀).comp_continuousWithinAt hg₂
  have hprod : ContinuousWithinAt (fun z => (Ring.inverse (g₂ z)).comp (g₁ z)) S z₀ :=
    hg₂_inv.mul hg₁
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))]
      with z ⟨hzS, hzV⟩
    have hinv := (floerFibreCoord_inv' x₀ x₂ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2)
      hzS hzV (σ₂ z.1 z.2)).2
    have hcomp := floerFibreCoord_comp' x₀ x₂ x₀ (floerPoint (u 0) z.2) (floerPoint (u z.1) z.2)
      (floerPoint (u 0) z.2) hzV (σ₁ z.1 z.2 : T.E →L[ℝ] T.E)
      ((σ₂ z.1 z.2).symm : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp
  · have hinv := (floerFibreCoord_inv' x₀ x₂ (floerPoint (u 0) z₀.2) (floerPoint (u z₀.1) z₀.2)
      hz₀ hz₀V (σ₂ z₀.1 z₀.2)).2
    have hcomp := floerFibreCoord_comp' x₀ x₂ x₀ (floerPoint (u 0) z₀.2) (floerPoint (u z₀.1) z₀.2)
      (floerPoint (u 0) z₀.2) hz₀V (σ₁ z₀.1 z₀.2 : T.E →L[ℝ] T.E)
      ((σ₂ z₀.1 z₀.2).symm : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp

/-- Joint continuity of `(s, y) ↦ floerPoint (F.stage s).map y` from `F.continuous_data`. -/
theorem continuous_stage_floerPoint {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₁.W ≃L[ℝ] W} {exit : m₁.Y ≃L[ℝ] Y} {entry' : m₂.W ≃L[ℝ] W} {exit' : m₂.Y ≃L[ℝ] Y}
    {P : unitInterval → (W →L[ℝ] Y)}
    (F : FloerDataFamily m₁ m₂ W Y entry exit entry' exit' P) :
    Continuous (fun z : unitInterval × PlaneCoord => floerPoint (F.stage z.1).map z.2) := by
  haveI := T.σ.finite
  haveI := T.σ.manifold
  haveI : T2Space T.E := t2Space_of_normed
  rw [continuous_iff_continuousAt]
  intro z₀
  let s₀ := z₀.1
  let y₀ := z₀.2
  let x₀ : T.M := floerPoint (F.stage s₀).map y₀
  have hcont₀ : Continuous (floerPoint (F.stage s₀).map) :=
    Tube.outward_cont (F.stage s₀).map true
  have hopen_src : IsOpen {y : PlaneCoord | floerPoint (F.stage s₀).map y ∈ (extChartAt T.I x₀).source} :=
    (isOpen_extChartAt_source x₀).preimage hcont₀
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen_src y₀ (mem_extChartAt_source x₀)
  let V : Set PlaneCoord := Metric.ball y₀ (r / 2)
  have hVo : IsOpen V := Metric.isOpen_ball
  have hVc : IsCompact (closure V) := by
    rw [closure_ball y₀ (half_pos hr).ne']
    exact isCompact_closedBall y₀ (r / 2)
  have hVin : (F.stage s₀).map.inPatch x₀ V := by
    intro y hy
    rw [closure_ball y₀ (half_pos hr).ne'] at hy
    exact hrsub (Metric.closedBall_subset_ball (half_lt_self hr) hy)
  let d := Module.finrank ℝ T.E
  let e : T.E ≃L[ℝ] (Fin d → ℝ) := finEquivCLE
  -- `u s₀` is weighted at `F.minWeight` since `F.minWeight ≤ F.weight s₀`
  have hw_min : (F.stage s₀).map.weighted k F.minWeight := by
    refine ⟨(F.stage s₀).weighted.1, fun b => ?_⟩
    obtain ⟨A, N, hN, hin, G, hG, hfin⟩ := (F.stage s₀).weighted.2 b
    refine ⟨A, N, hN, hin, G, hG, lt_of_le_of_lt ?_ hfin⟩
    have hmeas_ep : MeasurableSet (endPeriod N) :=
      (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
        ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
          (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
      MeasureTheory.setLIntegral_mono' hmeas_ep fun y hy => ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine Real.exp_le_exp.mpr ?_
    have hy1 : 0 ≤ y 1 := hN.trans hy.2.2
    nlinarith [F.minWeight_le s₀]
  have hk4 : 4 ≤ k := le_trans (by norm_num) (F.stage s₀).small.1
  let Wball : Set PlaneCoord := Metric.ball y₀ (r / 4)
  have hWrel : IsChartRelCompact Wball V := by
    rw [IsChartRelCompact, closure_ball y₀ (by positivity)]
    exact ⟨isCompact_closedBall y₀ (r / 4), Metric.closedBall_subset_ball (by linarith)⟩
  obtain ⟨Ce, hCe, hemb⟩ := Topo.embed hVo Metric.isOpen_ball hWrel hk4
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom
      {s | FloerBasic (T := T) (p := p) (q := q) k F.minWeight (fun _ => Set.univ) 0 s}
  -- Work in the chart `extChartAt T.I x₀`
  let φ := extChartAt T.I x₀
  have hφ_inv : ContinuousAt φ.symm (φ x₀) :=
    (continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source (mem_extChartAt_source x₀)))
  -- Show `e (φ (floerPoint (F.stage z.1).map z.2)) → e (φ x₀)` as `z → z₀`
  have hcoord_tendsto : Tendsto
      (fun z : unitInterval × PlaneCoord => e (φ (floerPoint (F.stage z.1).map z.2)))
      (𝓝 z₀) (𝓝 (e (φ x₀))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_coord : ContinuousAt (fun y => (F.stage s₀).map.coord x₀ e y) y₀ :=
      (e.continuous.comp_continuousOn
        ((continuousOn_extChartAt x₀).comp hcont₀.continuousOn
          (fun y hy => hrsub hy))).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hy_ball : ∀ᶠ y in 𝓝 y₀, y ∈ Wball :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
    have hy_close : ∀ᶠ y in 𝓝 y₀,
        dist ((F.stage s₀).map.coord x₀ e y) ((F.stage s₀).map.coord x₀ e y₀) < ε / 2 :=
      (Metric.tendsto_nhds.1 hcont_coord (ε / 2) (half_pos hε))
    set η : ℝ := ε / (2 * Ce) with hηdef
    have hη : 0 < η := div_pos hε (by positivity)
    have hbasic : FloerBasic k F.minWeight (fun _ => Set.univ) 0
        {w : FloerPair T p q | w.2.inPatch x₀ V ∧
          ∀ i, chartSobolevENorm V k 2
            (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal η} :=
      FloerBasic.core (F.stage s₀).map hw_min x₀ V hVo hVc hVin d e η hη
    have hopen_pair : IsOpen {w : FloerPair T p q | w.2.inPatch x₀ V ∧
        ∀ i, chartSobolevENorm V k 2
          (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal η} :=
      TopologicalSpace.GenerateOpen.basic _ hbasic
    have hmem₀ : (F.stage s₀).view ∈ {w : FloerPair T p q | w.2.inPatch x₀ V ∧
        ∀ i, chartSobolevENorm V k 2
          (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal η} := by
      refine ⟨hVin, fun i => ?_⟩
      change chartSobolevENorm V k 2
        (fun y => (F.stage s₀).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal η
      have hzero : (fun y => (F.stage s₀).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) =
          fun _ => 0 := funext fun _ => sub_self _
      rw [hzero, Topo.enorm_zero]
      exact ENNReal.ofReal_pos.2 hη
    have hs_close : ∀ᶠ s in 𝓝 s₀, (F.stage s).map.inPatch x₀ V ∧
        ∀ i, chartSobolevENorm V k 2
          (fun y => (F.stage s).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) <
            ENNReal.ofReal η :=
      F.continuous_data.continuousAt.preimage_mem_nhds (hopen_pair.mem_nhds hmem₀)
    have hprod_nhds : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 z₀,
        ((F.stage z.1).map.inPatch x₀ V ∧
          ∀ i, chartSobolevENorm V k 2
            (fun y => (F.stage z.1).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) <
              ENNReal.ofReal η) ∧
        z.2 ∈ Wball ∧
        dist ((F.stage s₀).map.coord x₀ e z.2) ((F.stage s₀).map.coord x₀ e y₀) < ε / 2 := by
      rw [show 𝓝 z₀ = 𝓝 s₀ ×ˢ 𝓝 y₀ from nhds_prod_eq]
      exact Filter.Eventually.prod_mk hs_close (hy_ball.and hy_close)
    filter_upwards [hprod_nhds] with z ⟨⟨hzin, hznorm⟩, hzball, hzclose⟩
    have hdiff_cont : ∀ i, ContinuousOn
        (fun y => (F.stage z.1).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) V := by
      intro i
      have hc1 : ContinuousOn (fun y => (F.stage z.1).map.coord x₀ e y i) V :=
        ((continuous_apply i).comp e.continuous).comp_continuousOn
          ((continuousOn_extChartAt x₀).comp (Tube.outward_cont (F.stage z.1).map true).continuousOn
            (fun y hy => hzin (subset_closure hy)))
      have hc2 : ContinuousOn (fun y => (F.stage s₀).map.coord x₀ e y i) V :=
        ((continuous_apply i).comp e.continuous).comp_continuousOn
          ((continuousOn_extChartAt x₀).comp hcont₀.continuousOn
            (fun y hy => hVin (subset_closure hy)))
      exact hc1.sub hc2
    have h1 : dist ((F.stage z.1).map.coord x₀ e z.2) ((F.stage s₀).map.coord x₀ e z.2) ≤ ε / 2 := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (half_pos hε).le]
      intro i
      have hbi := hemb _ (hdiff_cont i) η hη.le (hznorm i).le z.2 hzball
      have hmul : Ce * η = ε / 2 := by
        rw [hηdef]
        field_simp [hCe.ne']; ring
      rwa [hmul, ← Real.norm_eq_abs] at hbi
    calc dist (e (φ (floerPoint (F.stage z.1).map z.2))) (e (φ x₀))
        = dist ((F.stage z.1).map.coord x₀ e z.2) ((F.stage s₀).map.coord x₀ e y₀) := rfl
      _ ≤ dist ((F.stage z.1).map.coord x₀ e z.2) ((F.stage s₀).map.coord x₀ e z.2) +
            dist ((F.stage s₀).map.coord x₀ e z.2) ((F.stage s₀).map.coord x₀ e y₀) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  -- Pull back through `e.symm` and `φ.symm`
  have hφ_tendsto : Tendsto
      (fun z : unitInterval × PlaneCoord => φ (floerPoint (F.stage z.1).map z.2))
      (𝓝 z₀) (𝓝 (φ x₀)) := by
    have := e.symm.continuous.continuousAt.tendsto.comp hcoord_tendsto
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using this
  have hfin : Tendsto
      (fun z : unitInterval × PlaneCoord => φ.symm (φ (floerPoint (F.stage z.1).map z.2)))
      (𝓝 z₀) (𝓝 (φ.symm (φ x₀))) :=
    hφ_inv.tendsto.comp hφ_tendsto
  rw [φ.left_inv (mem_extChartAt_source x₀)] at hfin
  -- Eventually `floerPoint (F.stage z.1).map z.2 ∈ φ.source`
  have hev_src : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 z₀,
      floerPoint (F.stage z.1).map z.2 ∈ φ.source := by
    have hbasic : FloerBasic k F.minWeight (fun _ => Set.univ) 0
        {w : FloerPair T p q | w.2.inPatch x₀ V ∧
          ∀ i, chartSobolevENorm V k 2
            (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal 1} :=
      FloerBasic.core (F.stage s₀).map hw_min x₀ V hVo hVc hVin d e 1 zero_lt_one
    have hopen_pair : IsOpen {w : FloerPair T p q | w.2.inPatch x₀ V ∧
        ∀ i, chartSobolevENorm V k 2
          (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal 1} :=
      TopologicalSpace.GenerateOpen.basic _ hbasic
    have hmem₀ : (F.stage s₀).view ∈ {w : FloerPair T p q | w.2.inPatch x₀ V ∧
        ∀ i, chartSobolevENorm V k 2
          (fun y => w.2.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal 1} := by
      refine ⟨hVin, fun i => ?_⟩
      change chartSobolevENorm V k 2
        (fun y => (F.stage s₀).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) < ENNReal.ofReal 1
      have hzero : (fun y => (F.stage s₀).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) =
          fun _ => 0 := funext fun _ => sub_self _
      rw [hzero, Topo.enorm_zero]
      exact ENNReal.ofReal_pos.2 zero_lt_one
    have hs := F.continuous_data.continuousAt.preimage_mem_nhds (hopen_pair.mem_nhds hmem₀)
    have hy : ∀ᶠ y in 𝓝 y₀, y ∈ V := hVo.mem_nhds (Metric.mem_ball_self (half_pos hr))
    have hboth : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 z₀,
        ((F.stage z.1).map.inPatch x₀ V ∧
          ∀ i, chartSobolevENorm V k 2
            (fun y => (F.stage z.1).map.coord x₀ e y i - (F.stage s₀).map.coord x₀ e y i) <
              ENNReal.ofReal 1) ∧ z.2 ∈ V := by
      rw [show 𝓝 z₀ = 𝓝 s₀ ×ˢ 𝓝 y₀ from nhds_prod_eq]
      exact Filter.Eventually.prod_mk hs hy
    filter_upwards [hboth] with z ⟨hzs, hzy⟩
    exact hzs.1 (subset_closure hzy)
  refine hfin.congr' ?_
  filter_upwards [hev_src] with z hz
  exact φ.left_inv hz

end FibreCoord

/-! ### Pointwise model comparison bundle -/

structure SameStageComparison {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    (t₁ t₂ : FloerTransport m₁ m₂)
    (F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1))
    (F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)) : Type 1 where
  e : ∀ s : unitInterval, F₁.Ws s ≃L[ℝ] F₂.Ws s
  f : ∀ s : unitInterval, F₁.Ys s ≃L[ℝ] F₂.Ys s
  e_rep : ∀ (s : unitInterval) (w : F₁.Ws s) (ξ : PlaneCoord → T.E),
    (F₁.src s).rel w ξ → (F₂.src s).rel (e s w) ξ
  f_rep : ∀ (s : unitInterval) (w : F₁.Ys s) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    (F₁.tgt s).rel w η → (F₂.tgt s).rel (f s w) η
  op_conj : ∀ s : unitInterval, F₂.op s = conjugated (F₁.op s) (e s) (f s)

private theorem exists_stage_comparison {x₁ x₂ : FloerOperatorDatum}
    (hx : x₁ = x₂)
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (ms₁ : FloerSourceModel x₁ W₁) (mt₁ : FloerTargetModel x₁ Y₁)
    (ms₂ : FloerSourceModel x₂ W₂) (mt₂ : FloerTargetModel x₂ Y₂)
    (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (hD₁ : IsFloerLinearizationOn ms₁ mt₁ D₁) (hD₂ : IsFloerLinearizationOn ms₂ mt₂ D₂) :
    ∃ (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂),
      (∀ (w : W₁) (ξ : FloerAlong x₁.raw), ms₁.rel w ξ → ms₂.rel (e w) (hx ▸ ξ)) ∧
      (∀ (w : Y₁) (η : FloerForms x₁.raw), mt₁.rel w η → mt₂.rel (f w) (hx ▸ η)) ∧
      D₂ = conjugated D₁ e f := by
  subst hx
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨e, f, he, hf, hcomm⟩ := hsec.derivativeComparison x₁ W₁ Y₁ W₂ Y₂ ms₁ mt₁ ms₂ mt₂ D₁ D₂ hD₁ hD₂
  refine ⟨e, f, he, hf, ?_⟩
  ext w
  change D₂ w = f (D₁ (e.symm w))
  rw [hcomm (e.symm w), e.apply_symm_apply]

def buildSameStageComparison {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    (t₁ t₂ : FloerTransport m₁ m₂)
    (F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1))
    (F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1))
    (hw₁ : ∀ s : unitInterval, F₁.weight s = δ)
    (hw₂ : ∀ s : unitInterval, F₂.weight s = δ)
    (hstage : ∀ s : unitInterval, (F₁.stage s).path = (F₂.stage s).path ∧
      (F₁.stage s).map = (F₂.stage s).map) :
    SameStageComparison t₁ t₂ F₁ F₂ := by
  have hdatum : ∀ s : unitInterval, (F₁.stage s).includeData.1 = (F₂.stage s).includeData.1 :=
    fun s => stage_includeData_eq (F₁.stage s) (F₂.stage s)
      ((hw₁ s).trans (hw₂ s).symm) (hstage s).1 (hstage s).2
  have hex : ∀ s : unitInterval,
      ∃ (e : F₁.Ws s ≃L[ℝ] F₂.Ws s) (f : F₁.Ys s ≃L[ℝ] F₂.Ys s),
        (∀ (w : F₁.Ws s) (ξ : PlaneCoord → T.E), (F₁.src s).rel w ξ → (F₂.src s).rel (e w) ξ) ∧
        (∀ (w : F₁.Ys s) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          (F₁.tgt s).rel w η → (F₂.tgt s).rel (f w) η) ∧
        F₂.op s = conjugated (F₁.op s) e f := by
    intro s
    have hEq := hdatum s
    obtain ⟨e, f, he, hf, hop⟩ := exists_stage_comparison hEq (F₁.src s) (F₁.tgt s)
      (F₂.src s) (F₂.tgt s) (F₁.op s) (F₂.op s) (F₁.models s) (F₂.models s)
    refine ⟨e, f, fun w ξ hξ => ?_, fun w η hη => ?_, hop⟩
    · have h1 := he w ξ hξ
      have hcast : (hEq ▸ ξ : FloerAlong (F₂.stage s).includeData.1.raw) = ξ := by
        have h : ∀ {a b : FloerOperatorDatum} (hab : a = b) (v : FloerAlong a.raw),
            HEq (hab ▸ v : FloerAlong b.raw) v := fun hab _ => by subst hab; rfl
        exact eq_of_heq (h hEq ξ)
      rwa [hcast] at h1
    · have h1 := hf w η hη
      have hcast : (hEq ▸ η : FloerForms (F₂.stage s).includeData.1.raw) = η := by
        have h : ∀ {a b : FloerOperatorDatum} (hab : a = b) (v : FloerForms a.raw),
            HEq (hab ▸ v : FloerForms b.raw) v := fun hab _ => by subst hab; rfl
        exact eq_of_heq (h hEq η)
      rwa [hcast] at h1
  choose e f he hf hop using hex
  exact ⟨e, f, he, hf, hop⟩

namespace SameStageComparison

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₂ : FloerModelledDatum T p q k δ}
  {t₁ t₂ : FloerTransport m₁ m₂}
  {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
    (fun s => (t₁.path s).1)}
  {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
    (fun s => (t₂.path s).1)}

def A (C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) : t₁.W ≃L[ℝ] t₂.W :=
  (F₁.Φ s).trans ((C.e s).trans (F₂.Φ s).symm)

def B (C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) : t₁.Y ≃L[ℝ] t₂.Y :=
  (F₁.Ψ s).trans ((C.f s).trans (F₂.Ψ s).symm)

theorem path_conj (C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) :
    (t₂.path s).val = conjugated (t₁.path s).val (C.A s) (C.B s) := by
  ext w
  rw [F₂.path_eq s, conjugated_apply, F₁.path_eq s]
  change (F₂.Ψ s).symm (F₂.op s (F₂.Φ s w)) =
    (F₂.Ψ s).symm (C.f s (F₁.Ψ s ((F₁.Ψ s).symm (F₁.op s (F₁.Φ s ((F₁.Φ s).symm ((C.e s).symm (F₂.Φ s w))))))))
  rw [C.op_conj s, conjugated_apply, (F₁.Ψ s).apply_symm_apply, (F₁.Φ s).apply_symm_apply]

theorem A_zero (C : SameStageComparison t₁ t₂ F₁ F₂) :
    t₁.entry.trans (C.A 0) = t₂.entry := by
  ext w
  obtain ⟨ξ, hξ⟩ := m₁.src.isRealization.exists_rep w
  have h1 : (F₂.src 0).rel (C.e 0 (F₁.Φ 0 (t₁.entry w))) ξ :=
    C.e_rep 0 _ ξ (F₁.entry_rep w ξ hξ)
  have h2 : (F₂.src 0).rel (F₂.Φ 0 (t₂.entry w)) ξ := F₂.entry_rep w ξ hξ
  have heq : C.e 0 (F₁.Φ 0 (t₁.entry w)) = F₂.Φ 0 (t₂.entry w) :=
    (F₂.src 0).rel_injective h1 h2
  change (F₂.Φ 0).symm (C.e 0 (F₁.Φ 0 (t₁.entry w))) = t₂.entry w
  rw [heq, (F₂.Φ 0).symm_apply_apply]

theorem B_zero (C : SameStageComparison t₁ t₂ F₁ F₂) :
    t₁.exit.trans (C.B 0) = t₂.exit := by
  ext w
  obtain ⟨η, hη⟩ := m₁.tgt.isRealization.exists_rep w
  have h1 : (F₂.tgt 0).rel (C.f 0 (F₁.Ψ 0 (t₁.exit w))) η :=
    C.f_rep 0 _ η (F₁.exit_rep w η hη)
  have h2 : (F₂.tgt 0).rel (F₂.Ψ 0 (t₂.exit w)) η := F₂.exit_rep w η hη
  have heq : C.f 0 (F₁.Ψ 0 (t₁.exit w)) = F₂.Ψ 0 (t₂.exit w) :=
    (F₂.tgt 0).rel_injective h1 h2
  change (F₂.Ψ 0).symm (C.f 0 (F₁.Ψ 0 (t₁.exit w))) = t₂.exit w
  rw [heq, (F₂.Ψ 0).symm_apply_apply]

theorem A_one (C : SameStageComparison t₁ t₂ F₁ F₂) :
    t₁.entry'.trans (C.A 1) = t₂.entry' := by
  ext w
  obtain ⟨ξ, hξ⟩ := m₂.src.isRealization.exists_rep w
  have h1 : (F₂.src 1).rel (C.e 1 (F₁.Φ 1 (t₁.entry' w))) ξ :=
    C.e_rep 1 _ ξ (F₁.entry_rep' w ξ hξ)
  have h2 : (F₂.src 1).rel (F₂.Φ 1 (t₂.entry' w)) ξ := F₂.entry_rep' w ξ hξ
  have heq : C.e 1 (F₁.Φ 1 (t₁.entry' w)) = F₂.Φ 1 (t₂.entry' w) :=
    (F₂.src 1).rel_injective h1 h2
  change (F₂.Φ 1).symm (C.e 1 (F₁.Φ 1 (t₁.entry' w))) = t₂.entry' w
  rw [heq, (F₂.Φ 1).symm_apply_apply]

theorem B_one (C : SameStageComparison t₁ t₂ F₁ F₂) :
    t₁.exit'.trans (C.B 1) = t₂.exit' := by
  ext w
  obtain ⟨η, hη⟩ := m₂.tgt.isRealization.exists_rep w
  have h1 : (F₂.tgt 1).rel (C.f 1 (F₁.Ψ 1 (t₁.exit' w))) η :=
    C.f_rep 1 _ η (F₁.exit_rep' w η hη)
  have h2 : (F₂.tgt 1).rel (F₂.Ψ 1 (t₂.exit' w)) η := F₂.exit_rep' w η hη
  have heq : C.f 1 (F₁.Ψ 1 (t₁.exit' w)) = F₂.Ψ 1 (t₂.exit' w) :=
    (F₂.tgt 1).rel_injective h1 h2
  change (F₂.Ψ 1).symm (C.f 1 (F₁.Ψ 1 (t₁.exit' w))) = t₂.exit' w
  rw [heq, (F₂.Ψ 1).symm_apply_apply]

/-- Relative source fibre transport `σ₂(s, y)⁻¹ ∘ σ₁(s, y)` along `m₁.stage.map`. -/
def aFibre (_C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) (y : PlaneCoord) :
    T.E ≃L[ℝ] T.E :=
  (F₁.srcTransport s y).trans (F₂.srcTransport s y).symm

/-- Relative target fibre transport `τ₂(s, y)⁻¹ ∘ τ₁(s, y)` along `m₁.stage.map`. -/
def bFibre (_C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) (y : PlaneCoord) :
    T.E ≃L[ℝ] T.E :=
  (F₁.tgtTransport s y).trans (F₂.tgtTransport s y).symm

theorem A_rep (C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) (w : t₁.W)
    (ξ : PlaneCoord → T.E) (hξ : (F₁.src 0).rel (F₁.Φ 0 w) ξ) :
    (F₂.src 0).rel (F₂.Φ 0 (C.A s w)) (fun y => C.aFibre s y (ξ y)) := by
  obtain ⟨ζ, hζ⟩ := (F₂.src 0).isRealization.exists_rep (F₂.Φ 0 (C.A s w))
  have h1 : (F₂.src s).rel (F₂.Φ s (C.A s w)) (fun y => F₂.srcTransport s y (ζ y)) :=
    F₂.src_rep s (C.A s w) ζ hζ
  have h2 : (F₂.src s).rel (F₂.Φ s (C.A s w)) (fun y => F₁.srcTransport s y (ξ y)) := by
    have he : F₂.Φ s (C.A s w) = C.e s (F₁.Φ s w) := (F₂.Φ s).apply_symm_apply _
    rw [he]
    exact C.e_rep s (F₁.Φ s w) _ (F₁.src_rep s w ξ hξ)
  have hae := sourceModel_rel_ae_eq (F₂.src s) h1 h2
  refine sourceModel_rel_of_ae (F₂.src 0) hζ ?_
  filter_upwards [hae] with y hy
  have := congrArg (F₂.srcTransport s y).symm hy
  simpa only [aFibre, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    using this

theorem B_rep (C : SameStageComparison t₁ t₂ F₁ F₂) (s : unitInterval) (v : t₁.Y)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : (F₁.tgt 0).rel (F₁.Ψ 0 v) η) :
    (F₂.tgt 0).rel (F₂.Ψ 0 (C.B s v))
      (fun y => (C.bFibre s y : T.E →L[ℝ] T.E).comp (η y)) := by
  obtain ⟨ζ, hζ⟩ := (F₂.tgt 0).isRealization.exists_rep (F₂.Ψ 0 (C.B s v))
  have h1 : (F₂.tgt s).rel (F₂.Ψ s (C.B s v))
      (fun y => (F₂.tgtTransport s y : T.E →L[ℝ] T.E).comp (ζ y)) :=
    F₂.tgt_rep s (C.B s v) ζ hζ
  have h2 : (F₂.tgt s).rel (F₂.Ψ s (C.B s v))
      (fun y => (F₁.tgtTransport s y : T.E →L[ℝ] T.E).comp (η y)) := by
    have hf : F₂.Ψ s (C.B s v) = C.f s (F₁.Ψ s v) := (F₂.Ψ s).apply_symm_apply _
    rw [hf]
    exact C.f_rep s (F₁.Ψ s v) _ (F₁.tgt_rep s v η hη)
  have hae := targetModel_rel_ae_eq (F₂.tgt s) h1 h2
  refine targetModel_rel_of_ae (F₂.tgt 0) hζ ?_
  filter_upwards [hae] with y hy
  ext u
  have := congrArg (fun L : PlaneCoord →L[ℝ] T.E => (F₂.tgtTransport s y).symm (L u)) hy
  simpa only [bFibre, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply] using this

/-- Re-centered source self-equivalence on `F₁.Ws s₀`. -/
def A_at (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) :
    F₁.Ws s₀ ≃L[ℝ] F₁.Ws s₀ :=
  (F₁.Φ s₀).symm.trans ((C.A s).trans ((F₂.Φ s₀).trans (C.e s₀).symm))

/-- Re-centered target self-equivalence on `F₁.Ys s₀`. -/
def B_at (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) :
    F₁.Ys s₀ ≃L[ℝ] F₁.Ys s₀ :=
  (F₁.Ψ s₀).symm.trans ((C.B s).trans ((F₂.Ψ s₀).trans (C.f s₀).symm))

/-- Re-centered source fibre transport on `u_{s₀}`. -/
def aAt (_C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) (y : PlaneCoord) :
    T.E ≃L[ℝ] T.E :=
  ((F₁.srcTransport s₀ y).symm.trans (F₁.srcTransport s y)).trans
    ((F₂.srcTransport s y).symm.trans (F₂.srcTransport s₀ y))

/-- Re-centered target fibre transport on `u_{s₀}`. -/
def bAt (_C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) (y : PlaneCoord) :
    T.E ≃L[ℝ] T.E :=
  ((F₁.tgtTransport s₀ y).symm.trans (F₁.tgtTransport s y)).trans
    ((F₂.tgtTransport s y).symm.trans (F₂.tgtTransport s₀ y))

theorem aAt_self (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ : unitInterval) (y : PlaneCoord) :
    C.aAt s₀ s₀ y = ContinuousLinearEquiv.refl ℝ T.E := by
  ext v
  simp [aAt]

theorem bAt_self (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ : unitInterval) (y : PlaneCoord) :
    C.bAt s₀ s₀ y = ContinuousLinearEquiv.refl ℝ T.E := by
  ext v
  simp [bAt]

theorem A_at_self (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ : unitInterval) :
    C.A_at s₀ s₀ = ContinuousLinearEquiv.refl ℝ (F₁.Ws s₀) := by
  ext w
  simp [A_at, A]

theorem B_at_self (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ : unitInterval) :
    C.B_at s₀ s₀ = ContinuousLinearEquiv.refl ℝ (F₁.Ys s₀) := by
  ext v
  simp [B_at, B]

theorem A_at_rep (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) (w : F₁.Ws s₀)
    (ξ : PlaneCoord → T.E) (hξ : (F₁.src s₀).rel w ξ) :
    (F₁.src s₀).rel (C.A_at s₀ s w) (fun y => C.aAt s₀ s y (ξ y)) := by
  let w0 : t₁.W := (F₁.Φ s₀).symm w
  obtain ⟨ξ0, hξ0⟩ := (F₁.src 0).isRealization.exists_rep (F₁.Φ 0 w0)
  have hw_rep : (F₁.src s₀).rel w (fun y => F₁.srcTransport s₀ y (ξ0 y)) := by
    have h := F₁.src_rep s₀ w0 ξ0 hξ0
    rwa [(F₁.Φ s₀).apply_symm_apply w] at h
  have hae0 := sourceModel_rel_ae_eq (F₁.src s₀) hξ hw_rep
  have hA0 := C.A_rep s w0 ξ0 hξ0
  have hAs₀ := F₂.src_rep s₀ (C.A s w0) _ hA0
  obtain ⟨ζ, hζ⟩ := (F₁.src s₀).isRealization.exists_rep (C.A_at s₀ s w)
  have hζ₂ : (F₂.src s₀).rel (F₂.Φ s₀ (C.A s w0)) ζ := by
    have heq : F₂.Φ s₀ (C.A s w0) = C.e s₀ (C.A_at s₀ s w) := by
      simp [A_at, w0]
    rw [heq]
    exact C.e_rep s₀ _ ζ hζ
  have hae := sourceModel_rel_ae_eq (F₂.src s₀) hζ₂ hAs₀
  refine sourceModel_rel_of_ae (F₁.src s₀) hζ ?_
  filter_upwards [hae, hae0] with y hy hy0
  rw [hy]
  have hξ0y : ξ0 y = (F₁.srcTransport s₀ y).symm (ξ y) := by
    have := congrArg (F₁.srcTransport s₀ y).symm hy0
    simpa using this.symm
  rw [hξ0y]
  rfl

theorem B_at_rep (C : SameStageComparison t₁ t₂ F₁ F₂) (s₀ s : unitInterval) (v : F₁.Ys s₀)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : (F₁.tgt s₀).rel v η) :
    (F₁.tgt s₀).rel (C.B_at s₀ s v)
      (fun y => (C.bAt s₀ s y : T.E →L[ℝ] T.E).comp (η y)) := by
  let v0 : t₁.Y := (F₁.Ψ s₀).symm v
  obtain ⟨η0, hη0⟩ := (F₁.tgt 0).isRealization.exists_rep (F₁.Ψ 0 v0)
  have hv_rep : (F₁.tgt s₀).rel v
      (fun y => (F₁.tgtTransport s₀ y : T.E →L[ℝ] T.E).comp (η0 y)) := by
    have h := F₁.tgt_rep s₀ v0 η0 hη0
    rwa [(F₁.Ψ s₀).apply_symm_apply v] at h
  have hae0 := targetModel_rel_ae_eq (F₁.tgt s₀) hη hv_rep
  have hB0 := C.B_rep s v0 η0 hη0
  have hBs₀ := F₂.tgt_rep s₀ (C.B s v0) _ hB0
  obtain ⟨ζ, hζ⟩ := (F₁.tgt s₀).isRealization.exists_rep (C.B_at s₀ s v)
  have hζ₂ : (F₂.tgt s₀).rel (F₂.Ψ s₀ (C.B s v0)) ζ := by
    have heq : F₂.Ψ s₀ (C.B s v0) = C.f s₀ (C.B_at s₀ s v) := by
      simp [B_at, v0]
    rw [heq]
    exact C.f_rep s₀ _ ζ hζ
  have hae := targetModel_rel_ae_eq (F₂.tgt s₀) hζ₂ hBs₀
  refine targetModel_rel_of_ae (F₁.tgt s₀) hζ ?_
  filter_upwards [hae, hae0] with y hy hy0
  rw [hy]
  ext u
  have hη0y : η0 y u = (F₁.tgtTransport s₀ y).symm (η y u) := by
    have := congrArg (fun L : PlaneCoord →L[ℝ] T.E => (F₁.tgtTransport s₀ y).symm (L u)) hy0
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using this.symm
  simp only [bAt, bFibre, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply]
  exact congrArg (fun x => (F₂.tgtTransport s₀ y) ((F₂.tgtTransport s y).symm ((F₁.tgtTransport s y) x))) hη0y

/-- Joint continuity of `aAt s₀` in target charts along `(F₁.stage s₀).map`. -/
theorem continuousOn_aAt (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : unitInterval) (x₀ : T.M) :
    ContinuousOn
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₀ x₀ (floerPoint (F₁.stage s₀).map z.2)
          (floerPoint (F₁.stage s₀).map z.2) (C.aAt s₀ z.1 z.2 : T.E →L[ℝ] T.E))
      {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I x₀).source} := by
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := completeSpace_of_finDim
  have huc := continuous_stage_floerPoint F₁
  have hσ₂ : FloerFibreContinuous (fun s => (F₁.stage s).map) F₂.srcTransport := by
    intro a b
    have heq : (fun s => (F₁.stage s).map) = (fun s => (F₂.stage s).map) := funext hmap
    rw [heq]
    exact F₂.continuous_srcTransport a b
  have hrel := continuousOn_relFibre (fun s => (F₁.stage s).map) F₁.srcTransport F₂.srcTransport
    F₁.continuous_srcTransport hσ₂ huc
  intro z₀ hz₀
  let x₁ : T.M := floerPoint (F₁.stage 0).map z₀.2
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I x₀).source}
  let V : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source}
  have hV_open : IsOpen V :=
    (isOpen_extChartAt_source x₁).preimage ((Tube.outward_cont (F₁.stage 0).map true).comp continuous_snd)
  have hz₀V : z₀ ∈ V := mem_extChartAt_source x₁
  have h1 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₀ x₁ (floerPoint (F₁.stage s₀).map z.2) (floerPoint (F₁.stage 0).map z.2)
        ((F₁.srcTransport s₀ z.2).symm : T.E →L[ℝ] T.E)) S z₀ := by
    let g : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
        (F₁.srcTransport s₀ z.2)
    have hg : ContinuousWithinAt g S z₀ := by
      have hmap_s₀ : Continuous (fun z : unitInterval × PlaneCoord => (s₀, z.2)) :=
        continuous_const.prod_mk continuous_snd
      have hsub : MapsTo (fun z : unitInterval × PlaneCoord => (s₀, z.2)) (S ∩ V)
          {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
            floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I x₀).source} := by
        rintro z ⟨hzS, hzV⟩; exact ⟨hzV, hzS⟩
      have hc1 : ContinuousWithinAt g (S ∩ V) z₀ :=
        ContinuousWithinAt.comp
          (g := fun z : unitInterval × PlaneCoord =>
            floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage z.1).map z.2)
              (F₁.srcTransport z.1 z.2))
          (f := fun z : unitInterval × PlaneCoord => (s₀, z.2))
          (F₁.continuous_srcTransport x₁ x₀ (s₀, z₀.2) ⟨hz₀V, hz₀⟩)
          hmap_s₀.continuousWithinAt hsub
      exact hc1.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
    have hunit := (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z₀.2)
      (floerPoint (F₁.stage s₀).map z₀.2) hz₀V hz₀ (F₁.srcTransport s₀ z₀.2)).1
    rcases hunit with ⟨u₀, hu₀⟩
    have hinv_at : ContinuousAt (Ring.inverse : (T.E →L[ℝ] T.E) → (T.E →L[ℝ] T.E)) (g z₀) := by
      rw [show g z₀ = (u₀ : T.E →L[ℝ] T.E) from hu₀.symm]
      exact NormedRing.inverse_continuousAt u₀
    have hinv : ContinuousWithinAt (fun z => Ring.inverse (g z)) S z₀ :=
      hinv_at.comp_continuousWithinAt hg
    refine hinv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))]
        with z ⟨hzS, hzV⟩
      exact (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z.2)
        (floerPoint (F₁.stage s₀).map z.2) hzV hzS (F₁.srcTransport s₀ z.2)).2
    · exact (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z₀.2)
        (floerPoint (F₁.stage s₀).map z₀.2) hz₀V hz₀ (F₁.srcTransport s₀ z₀.2)).2
  have h2 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₁ x₁ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage 0).map z.2)
        (C.aFibre z.1 z.2 : T.E →L[ℝ] T.E)) S z₀ :=
    (hrel x₁ z₀ hz₀V).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))
  have h3 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
        (F₂.srcTransport s₀ z.2)) S z₀ := by
    have hmap_s₀ : Continuous (fun z : unitInterval × PlaneCoord => (s₀, z.2)) :=
      continuous_const.prod_mk continuous_snd
    have hsub : MapsTo (fun z : unitInterval × PlaneCoord => (s₀, z.2)) (S ∩ V)
        {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I x₀).source} := by
      rintro z ⟨hzS, hzV⟩; exact ⟨hzV, hzS⟩
    have hc3 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
          (F₂.srcTransport s₀ z.2)) (S ∩ V) z₀ :=
      ContinuousWithinAt.comp
        (g := fun z : unitInterval × PlaneCoord =>
          floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage z.1).map z.2)
            (F₂.srcTransport z.1 z.2))
        (f := fun z : unitInterval × PlaneCoord => (s₀, z.2))
        (hσ₂ x₁ x₀ (s₀, z₀.2) ⟨hz₀V, hz₀⟩)
        hmap_s₀.continuousWithinAt hsub
    exact hc3.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
  have hprod := (h3.mul h2).mul h1
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))]
      with z ⟨_, hzV⟩
    have hc1 := floerFibreCoord_comp' x₀ x₁ x₁ (floerPoint (F₁.stage s₀).map z.2)
      (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage 0).map z.2) hzV
      ((F₁.srcTransport s₀ z.2).symm : T.E →L[ℝ] T.E) (C.aFibre z.1 z.2 : T.E →L[ℝ] T.E)
    have hc2 := floerFibreCoord_comp' x₀ x₁ x₀ (floerPoint (F₁.stage s₀).map z.2)
      (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2) hzV
      ((C.aFibre z.1 z.2 : T.E →L[ℝ] T.E).comp ((F₁.srcTransport s₀ z.2).symm : T.E →L[ℝ] T.E))
      (F₂.srcTransport s₀ z.2 : T.E →L[ℝ] T.E)
    have hclm : ((C.aAt s₀ z.1 z.2 : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) =
        (F₂.srcTransport s₀ z.2 : T.E →L[ℝ] T.E).comp
          ((C.aFibre z.1 z.2 : T.E →L[ℝ] T.E).comp
            ((F₁.srcTransport s₀ z.2).symm : T.E →L[ℝ] T.E)) := by
      ext v; rfl
    rw [hclm, hc2, hc1]
    rfl
  · have hc1 := floerFibreCoord_comp' x₀ x₁ x₁ (floerPoint (F₁.stage s₀).map z₀.2)
      (floerPoint (F₁.stage 0).map z₀.2) (floerPoint (F₁.stage 0).map z₀.2) hz₀V
      ((F₁.srcTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E) (C.aFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E)
    have hc2 := floerFibreCoord_comp' x₀ x₁ x₀ (floerPoint (F₁.stage s₀).map z₀.2)
      (floerPoint (F₁.stage 0).map z₀.2) (floerPoint (F₁.stage s₀).map z₀.2) hz₀V
      ((C.aFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E).comp ((F₁.srcTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E))
      (F₂.srcTransport s₀ z₀.2 : T.E →L[ℝ] T.E)
    have hclm : ((C.aAt s₀ z₀.1 z₀.2 : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) =
        (F₂.srcTransport s₀ z₀.2 : T.E →L[ℝ] T.E).comp
          ((C.aFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E).comp
            ((F₁.srcTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E)) := by
      ext v; rfl
    rw [hclm, hc2, hc1]
    rfl

/-- Joint continuity of `bAt s₀` in target charts along `(F₁.stage s₀).map`. -/
theorem continuousOn_bAt (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : unitInterval) (x₀ : T.M) :
    ContinuousOn
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₀ x₀ (floerPoint (F₁.stage s₀).map z.2)
          (floerPoint (F₁.stage s₀).map z.2) (C.bAt s₀ z.1 z.2 : T.E →L[ℝ] T.E))
      {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I x₀).source} := by
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := completeSpace_of_finDim
  have huc := continuous_stage_floerPoint F₁
  have hτ₂ : FloerFibreContinuous (fun s => (F₁.stage s).map) F₂.tgtTransport := by
    intro a b
    have heq : (fun s => (F₁.stage s).map) = (fun s => (F₂.stage s).map) := funext hmap
    rw [heq]
    exact F₂.continuous_tgtTransport a b
  have hrel := continuousOn_relFibre (fun s => (F₁.stage s).map) F₁.tgtTransport F₂.tgtTransport
    F₁.continuous_tgtTransport hτ₂ huc
  intro z₀ hz₀
  let x₁ : T.M := floerPoint (F₁.stage 0).map z₀.2
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I x₀).source}
  let V : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source}
  have hV_open : IsOpen V :=
    (isOpen_extChartAt_source x₁).preimage ((Tube.outward_cont (F₁.stage 0).map true).comp continuous_snd)
  have hz₀V : z₀ ∈ V := mem_extChartAt_source x₁
  have h1 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₀ x₁ (floerPoint (F₁.stage s₀).map z.2) (floerPoint (F₁.stage 0).map z.2)
        ((F₁.tgtTransport s₀ z.2).symm : T.E →L[ℝ] T.E)) S z₀ := by
    let g : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
        (F₁.tgtTransport s₀ z.2)
    have hg : ContinuousWithinAt g S z₀ := by
      have hmap_s₀ : Continuous (fun z : unitInterval × PlaneCoord => (s₀, z.2)) :=
        continuous_const.prod_mk continuous_snd
      have hsub : MapsTo (fun z : unitInterval × PlaneCoord => (s₀, z.2)) (S ∩ V)
          {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
            floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I x₀).source} := by
        rintro z ⟨hzS, hzV⟩; exact ⟨hzV, hzS⟩
      have hc1 : ContinuousWithinAt g (S ∩ V) z₀ :=
        ContinuousWithinAt.comp
          (g := fun z : unitInterval × PlaneCoord =>
            floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage z.1).map z.2)
              (F₁.tgtTransport z.1 z.2))
          (f := fun z : unitInterval × PlaneCoord => (s₀, z.2))
          (F₁.continuous_tgtTransport x₁ x₀ (s₀, z₀.2) ⟨hz₀V, hz₀⟩)
          hmap_s₀.continuousWithinAt hsub
      exact hc1.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
    have hunit := (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z₀.2)
      (floerPoint (F₁.stage s₀).map z₀.2) hz₀V hz₀ (F₁.tgtTransport s₀ z₀.2)).1
    rcases hunit with ⟨u₀, hu₀⟩
    have hinv_at : ContinuousAt (Ring.inverse : (T.E →L[ℝ] T.E) → (T.E →L[ℝ] T.E)) (g z₀) := by
      rw [show g z₀ = (u₀ : T.E →L[ℝ] T.E) from hu₀.symm]
      exact NormedRing.inverse_continuousAt u₀
    have hinv : ContinuousWithinAt (fun z => Ring.inverse (g z)) S z₀ :=
      hinv_at.comp_continuousWithinAt hg
    refine hinv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))]
        with z ⟨hzS, hzV⟩
      exact (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z.2)
        (floerPoint (F₁.stage s₀).map z.2) hzV hzS (F₁.tgtTransport s₀ z.2)).2
    · exact (floerFibreCoord_inv' x₁ x₀ (floerPoint (F₁.stage 0).map z₀.2)
        (floerPoint (F₁.stage s₀).map z₀.2) hz₀V hz₀ (F₁.tgtTransport s₀ z₀.2)).2
  have h2 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₁ x₁ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage 0).map z.2)
        (C.bFibre z.1 z.2 : T.E →L[ℝ] T.E)) S z₀ :=
    (hrel x₁ z₀ hz₀V).mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))
  have h3 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
      floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
        (F₂.tgtTransport s₀ z.2)) S z₀ := by
    have hmap_s₀ : Continuous (fun z : unitInterval × PlaneCoord => (s₀, z.2)) :=
      continuous_const.prod_mk continuous_snd
    have hsub : MapsTo (fun z : unitInterval × PlaneCoord => (s₀, z.2)) (S ∩ V)
        {z | floerPoint (F₁.stage 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (F₁.stage z.1).map z.2 ∈ (extChartAt T.I x₀).source} := by
      rintro z ⟨hzS, hzV⟩; exact ⟨hzV, hzS⟩
    have hc3 : ContinuousWithinAt (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2)
          (F₂.tgtTransport s₀ z.2)) (S ∩ V) z₀ :=
      ContinuousWithinAt.comp
        (g := fun z : unitInterval × PlaneCoord =>
          floerFibreCoord x₁ x₀ (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage z.1).map z.2)
            (F₂.tgtTransport z.1 z.2))
        (f := fun z : unitInterval × PlaneCoord => (s₀, z.2))
        (hτ₂ x₁ x₀ (s₀, z₀.2) ⟨hz₀V, hz₀⟩)
        hmap_s₀.continuousWithinAt hsub
    exact hc3.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V)))
  have hprod := (h3.mul h2).mul h1
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hz₀V))]
      with z ⟨_, hzV⟩
    have hc1 := floerFibreCoord_comp' x₀ x₁ x₁ (floerPoint (F₁.stage s₀).map z.2)
      (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage 0).map z.2) hzV
      ((F₁.tgtTransport s₀ z.2).symm : T.E →L[ℝ] T.E) (C.bFibre z.1 z.2 : T.E →L[ℝ] T.E)
    have hc2 := floerFibreCoord_comp' x₀ x₁ x₀ (floerPoint (F₁.stage s₀).map z.2)
      (floerPoint (F₁.stage 0).map z.2) (floerPoint (F₁.stage s₀).map z.2) hzV
      ((C.bFibre z.1 z.2 : T.E →L[ℝ] T.E).comp ((F₁.tgtTransport s₀ z.2).symm : T.E →L[ℝ] T.E))
      (F₂.tgtTransport s₀ z.2 : T.E →L[ℝ] T.E)
    have hclm : ((C.bAt s₀ z.1 z.2 : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) =
        (F₂.tgtTransport s₀ z.2 : T.E →L[ℝ] T.E).comp
          ((C.bFibre z.1 z.2 : T.E →L[ℝ] T.E).comp
            ((F₁.tgtTransport s₀ z.2).symm : T.E →L[ℝ] T.E)) := by
      ext v; rfl
    rw [hclm, hc2, hc1]
    rfl
  · have hc1 := floerFibreCoord_comp' x₀ x₁ x₁ (floerPoint (F₁.stage s₀).map z₀.2)
      (floerPoint (F₁.stage 0).map z₀.2) (floerPoint (F₁.stage 0).map z₀.2) hz₀V
      ((F₁.tgtTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E) (C.bFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E)
    have hc2 := floerFibreCoord_comp' x₀ x₁ x₀ (floerPoint (F₁.stage s₀).map z₀.2)
      (floerPoint (F₁.stage 0).map z₀.2) (floerPoint (F₁.stage s₀).map z₀.2) hz₀V
      ((C.bFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E).comp ((F₁.tgtTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E))
      (F₂.tgtTransport s₀ z₀.2 : T.E →L[ℝ] T.E)
    have hclm : ((C.bAt s₀ z₀.1 z₀.2 : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) =
        (F₂.tgtTransport s₀ z₀.2 : T.E →L[ℝ] T.E).comp
          ((C.bFibre z₀.1 z₀.2 : T.E →L[ℝ] T.E).comp
            ((F₁.tgtTransport s₀ z₀.2).symm : T.E →L[ℝ] T.E)) := by
      ext v; rfl
    rw [hclm, hc2, hc1]
    rfl

private theorem conj_orientation_comp_helper
    {W₀ Y₀ W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {D₀ : W₀ →L[ℝ] Y₀} (hD₀ : fredholmCondition D₀)
    (e₁ : W₀ ≃L[ℝ] W₁) (f₁ : Y₀ ≃L[ℝ] Y₁)
    (e₂ : W₀ ≃L[ℝ] W₂) (f₂ : Y₀ ≃L[ℝ] Y₂)
    (A : W₁ ≃L[ℝ] W₂) (B : Y₁ ≃L[ℝ] Y₂)
    (hA : e₁.trans A = e₂) (hB : f₁.trans B = f₂)
    (c₁ : Conjugation D₀ e₁ f₁) (c₂ : Conjugation D₀ e₂ f₂)
    (hconj : conjugated D₀ e₂ f₂ = conjugated (conjugated D₀ e₁ f₁) A B) :
    (c₁.orientation D₀ e₁ f₁ hD₀).trans
      (conjOrient (conjugated D₀ e₁ f₁) (conjugated D₀ e₂ f₂) A B c₁.fredholm hconj) =
      c₂.orientation D₀ e₂ f₂ hD₀ := by
  subst hA; subst hB
  have htrans := conjugation_orientation_trans hD₀ e₁ f₁ A B
    c₁ (conjOfEquiv (conjugated D₀ e₁ f₁) A B c₁.fredholm) c₂
  unfold conjOrient
  apply LinearEquiv.ext
  intro v
  have hv := LinearEquiv.congr_fun htrans v
  simp only [LinearEquiv.trans_apply] at hv ⊢
  exact hv

set_option maxHeartbeats 800000 in
/-- Deduction of `t₁.orientation h = t₂.orientation h` from the conjugated `pathTransport` identity. -/
theorem orientation_eq_of_pathTransport (C : SameStageComparison t₁ t₂ F₁ F₂)
    (h : PathLifting)
    (hpt : (conjOrient (conjugated m₁.op t₁.entry t₁.exit) (conjugated m₁.op t₂.entry t₂.exit)
        (C.A 0) (C.B 0) t₁.conj.fredholm
        (by simpa [Path.source] using C.path_conj 0)).trans (pathTransport h t₂.path) =
      (pathTransport h t₁.path).trans
        (conjOrient (conjugated m₂.op t₁.entry' t₁.exit') (conjugated m₂.op t₂.entry' t₂.exit')
          (C.A 1) (C.B 1) t₁.conj'.fredholm
          (by simpa [Path.target] using C.path_conj 1))) :
    t₁.orientation h = t₂.orientation h := by
  have h0 := conj_orientation_comp_helper m₁.fredholm t₁.entry t₁.exit t₂.entry t₂.exit
    (C.A 0) (C.B 0) C.A_zero C.B_zero t₁.conj t₂.conj (by simpa [Path.source] using C.path_conj 0)
  have h1 := conj_orientation_comp_helper m₂.fredholm t₁.entry' t₁.exit' t₂.entry' t₂.exit'
    (C.A 1) (C.B 1) C.A_one C.B_one t₁.conj' t₂.conj' (by simpa [Path.target] using C.path_conj 1)
  apply LinearEquiv.ext
  intro v
  unfold FloerTransport.orientation
  simp only [LinearEquiv.trans_apply]
  have hptv := LinearEquiv.congr_fun hpt (t₁.conj.orientation m₁.op t₁.entry t₁.exit m₁.fredholm v)
  simp only [LinearEquiv.trans_apply] at hptv
  have h0v := LinearEquiv.congr_fun h0 v
  simp only [LinearEquiv.trans_apply] at h0v
  rw [h0v] at hptv
  have h1v := LinearEquiv.congr_fun h1
    ((t₁.conj'.orientation m₂.op t₁.entry' t₁.exit' m₂.fredholm).symm
      (pathTransport h t₁.path (t₁.conj.orientation m₁.op t₁.entry t₁.exit m₁.fredholm v)))
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h1v
  rw [← hptv] at h1v
  have := congrArg (t₂.conj'.orientation m₂.op t₂.entry' t₂.exit' m₂.fredholm).symm h1v
  simpa only [LinearEquiv.symm_apply_apply] using this.symm

end SameStageComparison

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
