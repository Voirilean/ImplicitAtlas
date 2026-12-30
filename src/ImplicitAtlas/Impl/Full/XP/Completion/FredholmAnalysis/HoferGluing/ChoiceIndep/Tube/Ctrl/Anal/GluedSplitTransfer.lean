import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.FixedConstants
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.LinearAlgebra

/-!
# Gluing-adapted Banach norms `(W_L, Y_L)` and uniform operator-difference cancellation

Constructs:
1. Shifted half-line transfer helpers (`alongSet_shift_transfer_pos`, `alongSet_shift_transfer_neg`)
   for sections vanishing on one side of a collar where two stages agree up to an axial shift `±L`.
2. `GluedSplitData`: at any sufficiently large neck length `L` where the five auxiliary stages
   `neckDeformStage τ`, `neckShift1Stage`, `neckShift2Stage`, `tail1Stage`, `tail2Stage` lie in
   `G.V_iso`, constructs:
   - `splitW : d₁.glued.W →L[ℝ] m₁.W × m₂.W` and `glueW : m₁.W × m₂.W →L[ℝ] d₁.glued.W`
     with `glueW.comp splitW = id`;
   - `splitY : d₁.glued.Y →L[ℝ] m₁.Y × m₂.Y` and `glueY : m₁.Y × m₂.Y →L[ℝ] d₁.glued.Y`
     with `glueY.comp splitY = id`;
   - Pullback Banach spaces `W_L := SplitBanach splitW glueW ...`, `Y_L := SplitBanach splitY glueY ...`,
     equivalences `eW_L`, `eY_L`, and renormalized family `F := renormTubeDeformFamily qf.F₀ eW_L eY_L`;
   - Sharp exponential bounds `‖qf.restrictW (eW_L.symm w)‖ ≤ C_r * e^{-δ L} * ‖w‖_{W_L}` and
     `‖eY_L (qf.embedY z)‖_{Y_L} ≤ C_e * e^{+δ L} * ‖z‖_{S_q.g.Y}`;
   - Exact `e^{±δ L}` cancellation:
     `‖(F.transport.path τ).1 - (F.transport.path 0).1‖ ≤ (C_e * C_r) * ‖pull D (xq τ) - pull D (xq 0)‖`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
  (source_controlled target_controlled)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

/-! ### 1. Shifted half-line section transfers -/

section HalfLineShiftTransfer

variable {T : FloerTarget} {k : ℕ} {δ : ℝ}

/-- Helper: zero-function is `IsChartSobolev U m 2`. -/
private theorem isChartSobolev_zero_on {U : Set PlaneCoord} {m : ℕ} :
    IsChartSobolev U m 2 (fun _ => (0 : ℝ)) := by
  refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, Memℒp.zero⟩⟩
  change chartWeakDerivWord U (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
  induction (chartDirectionWord ab) with
  | nil => exact EventuallyEq.rfl
  | cons _ _ ih =>
    exact ⟨fun _ => 0, ih,
      fun _ _ => ⟨U, self_mem_nhdsWithin, integrableOn_zero⟩,
      fun _ _ => ⟨U, self_mem_nhdsWithin, integrableOn_zero⟩,
      fun _ _ => by simp⟩

/-- Helper: build a `FloerNormChoice` with a prescribed lower bound on `cut` and prescribed `tube`. -/
private theorem exists_normChoice_with_tubes_and_cut (X : FloerCylinderInput)
    (A : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)) (N_min : ℝ) :
    ∃ c : FloerNormChoice X, c.tube = A ∧ N_min ≤ c.cut := by
  classical
  obtain ⟨N, hin, hN, hNmin⟩ := ((eventually_all.2 fun b =>
    FloerEndMap.eventually_inTube X.map b (A b)).and
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop N_min))).exists
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (FloerConnectionSection.Norm.continuous_liftMap X)).mem_nhds
          (mem_extChartAt_source (I := X.target.I) _))
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (FloerConnectionSection.Norm.isCompact_core N hN).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  let c0 : FloerNormChoice X := Classical.choice (FloerConnectionSection.Norm.floerNormChoice_nonempty X)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let P : PlaneCoord → FloerPatch X := fun y =>
    { base := X.liftMap y
      dim := (c0.patch j0).dim
      frame := (c0.patch j0).frame
      region := Metric.ball y (r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y (Metric.closure_ball_subset_closedBall hz) }
  refine ⟨{ cut := N
            zero_le_cut := hN
            tube := A
            inTube := hin
            m := t.card
            patch := fun j => P (t.equivFin.symm j).1
            covers := fun y hy => ?_ }, rfl, hNmin⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
  change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
    (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact hyz

/-- Positive half-line shifted transfer of `alongSet`: if `s₂.map (z) = s₁.map (z + a • planeDir 1)`
for `B' < (z + a • planeDir 1) 1`, and `f` vanishes for `y 1 ≤ B` (`B' < B`), then
`z ↦ f (z + a • planeDir 1)` lies in `alongSet s₂` whenever `s₁` and `s₂` share positive end `p`. -/
theorem alongSet_shift_transfer_pos {p q₁ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q₁ k δ R₁} {s₂ : FloerStage T p q₂ k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {m : ℕ} (hm4 : 4 ≤ m) (hmk : m ≤ k) (a B' B : ℝ) (hBB : B' < B)
    (hu : ∀ y : PlaneCoord, B' < y 1 →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {f : PlaneCoord → T.E} (hf : f ∈ (alongCarrier c₁ m hm4 hmk).sub)
    (hsupp : ∀ y : PlaneCoord, y 1 ≤ B → f y = 0) :
    (fun z => f (z + a • planeDir 1)) ∈ (alongCarrier c₂ m hm4 hmk).sub := by
  have hper : IsPeriodicAE (fun z => f (z + a • planeDir 1)) := by
    have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf.1
    filter_upwards [hmp] with z hz
    have heq : z + planeDir 0 + a • planeDir 1 = z + a • planeDir 1 + planeDir 0 := by abel
    rwa [heq]
  have hu_z : ∀ z : PlaneCoord, B' < z 1 + a →
      s₂.includeData.1.raw.liftMap z = s₁.includeData.1.raw.liftMap (z + a • planeDir 1) := fun z hz => by
    have h1 : B' < (z + a • planeDir 1) 1 := by
      have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
      rwa [this]
    have h2 := hu (z + a • planeDir 1) h1
    have hcancel : z + a • planeDir 1 + (-a) • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hcancel] at h2
    exact h2
  have hloc : s₂.includeData.1.raw.IsLocalSobolev m (fun z => f (z + a • planeDir 1)) := by
    intro P i
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z₀ hz₀ => ?_
    by_cases hgt : B' < z₀ 1 + a
    · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1
        (isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const))
        z₀ hgt
      let b : T.M := P.base
      have hsrc : (s₂.includeData.1.raw.liftMap z₀ : T.M) ∈ (extChartAt T.I b).source :=
        P.inPatch hz₀
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source (I := T.I) b).preimage
          (FloerConnectionSection.Norm.continuous_liftMap s₂.includeData.1.raw)) z₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      have hcl_gt : ∀ z ∈ closure (ball z₀ r), B' < z 1 + a := fun z hz => by
        rw [closure_ball z₀ hr.ne'] at hz
        exact hball₀ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hcl_src : ∀ z ∈ closure (ball z₀ r), (s₂.includeData.1.raw.liftMap z : T.M) ∈ (extChartAt T.I b).source := fun z hz => by
        rw [closure_ball z₀ hr.ne'] at hz
        exact hball₁ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by dsimp [r]; linarith [min_le_right r₀ r₁])))
      let P₁ : FloerPatch s₁.includeData.1.raw :=
        { base := b
          dim := P.dim
          frame := P.frame
          region := (fun z => z + a • planeDir 1) '' ball z₀ r
          isOpen_region := (Homeomorph.addRight (a • planeDir 1)).isOpenMap _ isOpen_ball
          isCompact_closure := by
            have hcl : closure ((fun z => z + a • planeDir 1) '' ball z₀ r) =
                (fun z => z + a • planeDir 1) '' closure (ball z₀ r) :=
              (Homeomorph.addRight (a • planeDir 1)).image_closure _ |>.symm
            rw [hcl]
            exact (isCompact_closedBall z₀ r |>.of_isClosed_subset isClosed_closure
              (by rw [closure_ball z₀ hr.ne'])).image (continuous_id.add continuous_const)
          inPatch := fun y hy => by
            have hcl : closure ((fun z => z + a • planeDir 1) '' ball z₀ r) =
                (fun z => z + a • planeDir 1) '' closure (ball z₀ r) :=
              (Homeomorph.addRight (a • planeDir 1)).image_closure _ |>.symm
            rw [hcl] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            change (s₁.includeData.1.raw.liftMap (z + a • planeDir 1) : T.M) ∈ (extChartAt T.I b).source
            rw [← hu_z z (hcl_gt z hz)]
            exact hcl_src z hz }
      have hsob₁ : IsChartSobolev P₁.region m 2 (fun y => P₁.expr f y i) := hf.2.1 P₁ i
      have htr := (chartSobolev_translate P₁.isOpen_region (a • planeDir 1) hsob₁).1
      have hpre_reg : (fun z => z + a • planeDir 1) ⁻¹' P₁.region = ball z₀ r := by
        ext z
        constructor
        · rintro ⟨w, hw, hwz⟩
          have hwz' : w = z := add_right_cancel hwz
          rwa [← hwz']
        · intro hz
          exact ⟨z, hz, rfl⟩
      rw [hpre_reg] at htr
      obtain ⟨G, hG⟩ := htr
      refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      exact congrArg (fun u => P.frame u i) (mfderiv_extChart_congr T P.base (hu_z z (hcl_gt z (subset_closure hz))) _)
    · have hlt : z₀ 1 + a < B := by linarith [not_lt.1 hgt]
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
        (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const) continuous_const)
        z₀ hlt
      obtain ⟨G, hG⟩ := isChartSobolev_zero_on (U := ball z₀ r) (m := m)
      refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hle : (z + a • planeDir 1) 1 ≤ B := by
        have h1 : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rw [h1]; exact (show z 1 + a < B from hball hz).le
      simp only [FloerPatch.expr, hsupp _ hle, map_zero, Pi.zero_apply]
  -- Now transfer tail via matched `c₁'` (with `c₁'.tube true = c₂.tube true`) and `c₂'` (with large cut)!
  obtain ⟨c₁', hc₁'_tube⟩ := exists_normChoice_with_tubes s₁.includeData.1.raw
    (fun b => match b with | true => c₂.tube true | false => c₁.tube false)
  have hf' : f ∈ (alongCarrier c₁' m hm4 hmk).sub := alongSet_change c₁ c₁' m hm4 hmk hf
  let N_big : ℝ := max (max c₁'.cut c₂.cut) (max (|B| + |a| + 2) (c₁'.cut - a + 2))
  obtain ⟨c₂', hc₂'_tube, hc₂'_cut⟩ := exists_normChoice_with_tubes_and_cut s₂.includeData.1.raw c₂.tube N_big
  have hmem_big : (fun z => f (z + a • planeDir 1)) ∈ alongSet s₂.includeData.1 c₂' m := by
    refine ⟨hper, hloc, fun b => ?_⟩
    rw [hc₂'_tube]
    cases b with
    | true =>
      have hft : IsFloerTail m δ c₁'.cut (s₁.includeData.1.raw.tubeExpr true (c₂.tube true) f) := by
        have h := hf'.2.2 true
        rwa [hc₁'_tube] at h
      have hsh := (floerTailNorm_shift_le (s₀ := -a) (M := c₂'.cut)
        (by have h1 : c₁'.cut - a + 2 ≤ N_big := le_trans (le_max_right _ _) (le_max_right _ _); linarith)
        hft).1
      obtain ⟨G, hG, hlt⟩ := hsh
      refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩
      filter_upwards [ae_restrict_mem (isOpen_endStrip' c₂'.cut).measurableSet] with z hz
      have hgt : B' < z 1 + a := by
        have h1 : |B| + |a| + 2 ≤ N_big := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : c₂'.cut < z 1 := hz
        linarith [le_abs_self B, neg_le_abs a, le_abs_self a]
      have h0 : (z + !₂[0, -(-a)]) 0 = z 0 := by simp
      have heq : z + a • planeDir 1 = z + !₂[0, -(-a)] := by ext j; fin_cases j <;> simp [planeDir]
      have hpt : s₂.includeData.1.raw.map.outward true z =
          s₁.includeData.1.raw.map.outward true (z + !₂[0, -(-a)]) := by
        rw [← heq]; exact hu_z z hgt
      simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, heq]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (c₂.tube true).log (t : FloerTime)) h0.symm) hpt _ i
    | false =>
      refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩,
        by simp only [floerTailJetPow, zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]⟩
      have h0 : (fun y => s₂.includeData.1.raw.tubeExpr false (c₂.tube false) (fun z => f (z + a • planeDir 1)) y i) =ᵐ[volume.restrict (endStrip c₂'.cut)]
          fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' c₂'.cut).measurableSet] with y hy
        have hle : (reflectAt false y + a • planeDir 1) 1 ≤ B := by
          have h1 : (reflectAt false y + a • planeDir 1) 1 = -(y 1) + a := by simp [reflectAt, planeDir]; ring
          have h2 : |B| + |a| + 2 ≤ N_big := le_trans (le_max_left _ _) (le_max_right _ _)
          have h3 : c₂'.cut < y 1 := hy
          rw [h1]; linarith [neg_le_abs B, le_abs_self a]
        simp only [FloerCylinderInput.tubeExpr, hsupp _ hle, map_zero, Pi.zero_apply]; rfl
      refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
      change chartWeakDerivWord (endStrip c₂'.cut) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
  exact alongSet_change c₂' c₂ m hm4 hmk hmem_big

/-- Negative half-line shifted transfer of `alongSet`: if `s₂.map z = s₁.map (z + a • planeDir 1)`
for `(z + a • planeDir 1) 1 < -B'`, and `f` vanishes for `-B ≤ y 1` (`B' < B`), then
`z ↦ f (z + a • planeDir 1)` lies in `alongSet s₂` whenever `s₁` and `s₂` share negative end `r`. -/
theorem alongSet_shift_transfer_neg {p₁ p₂ r : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ r k δ R₁} {s₂ : FloerStage T p₂ r k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    {m : ℕ} (hm4 : 4 ≤ m) (hmk : m ≤ k) (a B' B : ℝ) (hBB : B' < B)
    (hu : ∀ y : PlaneCoord, y 1 < -B' →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {f : PlaneCoord → T.E} (hf : f ∈ (alongCarrier c₁ m hm4 hmk).sub)
    (hsupp : ∀ y : PlaneCoord, -B ≤ y 1 → f y = 0) :
    (fun z => f (z + a • planeDir 1)) ∈ (alongCarrier c₂ m hm4 hmk).sub := by
  have hper : IsPeriodicAE (fun z => f (z + a • planeDir 1)) := by
    have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf.1
    filter_upwards [hmp] with z hz
    have heq : z + planeDir 0 + a • planeDir 1 = z + a • planeDir 1 + planeDir 0 := by abel
    rwa [heq]
  have hu_z : ∀ z : PlaneCoord, z 1 + a < -B' →
      s₂.includeData.1.raw.liftMap z = s₁.includeData.1.raw.liftMap (z + a • planeDir 1) := fun z hz => by
    have h1 : (z + a • planeDir 1) 1 < -B' := by
      have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
      rwa [this]
    have h2 := hu (z + a • planeDir 1) h1
    have hcancel : z + a • planeDir 1 + (-a) • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hcancel] at h2
    exact h2
  have hloc : s₂.includeData.1.raw.IsLocalSobolev m (fun z => f (z + a • planeDir 1)) := by
    intro P i
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z₀ hz₀ => ?_
    by_cases hlt : z₀ 1 + a < -B'
    · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1
        (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const) continuous_const)
        z₀ hlt
      let b : T.M := P.base
      have hsrc : (s₂.includeData.1.raw.liftMap z₀ : T.M) ∈ (extChartAt T.I b).source :=
        P.inPatch hz₀
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source (I := T.I) b).preimage
          (FloerConnectionSection.Norm.continuous_liftMap s₂.includeData.1.raw)) z₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      have hcl_lt : ∀ z ∈ closure (ball z₀ r), z 1 + a < -B' := fun z hz => by
        rw [closure_ball z₀ hr.ne'] at hz
        exact hball₀ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hcl_src : ∀ z ∈ closure (ball z₀ r), (s₂.includeData.1.raw.liftMap z : T.M) ∈ (extChartAt T.I b).source := fun z hz => by
        rw [closure_ball z₀ hr.ne'] at hz
        exact hball₁ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (by dsimp [r]; linarith [min_le_right r₀ r₁])))
      let P₁ : FloerPatch s₁.includeData.1.raw :=
        { base := b
          dim := P.dim
          frame := P.frame
          region := (fun z => z + a • planeDir 1) '' ball z₀ r
          isOpen_region := (Homeomorph.addRight (a • planeDir 1)).isOpenMap _ isOpen_ball
          isCompact_closure := by
            have hcl : closure ((fun z => z + a • planeDir 1) '' ball z₀ r) =
                (fun z => z + a • planeDir 1) '' closure (ball z₀ r) :=
              (Homeomorph.addRight (a • planeDir 1)).image_closure _ |>.symm
            rw [hcl]
            exact (isCompact_closedBall z₀ r |>.of_isClosed_subset isClosed_closure
              (by rw [closure_ball z₀ hr.ne'])).image (continuous_id.add continuous_const)
          inPatch := fun y hy => by
            have hcl : closure ((fun z => z + a • planeDir 1) '' ball z₀ r) =
                (fun z => z + a • planeDir 1) '' closure (ball z₀ r) :=
              (Homeomorph.addRight (a • planeDir 1)).image_closure _ |>.symm
            rw [hcl] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            change (s₁.includeData.1.raw.liftMap (z + a • planeDir 1) : T.M) ∈ (extChartAt T.I b).source
            rw [← hu_z z (hcl_lt z hz)]
            exact hcl_src z hz }
      have hsob₁ : IsChartSobolev P₁.region m 2 (fun y => P₁.expr f y i) := hf.2.1 P₁ i
      have htr := (chartSobolev_translate P₁.isOpen_region (a • planeDir 1) hsob₁).1
      have hpre_reg : (fun z => z + a • planeDir 1) ⁻¹' P₁.region = ball z₀ r := by
        ext z
        constructor
        · rintro ⟨w, hw, hwz⟩
          have hwz' : w = z := add_right_cancel hwz
          rwa [← hwz']
        · intro hz
          exact ⟨z, hz, rfl⟩
      rw [hpre_reg] at htr
      obtain ⟨G, hG⟩ := htr
      refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      exact congrArg (fun u => P.frame u i) (mfderiv_extChart_congr T P.base (hu_z z (hcl_lt z (subset_closure hz))) _)
    · have hgt : -B < z₀ 1 + a := by linarith [not_lt.1 hlt]
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
        (isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const))
        z₀ hgt
      obtain ⟨G, hG⟩ := isChartSobolev_zero_on (U := ball z₀ r) (m := m)
      refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hge : -B ≤ (z + a • planeDir 1) 1 := by
        have h1 : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rw [h1]; exact (show -B < z 1 + a from hball hz).le
      simp only [FloerPatch.expr, hsupp _ hge, map_zero, Pi.zero_apply]
  obtain ⟨c₁', hc₁'_tube⟩ := exists_normChoice_with_tubes s₁.includeData.1.raw
    (fun b => match b with | true => c₁.tube true | false => c₂.tube false)
  have hf' : f ∈ (alongCarrier c₁' m hm4 hmk).sub := alongSet_change c₁ c₁' m hm4 hmk hf
  let N_big : ℝ := max (max c₁'.cut c₂.cut) (max (|B| + |a| + 2) (c₁'.cut + a + 2))
  obtain ⟨c₂', hc₂'_tube, hc₂'_cut⟩ := exists_normChoice_with_tubes_and_cut s₂.includeData.1.raw c₂.tube N_big
  have hmem_big : (fun z => f (z + a • planeDir 1)) ∈ alongSet s₂.includeData.1 c₂' m := by
    refine ⟨hper, hloc, fun b => ?_⟩
    rw [hc₂'_tube]
    cases b with
    | false =>
      have hft : IsFloerTail m δ c₁'.cut (s₁.includeData.1.raw.tubeExpr false (c₂.tube false) f) := by
        have h := hf'.2.2 false
        rwa [hc₁'_tube] at h
      have hsh := (floerTailNorm_shift_le (s₀ := a) (M := c₂'.cut)
        (by have h1 : c₁'.cut + a + 2 ≤ N_big := le_trans (le_max_right _ _) (le_max_right _ _); linarith)
        hft).1
      obtain ⟨G, hG, hlt⟩ := hsh
      refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩
      filter_upwards [ae_restrict_mem (isOpen_endStrip' c₂'.cut).measurableSet] with y hy
      have hlt' : (reflectAt false y) 1 + a < -B' := by
        have h1 : |B| + |a| + 2 ≤ N_big := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : c₂'.cut < y 1 := hy
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [hr1]; linarith [neg_le_abs B, le_abs_self a, le_abs_self B]
      have h0 : (y + !₂[0, -a]) 0 = y 0 := by simp
      have heq : reflectAt false y + a • planeDir 1 = reflectAt false (y + !₂[0, -a]) := by
        ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
      have hpt : s₂.includeData.1.raw.map.outward false y =
          s₁.includeData.1.raw.map.outward false (y + !₂[0, -a]) := by
        have h1 := hu_z (reflectAt false y) hlt'
        rw [heq] at h1
        have hr0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hr0' : (reflectAt false (y + !₂[0, -a])) 0 = (y + !₂[0, -a]) 0 := by simp [reflectAt, planeDir]
        have hr1' : (reflectAt false (y + !₂[0, -a])) 1 = -((y + !₂[0, -a]) 1) := by simp [reflectAt, planeDir]; ring
        simpa only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, hr0, hr1, hr0', hr1'] using h1
      simp only [FloerCylinderInput.tubeExpr, heq]
      exact mfderiv_base_congr T (congrArg (fun t : ℝ => (c₂.tube false).log (t : FloerTime)) h0.symm) hpt _ i
    | true =>
      refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩,
        by simp only [floerTailJetPow, zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]⟩
      have h0 : (fun y => s₂.includeData.1.raw.tubeExpr true (c₂.tube true) (fun z => f (z + a • planeDir 1)) y i) =ᵐ[volume.restrict (endStrip c₂'.cut)]
          fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' c₂'.cut).measurableSet] with y hy
        have hge : -B ≤ (y + a • planeDir 1) 1 := by
          have h1 : (y + a • planeDir 1) 1 = y 1 + a := by simp [planeDir]
          have h2 : |B| + |a| + 2 ≤ N_big := le_trans (le_max_left _ _) (le_max_right _ _)
          have h3 : c₂'.cut < y 1 := hy
          rw [h1]; linarith [neg_le_abs B, le_abs_self B, neg_le_abs a]
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ite_true, hsupp _ hge, map_zero, Pi.zero_apply]; rfl
      refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
      change chartWeakDerivWord (endStrip c₂'.cut) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨endStrip c₂'.cut, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
  exact alongSet_change c₂' c₂ m hm4 hmk hmem_big

/-- Positive half-line shifted transfer of `targetSpace`. -/
theorem targetSpace_shift_transfer_pos {p q₁ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q₁ k δ R₁} {s₂ : FloerStage T p q₂ k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    (a B' B : ℝ) (hBB : B' < B)
    (hJ : ∀ s : ℝ, B' < s → s₂.path.J (s - a) = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, B' < y 1 →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : η ∈ (targetSpace (x := s₁.includeData.1) c₁).sub)
    (hsupp : ∀ y : PlaneCoord, y 1 ≤ B → η y = 0) :
    (fun z => η (z + a • planeDir 1)) ∈ (targetSpace (x := s₂.includeData.1) c₂).sub := by
  obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
  refine (mem_targetCarrier_iff (x := s₂.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
  · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hper
    filter_upwards [hmp] with z hz
    have heq : z + planeDir 0 + a • planeDir 1 = z + a • planeDir 1 + planeDir 0 := by abel
    rwa [heq]
  · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hanti
    filter_upwards [hmp] with z hz v
    by_cases hgt : B' < z 1 + a
    · have h1 : B' < (z + a • planeDir 1) 1 := by
        have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rwa [this]
      have hJ' : s₂.path.J (z 1) = s₁.path.J ((z + a • planeDir 1) 1) := by
        have hsub : (z + a • planeDir 1) 1 - a = z 1 := by simp [planeDir]
        simpa only [hsub] using hJ ((z + a • planeDir 1) 1) h1
      have hu' : s₂.map.outward true z = s₁.map.outward true (z + a • planeDir 1) := by
        have hcancel : z + a • planeDir 1 + (-a) • planeDir 1 = z := by
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        simpa only [hcancel] using hu (z + a • planeDir 1) h1
      change η (z + a • planeDir 1) (planeRot v) =
        -((s₂.path.J (z 1)).endo (s₂.map.outward true z) (η (z + a • planeDir 1) v))
      rw [hJ', hu']; exact hz v
    · have hle : (z + a • planeDir 1) 1 ≤ B := by
        have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rw [this]; linarith [not_lt.1 hgt]
      change η (z + a • planeDir 1) (planeRot v) =
        -((s₂.path.J (z 1)).endo (s₂.map.outward true z) (η (z + a • planeDir 1) v))
      rw [hsupp _ hle, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, map_zero, neg_zero]
  · exact alongSet_shift_transfer_pos c₁ c₂ (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)
      a B' B hBB hu (hcomp d) fun y hy => by simp [component, hsupp y hy]; rfl

/-- Negative half-line shifted transfer of `targetSpace`. -/
theorem targetSpace_shift_transfer_neg {p₁ p₂ r : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ r k δ R₁} {s₂ : FloerStage T p₂ r k δ R₂}
    (c₁ : FloerNormChoice s₁.includeData.1.raw) (c₂ : FloerNormChoice s₂.includeData.1.raw)
    (a B' B : ℝ) (hBB : B' < B)
    (hJ : ∀ s : ℝ, s < -B' → s₂.path.J (s - a) = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, y 1 < -B' →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : η ∈ (targetSpace (x := s₁.includeData.1) c₁).sub)
    (hsupp : ∀ y : PlaneCoord, -B ≤ y 1 → η y = 0) :
    (fun z => η (z + a • planeDir 1)) ∈ (targetSpace (x := s₂.includeData.1) c₂).sub := by
  obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
  refine (mem_targetCarrier_iff (x := s₂.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
  · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hper
    filter_upwards [hmp] with z hz
    have heq : z + planeDir 0 + a • planeDir 1 = z + a • planeDir 1 + planeDir 0 := by abel
    rwa [heq]
  · have hmp := (measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hanti
    filter_upwards [hmp] with z hz v
    by_cases hlt : z 1 + a < -B'
    · have h1 : (z + a • planeDir 1) 1 < -B' := by
        have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rwa [this]
      have hJ' : s₂.path.J (z 1) = s₁.path.J ((z + a • planeDir 1) 1) := by
        have hsub : (z + a • planeDir 1) 1 - a = z 1 := by simp [planeDir]
        simpa only [hsub] using hJ ((z + a • planeDir 1) 1) h1
      have hu' : s₂.map.outward true z = s₁.map.outward true (z + a • planeDir 1) := by
        have hcancel : z + a • planeDir 1 + (-a) • planeDir 1 = z := by
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        simpa only [hcancel] using hu (z + a • planeDir 1) h1
      change η (z + a • planeDir 1) (planeRot v) =
        -((s₂.path.J (z 1)).endo (s₂.map.outward true z) (η (z + a • planeDir 1) v))
      rw [hJ', hu']; exact hz v
    · have hge : -B ≤ (z + a • planeDir 1) 1 := by
        have : (z + a • planeDir 1) 1 = z 1 + a := by simp [planeDir]
        rw [this]; linarith [not_lt.1 hlt]
      change η (z + a • planeDir 1) (planeRot v) =
        -((s₂.path.J (z 1)).endo (s₂.map.outward true z) (η (z + a • planeDir 1) v))
      rw [hsupp _ hge, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, map_zero, neg_zero]
  · exact alongSet_shift_transfer_neg c₁ c₂ (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)
      a B' B hBB hu (hcomp d) fun y hy => by simp [component, hsupp y hy]; rfl

/-- CLM builder for shifted half-line transfer of source sections (with cutoff `φ` vanishing for `y 1 ≤ B`). -/
theorem exists_shift_pos_clm_src {p q₁ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q₁ k δ R₁} {s₂ : FloerStage T p q₂ k δ R₂}
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (m₁ : FloerSourceModel s₁.includeData.1 W₁) (m₂ : FloerSourceModel s₂.includeData.1 W₂)
    (a B' B : ℝ) (hBB : B' < B)
    (hu : ∀ y : PlaneCoord, B' < y 1 →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Rφ cPos : ℝ} (hpos : ∀ s, Rφ ≤ s → φ s = cPos) (hsupp : ∀ s, s ≤ B → φ s = 0) :
    ∃ T_op : W₁ →L[ℝ] W₂, ∀ (w : W₁) (ξ : PlaneCoord → T.E), m₁.rel w ξ →
      m₂.rel (T_op w) (fun z => φ ((z + a • planeDir 1) 1) • ξ (z + a • planeDir 1)) := by
  let Llin : FloerAlong s₁.includeData.1.raw →ₗ[ℝ] FloerAlong s₂.includeData.1.raw :=
    { toFun := fun ξ z => φ ((z + a • planeDir 1) 1) • ξ (z + a • planeDir 1)
      map_add' := fun _ _ => by ext z; exact smul_add _ _ _
      map_smul' := fun r _ => by ext z; exact smul_comm _ _ _ }
  have hmem : ∀ ξ ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin ξ ∈ (sourceSpace (x := s₂.includeData.1) m₂.choice).sub := fun ξ hξ => by
    have hmul : (fun y => φ (y 1) • ξ y) ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub :=
      alongSet_smul_axis_const_ends m₁.choice (four_le_order s₁.includeData.1) le_rfl hφ
        (R := max Rφ (-B)) (cPos := cPos) (cNeg := 0)
        (fun s hs => hpos s ((le_max_left _ _).trans hs))
        (fun s hs => hsupp s (by linarith [le_max_right Rφ (-B)])) hξ
    exact alongSet_shift_transfer_pos m₁.choice m₂.choice (four_le_order s₁.includeData.1) le_rfl
      a B' B hBB hu hmul fun y hy => by rw [hsupp (y 1) hy, zero_smul]
  exact exists_clm_of_carrier_map (source_controlled m₁.choice) (source_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun ξ hξ h0 => sourceSpace_ae_zero_of_nrm_zero m₁.choice hξ h0) Llin hmem
    (fun ξ _ hae => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae).mono
      fun z hz => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hz, smul_zero])
    (fun f _ hf => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf).mono
      fun z hz => by
        have hc : Continuous (fun v : T.E => φ ((z + a • planeDir 1) 1) • v) := continuous_const.smul continuous_id
        have h1 := hc.continuousAt.tendsto.comp hz
        rw [smul_zero] at h1
        exact h1)

/-- CLM builder for shifted negative half-line transfer of source sections (with cutoff `φ` vanishing for `-B ≤ y 1`). -/
theorem exists_shift_neg_clm_src {p₁ p₂ r : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ r k δ R₁} {s₂ : FloerStage T p₂ r k δ R₂}
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (m₁ : FloerSourceModel s₁.includeData.1 W₁) (m₂ : FloerSourceModel s₂.includeData.1 W₂)
    (a B' B : ℝ) (hBB : B' < B)
    (hu : ∀ y : PlaneCoord, y 1 < -B' →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Rφ cNeg : ℝ} (hneg : ∀ s, s ≤ -Rφ → φ s = cNeg) (hsupp : ∀ s, -B ≤ s → φ s = 0) :
    ∃ T_op : W₁ →L[ℝ] W₂, ∀ (w : W₁) (ξ : PlaneCoord → T.E), m₁.rel w ξ →
      m₂.rel (T_op w) (fun z => φ ((z + a • planeDir 1) 1) • ξ (z + a • planeDir 1)) := by
  let Llin : FloerAlong s₁.includeData.1.raw →ₗ[ℝ] FloerAlong s₂.includeData.1.raw :=
    { toFun := fun ξ z => φ ((z + a • planeDir 1) 1) • ξ (z + a • planeDir 1)
      map_add' := fun _ _ => by ext z; exact smul_add _ _ _
      map_smul' := fun r _ => by ext z; exact smul_comm _ _ _ }
  have hmem : ∀ ξ ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin ξ ∈ (sourceSpace (x := s₂.includeData.1) m₂.choice).sub := fun ξ hξ => by
    have hmul : (fun y => φ (y 1) • ξ y) ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub :=
      alongSet_smul_axis_const_ends m₁.choice (four_le_order s₁.includeData.1) le_rfl hφ
        (R := max Rφ (-B)) (cPos := 0) (cNeg := cNeg)
        (fun s hs => hsupp s (by linarith [le_max_right Rφ (-B)]))
        (fun s hs => hneg s (by linarith [le_max_left Rφ (-B)])) hξ
    exact alongSet_shift_transfer_neg m₁.choice m₂.choice (four_le_order s₁.includeData.1) le_rfl
      a B' B hBB hu hmul fun y hy => by rw [hsupp (y 1) hy, zero_smul]
  exact exists_clm_of_carrier_map (source_controlled m₁.choice) (source_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun ξ hξ h0 => sourceSpace_ae_zero_of_nrm_zero m₁.choice hξ h0) Llin hmem
    (fun ξ _ hae => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae).mono
      fun z hz => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hz, smul_zero])
    (fun f _ hf => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf).mono
      fun z hz => by
        have hc : Continuous (fun v : T.E => φ ((z + a • planeDir 1) 1) • v) := continuous_const.smul continuous_id
        have h1 := hc.continuousAt.tendsto.comp hz
        rw [smul_zero] at h1
        exact h1)

/-- CLM builder for shifted positive half-line transfer of target `(0,1)`-forms. -/
theorem exists_shift_pos_clm_tgt {p q₁ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q₁ k δ R₁} {s₂ : FloerStage T p q₂ k δ R₂}
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (m₁ : FloerTargetModel s₁.includeData.1 Y₁) (m₂ : FloerTargetModel s₂.includeData.1 Y₂)
    (a B' B : ℝ) (hBB : B' < B)
    (hJ : ∀ s : ℝ, B' < s → s₂.path.J (s - a) = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, B' < y 1 →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Rφ cPos : ℝ} (hpos : ∀ s, Rφ ≤ s → φ s = cPos) (hsupp : ∀ s, s ≤ B → φ s = 0) :
    ∃ T_op : Y₁ →L[ℝ] Y₂, ∀ (w : Y₁) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.rel w η →
      m₂.rel (T_op w) (fun z => φ ((z + a • planeDir 1) 1) • η (z + a • planeDir 1)) := by
  let Llin : FloerForms s₁.includeData.1.raw →ₗ[ℝ] FloerForms s₂.includeData.1.raw :=
    { toFun := fun η z => φ ((z + a • planeDir 1) 1) • η (z + a • planeDir 1)
      map_add' := fun _ _ => by ext z v; exact smul_add _ _ _
      map_smul' := fun r _ => by ext z v; exact smul_comm _ _ _ }
  have hmem : ∀ η ∈ (targetSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin η ∈ (targetSpace (x := s₂.includeData.1) m₂.choice).sub := fun η hη => by
    obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
    have hmul : (fun y => φ (y 1) • η y) ∈ (targetSpace (x := s₁.includeData.1) m₁.choice).sub := by
      refine (mem_targetCarrier_iff (x := s₁.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · filter_upwards [hper] with y hy
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        rw [h1, hy]
      · filter_upwards [hanti] with y hy v
        simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
      · exact alongSet_smul_axis_const_ends m₁.choice (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _) hφ
          (R := max Rφ (-B)) (cPos := cPos) (cNeg := 0)
          (fun s hs => hpos s ((le_max_left _ _).trans hs))
          (fun s hs => hsupp s (by linarith [le_max_right Rφ (-B)])) (hcomp d)
    exact targetSpace_shift_transfer_pos m₁.choice m₂.choice a B' B hBB hJ hu hmul
      fun y hy => by rw [hsupp (y 1) hy, zero_smul]
  exact exists_clm_of_carrier_map (target_controlled m₁.choice) (target_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun η hη h0 => targetSpace_ae_zero_of_nrm_zero m₁.choice hη h0) Llin hmem
    (fun η _ hae => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae).mono
      fun z hz => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hz, smul_zero])
    (fun f _ hf => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf).mono
      fun z hz => by
        have hc : Continuous (fun L : PlaneCoord →L[ℝ] T.E => φ ((z + a • planeDir 1) 1) • L) :=
          continuous_const.smul continuous_id
        have h1 := hc.continuousAt.tendsto.comp hz
        rw [smul_zero] at h1
        exact h1)

/-- CLM builder for shifted negative half-line transfer of target `(0,1)`-forms. -/
theorem exists_shift_neg_clm_tgt {p₁ p₂ r : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ r k δ R₁} {s₂ : FloerStage T p₂ r k δ R₂}
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (m₁ : FloerTargetModel s₁.includeData.1 Y₁) (m₂ : FloerTargetModel s₂.includeData.1 Y₂)
    (a B' B : ℝ) (hBB : B' < B)
    (hJ : ∀ s : ℝ, s < -B' → s₂.path.J (s - a) = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, y 1 < -B' →
      s₂.map.outward true (y + (-a) • planeDir 1) = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Rφ cNeg : ℝ} (hneg : ∀ s, s ≤ -Rφ → φ s = cNeg) (hsupp : ∀ s, -B ≤ s → φ s = 0) :
    ∃ T_op : Y₁ →L[ℝ] Y₂, ∀ (w : Y₁) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.rel w η →
      m₂.rel (T_op w) (fun z => φ ((z + a • planeDir 1) 1) • η (z + a • planeDir 1)) := by
  let Llin : FloerForms s₁.includeData.1.raw →ₗ[ℝ] FloerForms s₂.includeData.1.raw :=
    { toFun := fun η z => φ ((z + a • planeDir 1) 1) • η (z + a • planeDir 1)
      map_add' := fun _ _ => by ext z v; exact smul_add _ _ _
      map_smul' := fun r _ => by ext z v; exact smul_comm _ _ _ }
  have hmem : ∀ η ∈ (targetSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin η ∈ (targetSpace (x := s₂.includeData.1) m₂.choice).sub := fun η hη => by
    obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
    have hmul : (fun y => φ (y 1) • η y) ∈ (targetSpace (x := s₁.includeData.1) m₁.choice).sub := by
      refine (mem_targetCarrier_iff (x := s₁.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · filter_upwards [hper] with y hy
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        rw [h1, hy]
      · filter_upwards [hanti] with y hy v
        simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
      · exact alongSet_smul_axis_const_ends m₁.choice (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _) hφ
          (R := max Rφ (-B)) (cPos := 0) (cNeg := cNeg)
          (fun s hs => hsupp s (by linarith [le_max_right Rφ (-B)]))
          (fun s hs => hneg s (by linarith [le_max_left Rφ (-B)])) (hcomp d)
    exact targetSpace_shift_transfer_neg m₁.choice m₂.choice a B' B hBB hJ hu hmul
      fun y hy => by rw [hsupp (y 1) hy, zero_smul]
  exact exists_clm_of_carrier_map (target_controlled m₁.choice) (target_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun η hη h0 => targetSpace_ae_zero_of_nrm_zero m₁.choice hη h0) Llin hmem
    (fun η _ hae => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hae).mono
      fun z hz => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hz, smul_zero])
    (fun f _ hf => ((measurePreserving_add_right volume (a • planeDir 1)).quasiMeasurePreserving.ae hf).mono
      fun z hz => by
        have hc : Continuous (fun L : PlaneCoord →L[ℝ] T.E => φ ((z + a • planeDir 1) 1) • L) :=
          continuous_const.smul continuous_id
        have h1 := hc.continuousAt.tendsto.comp hz
        rw [smul_zero] at h1
        exact h1)

/-- CLM builder for unshifted compactly-supported transfer (`|y 1| ≤ B < B'`) of source sections. -/
theorem exists_compact_clm_src {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (m₁ : FloerSourceModel s₁.includeData.1 W₁) (m₂ : FloerSourceModel s₂.includeData.1 W₂)
    {B B' : ℝ} (hB : 0 ≤ B) (hBB' : B < B')
    (hu : ∀ y : PlaneCoord, |y 1| < B' → s₂.map.outward true y = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ s, B ≤ |s| → φ s = 0) :
    ∃ T_op : W₁ →L[ℝ] W₂, ∀ (w : W₁) (ξ : PlaneCoord → T.E), m₁.rel w ξ →
      m₂.rel (T_op w) (fun y => φ (y 1) • ξ y) := by
  let Llin : FloerAlong s₁.includeData.1.raw →ₗ[ℝ] FloerAlong s₂.includeData.1.raw :=
    { toFun := fun ξ y => φ (y 1) • ξ y
      map_add' := fun _ _ => by ext y; exact smul_add _ _ _
      map_smul' := fun r _ => by ext y; exact smul_comm _ _ _ }
  have hmem : ∀ ξ ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin ξ ∈ (sourceSpace (x := s₂.includeData.1) m₂.choice).sub := fun ξ hξ => by
    have hmul : (fun y => φ (y 1) • ξ y) ∈ (sourceSpace (x := s₁.includeData.1) m₁.choice).sub :=
      alongSet_smul_axis_const_ends m₁.choice (four_le_order s₁.includeData.1) le_rfl hφ
        (R := B) (cPos := 0) (cNeg := 0)
        (fun s hs => hsupp s (by rw [abs_of_nonneg (hB.trans hs)]; exact hs))
        (fun s hs => hsupp s (by rw [abs_of_nonpos (by linarith)]; linarith)) hξ
    exact alongSet_transfer_compact_supp m₁.choice m₂.choice (four_le_order s₁.includeData.1) le_rfl
      hB hBB' hu hmul fun y hy => by change φ (y 1) • ξ y = 0; rw [hsupp (y 1) hy, zero_smul]
  exact exists_clm_of_carrier_map (source_controlled m₁.choice) (source_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun ξ hξ h0 => sourceSpace_ae_zero_of_nrm_zero m₁.choice hξ h0) Llin hmem
    (fun ξ _ hae => hae.mono fun y hy => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hy, smul_zero])
    (fun f _ hf => hf.mono fun y hy => by
      have hc : Continuous (fun v : T.E => φ (y 1) • v) := continuous_const.smul continuous_id
      have h1 := hc.continuousAt.tendsto.comp hy
      rw [smul_zero] at h1
      exact h1)

/-- CLM builder for unshifted compactly-supported transfer (`|y 1| ≤ B < B'`) of target forms. -/
theorem exists_compact_clm_tgt {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p₁ q₁ k δ R₁} {s₂ : FloerStage T p₂ q₂ k δ R₂}
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (m₁ : FloerTargetModel s₁.includeData.1 Y₁) (m₂ : FloerTargetModel s₂.includeData.1 Y₂)
    {B B' : ℝ} (hB : 0 ≤ B) (hBB' : B < B')
    (hJ : ∀ s : ℝ, |s| < B' → s₂.path.J s = s₁.path.J s)
    (hu : ∀ y : PlaneCoord, |y 1| < B' → s₂.map.outward true y = s₁.map.outward true y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ s, B ≤ |s| → φ s = 0) :
    ∃ T_op : Y₁ →L[ℝ] Y₂, ∀ (w : Y₁) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.rel w η →
      m₂.rel (T_op w) (fun y => φ (y 1) • η y) := by
  let Llin : FloerForms s₁.includeData.1.raw →ₗ[ℝ] FloerForms s₂.includeData.1.raw :=
    { toFun := fun η y => φ (y 1) • η y
      map_add' := fun _ _ => by ext y v; exact smul_add _ _ _
      map_smul' := fun r _ => by ext y v; exact smul_comm _ _ _ }
  have hmem : ∀ η ∈ (targetSpace (x := s₁.includeData.1) m₁.choice).sub,
      Llin η ∈ (targetSpace (x := s₂.includeData.1) m₂.choice).sub := fun η hη => by
    obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := s₁.includeData.1)).1 hη
    refine (mem_targetCarrier_iff (x := s₂.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [hper] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, h1, hy]
    · filter_upwards [hanti] with y hy v
      by_cases hlt : |y 1| < B'
      · change φ (y 1) • η y (planeRot v) =
          -((s₂.path.J (y 1)).endo (s₂.map.outward true y) (φ (y 1) • η y v))
        rw [hJ (y 1) hlt, hu y hlt, _root_.map_smul, hy v, smul_neg]; rfl
      · have hge : B ≤ |y 1| := hBB'.le.trans (not_lt.1 hlt)
        change φ (y 1) • η y (planeRot v) =
          -((s₂.path.J (y 1)).endo (s₂.map.outward true y) (φ (y 1) • η y v))
        rw [hsupp (y 1) hge, zero_smul, zero_smul, map_zero, neg_zero]
    · have hmul : (fun y => φ (y 1) • η y (planeDir d)) ∈
          (alongCarrier (x := s₁.includeData.1) m₁.choice (k - 1) (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)).sub :=
        alongSet_smul_axis_const_ends m₁.choice (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _) hφ
          (R := B) (cPos := 0) (cNeg := 0)
          (fun s hs => hsupp s (by rw [abs_of_nonneg (hB.trans hs)]; exact hs))
          (fun s hs => hsupp s (by rw [abs_of_nonpos (by linarith)]; linarith)) (hcomp d)
      exact alongSet_transfer_compact_supp m₁.choice m₂.choice (four_le_pred_order s₁.includeData.1) (Nat.sub_le _ _)
        hB hBB' hu hmul fun y hy => by change (φ (y 1) • η y) (planeDir d) = 0; rw [hsupp (y 1) hy, zero_smul, ContinuousLinearMap.zero_apply]
  exact exists_clm_of_carrier_map (target_controlled m₁.choice) (target_controlled m₂.choice)
    m₁.isRealization m₂.isRealization
    (fun η hη h0 => targetSpace_ae_zero_of_nrm_zero m₁.choice hη h0) Llin hmem
    (fun η _ hae => hae.mono fun y hy => by simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, hy, smul_zero])
    (fun f _ hf => hf.mono fun y hy => by
      have hc : Continuous (fun L : PlaneCoord →L[ℝ] T.E => φ (y 1) • L) := continuous_const.smul continuous_id
      have h1 := hc.continuousAt.tendsto.comp hy
      rw [smul_zero] at h1
      exact h1)

end HalfLineShiftTransfer

theorem floerStep_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : floerStep s = 0 :=
  floerStep_zero_of_le hs

theorem floerStep_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : floerStep s = 1 :=
  floerStep_one_of_le hs

theorem floerStep_contDiff : ContDiff ℝ ∞ floerStep := by
  unfold floerStep
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

/-- Pullback of completeness along a continuous linear equivalence (avoids `UniformInducing`). -/
theorem completeSpace_of_cle {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hv : CauchySeq (fun n => e.symm (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hgpos : 0 < ‖(e.symm : F →L[ℝ] E)‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := hu (ε / (‖(e.symm : F →L[ℝ] E)‖ + 1)) (div_pos hε hgpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn : dist (u m) (u n) < ε / (‖(e.symm : F →L[ℝ] E)‖ + 1) := hN m hm n hn
    rw [dist_eq_norm, ← map_sub]
    calc ‖e.symm (u m - u n)‖
        ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖u m - u n‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖(e.symm : F →L[ℝ] E)‖ * dist (u m) (u n) := by rw [dist_eq_norm]
      _ ≤ (‖(e.symm : F →L[ℝ] E)‖ + 1) * dist (u m) (u n) := by nlinarith [dist_nonneg (x := u m) (y := u n)]
      _ < (‖(e.symm : F →L[ℝ] E)‖ + 1) * (ε / (‖(e.symm : F →L[ℝ] E)‖ + 1)) := mul_lt_mul_of_pos_left hmn hgpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hgpos)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨e x, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  have hspos : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := hx (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε hspos)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : dist (e.symm (u n)) x < ε / (‖(e : E →L[ℝ] F)‖ + 1) := hN n hn
  have hstep : dist (u n) (e x) ≤ ‖(e : E →L[ℝ] F)‖ * dist (e.symm (u n)) x := by
    have heq : u n - e x = e (e.symm (u n) - x) := by rw [map_sub, e.apply_symm_apply]
    rw [dist_eq_norm, dist_eq_norm, heq]
    exact e.toContinuousLinearMap.le_opNorm _
  calc dist (u n) (e x)
      ≤ ‖(e : E →L[ℝ] F)‖ * dist (e.symm (u n)) x := hstep
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * dist (e.symm (u n)) x := by nlinarith [dist_nonneg (x := e.symm (u n)) (y := x)]
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (ε / (‖(e : E →L[ℝ] F)‖ + 1)) := mul_lt_mul_of_pos_left hn' hspos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hspos)

instance instCompleteSpaceTrivWs {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (τ : FloerTrivialization x₀ U W Y) (x : U) : CompleteSpace (τ.Ws x) :=
  completeSpace_of_cle (τ.srcIso x)

instance instCompleteSpaceTrivYs {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (τ : FloerTrivialization x₀ U W Y) (x : U) : CompleteSpace (τ.Ys x) :=
  completeSpace_of_cle (τ.tgtIso x)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
