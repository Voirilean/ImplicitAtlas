import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Path
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-!
# Tube deformation cylinder maps `deformMap` and their `W^{k,2,δ}` regularity

Given a matching pair `(m₁, m₂)` and two tubes `A₁ A₂ : FloerTube q` around the intermediate orbit,
constructs a joint threshold `L₀` and, for every `L ≥ L₀`, a 1-parameter family of `FloerCylinderMap`s
`deformMap P L hL t` (`t ∈ unitInterval`) interpolating linearly in `A₁`-logarithm coordinates on
`|s| < 2` between the `A₁`-preglued map and the `A₂`-preglued map, while remaining constant and
equal to both endpoint preglued maps outside `|s| ≤ 1`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (isChartSobolev_of_tail floerTailBound_mono_N)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

section TubeOverlap

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Every `FloerTime` lifts to a real number in `[0, 1]`. -/
private theorem floerTime_lift_Icc (t : FloerTime) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : FloerTime) = t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨x - ↑⌊x⌋, ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    change -(x - ↑⌊x⌋) + x ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊x⌋, ?_⟩
    dsimp; rw [zsmul_eq_mul, mul_one]; linarith [Int.floor_add_fract x]

/-- For two tubes `A₁, A₂` around the same orbit `q` and any radius `ρ₁ > 0`, there is a uniform
radius `ρ₂' > 0` such that `A₂.exp t (closedBall 0 ρ₂')` lies inside `A₁.image t` with
`‖A₁.log t (A₂.exp t v)‖ ≤ ρ₁ / 2`. -/
theorem exists_tube_overlap_ball (A₁ A₂ : FloerTube q) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ ρ₂' : ℝ, 0 < ρ₂' ∧ ρ₂' ≤ ρ₂ / 2 ∧
      ∀ (t : FloerTime) (v : Fin A₂.n → ℝ), ‖v‖ ≤ ρ₂' →
        v ∈ A₂.dom t ∧ A₂.exp t v ∈ A₁.image t ∧ ‖A₁.log t (A₂.exp t v)‖ ≤ ρ₁ / 2 := by
  let S₁ : Set (ℝ × T.M) :=
    {z | z.2 ∈ A₁.image (z.1 : FloerTime) ∧ ‖A₁.log (z.1 : FloerTime) z.2‖ < ρ₁ / 2}
  have hS₁ : IsOpen S₁ :=
    A₁.smoothLog.continuousOn.norm.isOpen_inter_preimage A₁.openImage isOpen_Iio
  let f : ℝ × (Fin A₂.n → ℝ) → ℝ × T.M := fun z => (z.1, A₂.exp (z.1 : FloerTime) z.2)
  have hf_cont : ContinuousOn f {z | z.2 ∈ A₂.dom (z.1 : FloerTime)} :=
    continuousOn_fst.prod A₂.smoothExp.continuousOn
  let W : Set (ℝ × (Fin A₂.n → ℝ)) :=
    {z | z.2 ∈ A₂.dom (z.1 : FloerTime)} ∩ f ⁻¹' S₁
  have hW : IsOpen W := hf_cont.isOpen_inter_preimage A₂.openDom hS₁
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A₂.n → ℝ)} : Set (Fin A₂.n → ℝ)) ⊆ W := by
    rintro ⟨r, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨A₂.zero _, ?_, ?_⟩
    · change A₂.exp (r : FloerTime) 0 ∈ A₁.image (r : FloerTime)
      rw [A₂.center, ← A₁.center]
      exact (A₁.log_exp _ 0 (A₁.zero _)).1
    · change ‖A₁.log (r : FloerTime) (A₂.exp (r : FloerTime) 0)‖ < ρ₁ / 2
      rw [A₂.center, A₁.log_center, norm_zero]
      exact half_pos hρ₁
  obtain ⟨_, V₂, _, hV₂, hIcc, h0, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hV₂ 0 (h0 rfl)
  let ρ₂' : ℝ := min (r₁ / 2) (ρ₂ / 2)
  have hρ₂'_pos : 0 < ρ₂' := lt_min (half_pos hr₁) (half_pos hρ₂)
  refine ⟨ρ₂', hρ₂'_pos, min_le_right _ _, fun t v hv => ?_⟩
  obtain ⟨r, hr, rfl⟩ := floerTime_lift_Icc t
  have hv1 : v ∈ ball (0 : Fin A₂.n → ℝ) r₁ := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (half_lt_self hr₁)
  have hmem := hprod (Set.mk_mem_prod (hIcc hr) (hball₁ hv1))
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.le⟩

/-- Joint threshold data for deforming the `A₁`-preglued map into the `A₂`-preglued map. -/
structure TubeDeformThreshold (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A₁ A₂ : FloerTube q) where
  P₁ : PreglueThreshold m₁ m₂ A₁
  P₂ : PreglueThreshold m₁ m₂ A₂
  ρ₂' : ℝ
  hρ₂'_pos : 0 < ρ₂'
  hρ₂'_le : ρ₂' ≤ P₂.ρ / 2
  hoverlap : ∀ (t : FloerTime) (v : Fin A₂.n → ℝ), ‖v‖ ≤ ρ₂' →
    v ∈ A₂.dom t ∧ A₂.exp t v ∈ A₁.image t ∧ ‖A₁.log t (A₂.exp t v)‖ ≤ P₁.ρ / 2
  N₂' : ℝ
  hN₂'_nonneg : 0 ≤ N₂'
  h₁_small₂ : ∀ (t : FloerTime) (s : ℝ), N₂' ≤ s →
    m₁.stage.map.u (t, -s) ∈ A₂.image t ∧ ‖A₂.log t (m₁.stage.map.u (t, -s))‖ ≤ ρ₂'
  h₂_small₂ : ∀ (t : FloerTime) (s : ℝ), N₂' ≤ s →
    m₂.stage.map.u (t, s) ∈ A₂.image t ∧ ‖A₂.log t (m₂.stage.map.u (t, s))‖ ≤ ρ₂'

/-- Minimum neck length valid for both tubes and their overlap. -/
def TubeDeformThreshold.L₀ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) : ℝ :=
  max (max P.P₁.L₀ P.P₂.L₀) (P.N₂' + 3)

theorem TubeDeformThreshold.le_P₁ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) : P.P₁.L₀ ≤ L :=
  (le_max_left _ _).trans ((le_max_left _ _).trans hL)

theorem TubeDeformThreshold.le_P₂ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) : P.P₂.L₀ ≤ L :=
  (le_max_right _ _).trans ((le_max_left _ _).trans hL)

theorem exists_tubeDeformThreshold (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A₁ A₂ : FloerTube q) :
    Nonempty (TubeDeformThreshold m₁ m₂ A₁ A₂) := by
  obtain ⟨P₁⟩ := exists_preglueThreshold m₁ m₂ A₁
  obtain ⟨P₂⟩ := exists_preglueThreshold m₁ m₂ A₂
  obtain ⟨ρ₂', hρ₂'_pos, hρ₂'_le, hoverlap⟩ := exists_tube_overlap_ball A₁ A₂ P₁.hρ_pos P₂.hρ_pos
  obtain ⟨N₁, hN₁, h₁⟩ := exists_end_log_small m₁.stage.map false A₂ (mul_pos two_pos hρ₂'_pos)
  obtain ⟨N₂, hN₂, h₂⟩ := exists_end_log_small m₂.stage.map true A₂ (mul_pos two_pos hρ₂'_pos)
  let N₂' : ℝ := max N₁ N₂
  have hN₂'_nn : 0 ≤ N₂' := hN₁.trans (le_max_left _ _)
  have hhalf : 2 * ρ₂' / 2 = ρ₂' := by ring
  refine ⟨⟨P₁, P₂, ρ₂', hρ₂'_pos, hρ₂'_le, hoverlap, N₂', hN₂'_nn, ?_, ?_⟩⟩
  · intro t s hs
    have h := h₁ t s ((le_max_left N₁ N₂).trans hs)
    simpa only [Bool.false_eq_true, ↓reduceIte, hhalf] using h
  · intro t s hs
    have h := h₂ t s ((le_max_right N₁ N₂).trans hs)
    simpa only [↓reduceIte, hhalf] using h

end TubeOverlap

section DeformMap

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Tube logarithm vector of the preglued map in tube `A` on `|s| < 2`. -/
def preglueLogVec {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} (A : FloerTube q) (L : ℝ) (y : PlaneCoord) :
    Fin A.n → ℝ :=
  floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
  (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))

/-- On `|s| < 2`, the `A₂`-preglued logarithm has norm `≤ P.ρ₂'`, so `u₂L` lies in `A₁.image` with
`‖A₁.log u₂L‖ ≤ P.P₁.ρ / 2`. -/
theorem preglue₂_in_A₁ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    let v₂ := floerStep s • A₂.log t (m₁.stage.map.u (t, s - L)) +
      (1 - floerStep s) • A₂.log t (m₂.stage.map.u (t, s + L))
    ‖v₂‖ ≤ P.ρ₂' ∧
    (preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s) ∈ A₁.image t ∧
    ‖A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))‖ ≤ P.P₁.ρ / 2 := by
  have hLN : P.N₂' + 3 ≤ L := (le_max_right _ _).trans hL
  have hs_abs := abs_lt.1 hs
  have h1 : P.N₂' ≤ -(s - L) := by linarith
  have h2 : P.N₂' ≤ s + L := by linarith
  have hm1 := P.h₁_small₂ t (-(s - L)) h1
  rw [neg_neg] at hm1
  have hm2 := P.h₂_small₂ t (s + L) h2
  obtain ⟨h0, hle1⟩ := floerStep_mem_Icc s
  have h1sub : 0 ≤ 1 - floerStep s := by linarith
  set v₂ := floerStep s • A₂.log t (m₁.stage.map.u (t, s - L)) +
    (1 - floerStep s) • A₂.log t (m₂.stage.map.u (t, s + L))
  have hv₂_norm : ‖v₂‖ ≤ P.ρ₂' := calc
    ‖v₂‖ ≤ ‖floerStep s • A₂.log t (m₁.stage.map.u (t, s - L))‖ +
        ‖(1 - floerStep s) • A₂.log t (m₂.stage.map.u (t, s + L))‖ := norm_add_le _ _
    _ = floerStep s * ‖A₂.log t (m₁.stage.map.u (t, s - L))‖ +
        (1 - floerStep s) * ‖A₂.log t (m₂.stage.map.u (t, s + L))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1sub]
    _ ≤ floerStep s * P.ρ₂' + (1 - floerStep s) * P.ρ₂' :=
        add_le_add (mul_le_mul_of_nonneg_left hm1.2 h0) (mul_le_mul_of_nonneg_left hm2.2 h1sub)
    _ = P.ρ₂' := by ring
  have hov := P.hoverlap t v₂ hv₂_norm
  have heq : (preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s) = A₂.exp t v₂ :=
    preglueMapFun_eq_neck P.P₂ (P.le_P₂ hL) t hs
  refine ⟨hv₂_norm, ?_, ?_⟩
  · rw [heq]; exact hov.2.1
  · rw [heq]; exact hov.2.2

/-- On `|s| < 2`, the `A₁`-preglued map also lies in `A₁.image` with `‖A₁.log u₁L‖ ≤ P.P₁.ρ / 2`. -/
theorem preglue₁_in_A₁ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    (preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s) ∈ A₁.image t ∧
    ‖A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s))‖ ≤ P.P₁.ρ / 2 := by
  have hmem := preglue_neck_log_mem P.P₁ (P.le_P₁ hL) t hs
  have heq : (preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s) =
      A₁.exp t (floerStep s • A₁.log t (m₁.stage.map.u (t, s - L)) +
        (1 - floerStep s) • A₁.log t (m₂.stage.map.u (t, s + L))) :=
    preglueMapFun_eq_neck P.P₁ (P.le_P₁ hL) t hs
  have hdom := P.P₁.hρ_dom t _ (hmem.2.2.trans (by linarith [P.P₁.hρ_pos]))
  have hle := A₁.log_exp t _ hdom
  rw [heq, hle.2]
  exact ⟨hle.1, hmem.2.2⟩

/-- Linear interpolation in `A₁`-logarithm coordinates on `|y 1| < 2`. -/
def deformLogVec {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : P.L₀ ≤ L)
    (τ : unitInterval) (y : PlaneCoord) : Fin A₁.n → ℝ :=
  (1 - (τ : ℝ)) • A₁.log (y 0 : FloerTime) ((preglueMap P.P₁ L (P.le_P₁ hL)).outward true y) +
  (τ : ℝ) • A₁.log (y 0 : FloerTime) ((preglueMap P.P₂ L (P.le_P₂ hL)).outward true y)

theorem deformLogVec_norm_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (τ : unitInterval) (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    ‖(1 - (τ : ℝ)) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) +
      (τ : ℝ) • A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))‖ ≤ P.P₁.ρ / 2 := by
  have h1 := (preglue₁_in_A₁ P hL t hs).2
  have h2 := (preglue₂_in_A₁ P hL t hs).2.2
  have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
  have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
  calc ‖(1 - (τ : ℝ)) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) +
          (τ : ℝ) • A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))‖
      ≤ ‖(1 - (τ : ℝ)) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s))‖ +
        ‖(τ : ℝ) • A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))‖ := norm_add_le _ _
    _ = (1 - (τ : ℝ)) * ‖A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s))‖ +
        (τ : ℝ) * ‖A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ1, Real.norm_of_nonneg hτ0]
    _ ≤ (1 - (τ : ℝ)) * (P.P₁.ρ / 2) + (τ : ℝ) * (P.P₁.ρ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hτ1) (mul_le_mul_of_nonneg_left h2 hτ0)
    _ = P.P₁.ρ / 2 := by ring

/-- Outside `|s| ≤ 1`, the two preglued maps agree identically. -/
theorem preglueMap_agree_outside {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : 1 ≤ |s|) :
    (preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s) = (preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s) := by
  rcases le_abs.1 hs with hpos | hneg
  · rw [preglueMap_pos P.P₁ (P.le_P₁ hL) t s hpos, preglueMap_pos P.P₂ (P.le_P₂ hL) t s hpos]
  · have hneg' : s ≤ -1 := by linarith
    rw [preglueMap_neg P.P₁ (P.le_P₁ hL) t s hneg', preglueMap_neg P.P₂ (P.le_P₂ hL) t s hneg']

/-- Pointwise formula for the tube-deforming cylinder map. -/
def deformMapFun {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : P.L₀ ≤ L)
    (τ : unitInterval) (z : FloerTime × ℝ) : T.M :=
  if 1 ≤ |z.2| then (preglueMap P.P₁ L (P.le_P₁ hL)).u z
  else A₁.exp z.1
    ((1 - (τ : ℝ)) • A₁.log z.1 ((preglueMap P.P₁ L (P.le_P₁ hL)).u z) +
      (τ : ℝ) • A₁.log z.1 ((preglueMap P.P₂ L (P.le_P₂ hL)).u z))

/-- On the entire open strip `|s| < 2`, `deformMapFun` agrees with the `A₁`-interpolation. -/
theorem deformMapFun_eq_neck {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (τ : unitInterval) (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    deformMapFun P L hL τ (t, s) =
      A₁.exp t ((1 - (τ : ℝ)) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) +
        (τ : ℝ) • A₁.log t ((preglueMap P.P₂ L (P.le_P₂ hL)).u (t, s))) := by
  unfold deformMapFun
  split_ifs with h1
  · rw [← preglueMap_agree_outside P hL t h1]
    have hcomb : (1 - (τ : ℝ)) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) +
        (τ : ℝ) • A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) =
        A₁.log t ((preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s)) := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hcomb, (A₁.exp_log t _ (preglue₁_in_A₁ P hL t hs).1).2]
  · rfl

theorem continuous_deformMapFun_joint {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) :
    Continuous (fun z : unitInterval × (FloerTime × ℝ) => deformMapFun P L hL z.1 z.2) := by
  have hq : Topology.IsQuotientMap
      (fun p : unitInterval × (ℝ × ℝ) => (p.1, ((p.2.1 : FloerTime), p.2.2))) := by
    have h1 : IsOpenQuotientMap (id : unitInterval → unitInterval) :=
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    have h2 : IsOpenQuotientMap (id : ℝ → ℝ) :=
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    exact (h1.prodMap (QuotientAddGroup.isOpenQuotientMap_mk.prodMap h2)).isQuotientMap
  rw [hq.continuous_iff]
  change Continuous (fun p : unitInterval × (ℝ × ℝ) =>
    deformMapFun P L hL p.1 ((p.2.1 : FloerTime), p.2.2))
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, r₀, s₀⟩
  by_cases h1 : 1 < |s₀|
  · have hopen : IsOpen {p : unitInterval × (ℝ × ℝ) | 1 < |p.2.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp continuous_snd))
    have hev : (fun p : unitInterval × (ℝ × ℝ) =>
        deformMapFun P L hL p.1 ((p.2.1 : FloerTime), p.2.2)) =ᶠ[𝓝 (τ₀, r₀, s₀)]
        fun p => (preglueMap P.P₁ L (P.le_P₁ hL)).u ((p.2.1 : FloerTime), p.2.2) := by
      filter_upwards [hopen.mem_nhds h1] with p hp
      simp only [deformMapFun, if_pos (le_of_lt hp)]
    rw [continuousAt_congr hev]
    exact ((preglueMap P.P₁ L (P.le_P₁ hL)).u.continuous.comp
      ((QuotientAddGroup.continuous_mk.comp (continuous_fst.comp continuous_snd)).prod_mk
        (continuous_snd.comp continuous_snd))).continuousAt
  · have hmid : |s₀| < 2 := lt_of_le_of_lt (not_lt.1 h1) (by norm_num)
    let U : Set (unitInterval × (ℝ × ℝ)) := {p | |p.2.2| < 2}
    have hU : IsOpen U :=
      isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
    let g : unitInterval × (ℝ × ℝ) → Fin A₁.n → ℝ := fun p =>
      (1 - (p.1 : ℝ)) • A₁.log (p.2.1 : FloerTime)
          ((preglueMap P.P₁ L (P.le_P₁ hL)).u ((p.2.1 : FloerTime), p.2.2)) +
        (p.1 : ℝ) • A₁.log (p.2.1 : FloerTime)
          ((preglueMap P.P₂ L (P.le_P₂ hL)).u ((p.2.1 : FloerTime), p.2.2))
    have hev : (fun p : unitInterval × (ℝ × ℝ) =>
        deformMapFun P L hL p.1 ((p.2.1 : FloerTime), p.2.2)) =ᶠ[𝓝 (τ₀, r₀, s₀)]
        fun p => A₁.exp (p.2.1 : FloerTime) (g p) := by
      filter_upwards [hU.mem_nhds hmid] with p hp
      exact deformMapFun_eq_neck P hL p.1 (p.2.1 : FloerTime) hp
    rw [continuousAt_congr hev]
    have hlog1 : ContinuousOn (fun p : unitInterval × (ℝ × ℝ) =>
        A₁.log (p.2.1 : FloerTime)
          ((preglueMap P.P₁ L (P.le_P₁ hL)).u ((p.2.1 : FloerTime), p.2.2))) U :=
      A₁.smoothLog.continuousOn.comp
        ((continuous_fst.comp continuous_snd).prod_mk
          ((preglueMap P.P₁ L (P.le_P₁ hL)).u.continuous.comp
            ((QuotientAddGroup.continuous_mk.comp (continuous_fst.comp continuous_snd)).prod_mk
              (continuous_snd.comp continuous_snd)))).continuousOn
        fun p hp => (preglue₁_in_A₁ P hL (p.2.1 : FloerTime) hp).1
    have hlog2 : ContinuousOn (fun p : unitInterval × (ℝ × ℝ) =>
        A₁.log (p.2.1 : FloerTime)
          ((preglueMap P.P₂ L (P.le_P₂ hL)).u ((p.2.1 : FloerTime), p.2.2))) U :=
      A₁.smoothLog.continuousOn.comp
        ((continuous_fst.comp continuous_snd).prod_mk
          ((preglueMap P.P₂ L (P.le_P₂ hL)).u.continuous.comp
            ((QuotientAddGroup.continuous_mk.comp (continuous_fst.comp continuous_snd)).prod_mk
              (continuous_snd.comp continuous_snd)))).continuousOn
        fun p hp => (preglue₂_in_A₁ P hL (p.2.1 : FloerTime) hp).2.1
    have hτ : Continuous (fun p : unitInterval × (ℝ × ℝ) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hg_cont : ContinuousOn g U :=
      ((continuous_const.sub hτ).continuousOn.smul hlog1).add (hτ.continuousOn.smul hlog2)
    have hdom : ∀ p ∈ U, g p ∈ A₁.dom (p.2.1 : FloerTime) := fun p hp =>
      P.P₁.hρ_dom _ _ ((deformLogVec_norm_le P hL p.1 (p.2.1 : FloerTime) hp).trans
        (by linarith [P.P₁.hρ_pos]))
    have hexp : ContinuousOn (fun p : unitInterval × (ℝ × ℝ) => A₁.exp (p.2.1 : FloerTime) (g p)) U :=
      A₁.smoothExp.continuousOn.comp
        ((continuous_fst.comp continuous_snd).continuousOn.prod hg_cont) hdom
    exact hexp.continuousAt (hU.mem_nhds hmid)

/-- The tube-deforming cylinder map `deformMap P L hL τ : FloerCylinderMap T p r`. -/
def deformMap {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : P.L₀ ≤ L)
    (τ : unitInterval) : FloerCylinderMap T p r where
  u := ⟨deformMapFun P L hL τ,
    (continuous_deformMapFun_joint P hL).comp (continuous_const.prod_mk continuous_id)⟩
  negative := by
    intro W hW hWdiag
    filter_upwards [(preglueMap P.P₁ L (P.le_P₁ hL)).negative W hW hWdiag,
      eventually_le_atBot (-1 : ℝ)] with s hs hs1 t
    have habs : 1 ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
    simpa only [ContinuousMap.coe_mk, deformMapFun, if_pos habs] using hs t
  positive := by
    intro W hW hWdiag
    filter_upwards [(preglueMap P.P₁ L (P.le_P₁ hL)).positive W hW hWdiag,
      eventually_ge_atTop (1 : ℝ)] with s hs hs1 t
    have habs : 1 ≤ |s| := by rw [abs_of_nonneg (by linarith)]; linarith
    simpa only [ContinuousMap.coe_mk, deformMapFun, if_pos habs] using hs t

theorem deformMap_outside {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    (τ : unitInterval) (t : FloerTime) {s : ℝ} (hs : 1 ≤ |s|) :
    (deformMap P L hL τ).u (t, s) = (preglueMap P.P₁ L (P.le_P₁ hL)).u (t, s) := by
  simp only [deformMap, ContinuousMap.coe_mk, deformMapFun, if_pos hs]

theorem deformMap_zero {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) :
    deformMap P L hL 0 = preglueMap P.P₁ L (P.le_P₁ hL) := by
  have hu : (deformMap P L hL 0).u = (preglueMap P.P₁ L (P.le_P₁ hL)).u := by
    ext ⟨t, s⟩
    by_cases h1 : 1 ≤ |s|
    · exact deformMap_outside P hL 0 t h1
    · have h2 : |s| < 2 := lt_trans (not_le.1 h1) (by norm_num)
      change deformMapFun P L hL 0 (t, s) = _
      rw [deformMapFun_eq_neck P hL 0 t h2]
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact (A₁.exp_log t _ (preglue₁_in_A₁ P hL t h2).1).2
  cases hm1 : deformMap P L hL 0
  cases hm2 : preglueMap P.P₁ L (P.le_P₁ hL)
  rw [hm1, hm2] at hu
  simp only at hu
  cases hu
  rfl

theorem deformMap_one {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) :
    deformMap P L hL 1 = preglueMap P.P₂ L (P.le_P₂ hL) := by
  have hu : (deformMap P L hL 1).u = (preglueMap P.P₂ L (P.le_P₂ hL)).u := by
    ext ⟨t, s⟩
    by_cases h1 : 1 ≤ |s|
    · rw [deformMap_outside P hL 1 t h1, preglueMap_agree_outside P hL t h1]
    · have h2 : |s| < 2 := lt_trans (not_le.1 h1) (by norm_num)
      change deformMapFun P L hL 1 (t, s) = _
      rw [deformMapFun_eq_neck P hL 1 t h2]
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact (A₁.exp_log t _ (preglue₂_in_A₁ P hL t h2).2.1).2
  cases hm1 : deformMap P L hL 1
  cases hm2 : preglueMap P.P₂ L (P.le_P₂ hL)
  rw [hm1, hm2] at hu
  simp only at hu
  cases hu
  rfl

theorem continuous_deformMap_outward_joint {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) :
    Continuous (fun p : unitInterval × PlaneCoord => (deformMap P L hL p.1).outward true p.2) :=
  (continuous_deformMapFun_joint P hL).comp
    (continuous_fst.prod_mk
      ((QuotientAddGroup.continuous_mk.comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd)).prod_mk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd)))

/-! ### Sobolev regularity of `preglueLogVec`, `deformLogVec`, and `deformMap` -/

/-- Addition of two `W^{k,2}` functions on an open set `U` is `W^{k,2}`. -/
theorem isChartSobolev_add_2 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun ab y => F ab y + G ab y, fun ab hab =>
    ⟨Topo.word_add hU _ _ _ _ _ (hF ab hab).1 (hG ab hab).1, (hF ab hab).2.add (hG ab hab).2⟩⟩

/-- For any pregluing threshold `Q`, `preglueLogVec A L` is `W^{k,2}` on any bounded open set `U₀`
whose closure lies in `{y | |y 1| < 2}`. -/
theorem isChartSobolevVec_preglueLogVec {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (Q : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : Q.L₀ ≤ L)
    {U₀ : Set PlaneCoord} (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀))
    (hU₀sub : closure U₀ ⊆ {y : PlaneCoord | |y 1| < 2}) :
    IsChartSobolevVec U₀ k 2 (preglueLogVec (m₁ := m₁) (m₂ := m₂) A L) := by
  have hδ0 : 0 ≤ δ := m₁.stage.small.2.1.le
  have hLN : Q.N + 3 ≤ L := (le_max_right _ _).trans hL
  have hsob_log1 : IsChartSobolevVec U₀ k 2
      (fun y => A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))) := by
    let sh₁ : PlaneCoord := !₂[0, -L]
    let U₁ : Set PlaneCoord := reflectIso '' (Homeomorph.addRight sh₁ '' U₀)
    have hU₁_open : IsOpen U₁ :=
      reflectIso.toHomeomorph.isOpenMap _ ((Homeomorph.addRight sh₁).isOpenMap _ hU₀)
    have hcl1 : closure U₁ = reflectIso '' (Homeomorph.addRight sh₁ '' closure U₀) := by
      change closure (reflectIso.toHomeomorph '' (Homeomorph.addRight sh₁ '' U₀)) = _
      rw [← reflectIso.toHomeomorph.image_closure, ← (Homeomorph.addRight sh₁).image_closure]
      rfl
    have hU₁_comp : IsCompact (closure U₁) := by
      rw [hcl1]
      exact (hU₀c.image (Homeomorph.addRight sh₁).continuous).image reflectIso.continuous
    have hU₁_sub : closure U₁ ⊆ endStrip Q.N := by
      rw [hcl1]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyO : |y 1| < 2 := hU₀sub hy
      have hy1 : (reflectIso (y + sh₁)) 1 = -(y 1 - L) := by
        simp [reflectIso, FloerBridge.reflIso, Tube.refl1, sh₁]; ring
      change Q.N < (reflectIso (y + sh₁)) 1
      rw [hy1]; linarith [(abs_lt.1 hyO).2]
    intro j
    have htail1 : IsChartSobolev U₁ k 2 (fun z => m₁.stage.map.logAt false A z j) :=
      isChartSobolev_of_tail hδ0 Q.hN_nonneg Q.h₁_onEnd.2 hU₁_open hU₁_comp hU₁_sub j
    have h1' := isChartSobolev_comp_add_right (U := U₀) (v := sh₁)
      (isChartSobolev_comp_reflect ((Homeomorph.addRight sh₁).isOpenMap _ hU₀) htail1)
    obtain ⟨G, hG⟩ := h1'
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards with y
    show A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) j =
      m₁.stage.map.logAt false A (reflectIso (y + sh₁)) j
    have h0 : (reflectIso (y + sh₁)) 0 = y 0 := by
      simp [reflectIso, FloerBridge.reflIso, Tube.refl1, sh₁]
    have h1'' : (reflectIso (y + sh₁)) 1 = -(y 1 - L) := by
      simp [reflectIso, FloerBridge.reflIso, Tube.refl1, sh₁]; ring
    simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte,
      h0, h1'', neg_neg]
  have hsob_log2 : IsChartSobolevVec U₀ k 2
      (fun y => A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) := by
    let sh₂ : PlaneCoord := !₂[0, L]
    let U₂ : Set PlaneCoord := Homeomorph.addRight sh₂ '' U₀
    have hU₂_open : IsOpen U₂ := (Homeomorph.addRight sh₂).isOpenMap _ hU₀
    have hU₂_comp : IsCompact (closure U₂) := by
      rw [← (Homeomorph.addRight sh₂).image_closure]
      exact hU₀c.image (Homeomorph.addRight sh₂).continuous
    have hU₂_sub : closure U₂ ⊆ endStrip Q.N := by
      rw [← (Homeomorph.addRight sh₂).image_closure]
      rintro _ ⟨y, hy, rfl⟩
      have hyO : |y 1| < 2 := hU₀sub hy
      have hy1 : (y + sh₂) 1 = y 1 + L := by simp [sh₂]
      change Q.N < (y + sh₂) 1
      rw [hy1]; linarith [(abs_lt.1 hyO).1]
    intro j
    have htail2 : IsChartSobolev U₂ k 2 (fun z => m₂.stage.map.logAt true A z j) :=
      isChartSobolev_of_tail hδ0 Q.hN_nonneg Q.h₂_onEnd.2 hU₂_open hU₂_comp hU₂_sub j
    have h2' := isChartSobolev_comp_add_right (U := U₀) (v := sh₂) htail2
    obtain ⟨G, hG⟩ := h2'
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards with y
    show A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L)) j =
      m₂.stage.map.logAt true A (y + sh₂) j
    have h0 : (y + sh₂) 0 = y 0 := by simp [sh₂]
    have h1'' : (y + sh₂) 1 = y 1 + L := by simp [sh₂]
    simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, ↓reduceIte, h0, h1'']
  have hstep_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => floerStep (y 1)) :=
    contDiff_floerStep.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hsob_t1 := isChartSobolevVec_smul_smooth hU₀ hU₀c hstep_cd hsob_log1
  have hsob_t2 := isChartSobolevVec_smul_smooth hU₀ hU₀c
    ((contDiff_const (c := (1 : ℝ))).sub hstep_cd) hsob_log2
  intro j
  exact isChartSobolev_add_2 hU₀ (hsob_t1 j) (hsob_t2 j)

/-- Both `A₁.log ∘ u₁L` and `A₁.log ∘ u₂L` are `W^{k,2}` on any ball `B₀` compactly contained in an
open `U₀` with `closure U₀ ⊆ {y | |y 1| < 2}`. -/
theorem isChartSobolevVec_endpoint_logs {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L)
    {U₀ B₀ : Set PlaneCoord} (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀))
    (hB₀ : IsOpen B₀) (hBU : IsChartRelCompact B₀ U₀)
    (hU₀sub : closure U₀ ⊆ {y : PlaneCoord | |y 1| < 2}) :
    IsChartSobolevVec B₀ k 2
        (fun y => A₁.log (y 0 : FloerTime) ((preglueMap P.P₁ L (P.le_P₁ hL)).outward true y)) ∧
    IsChartSobolevVec B₀ k 2
        (fun y => A₁.log (y 0 : FloerTime) ((preglueMap P.P₂ L (P.le_P₂ hL)).outward true y)) := by
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  have hB₀sub : closure B₀ ⊆ {y : PlaneCoord | |y 1| < 2} :=
    (hBU.2.trans subset_closure).trans hU₀sub
  constructor
  · have hv₁ := isChartSobolevVec_preglueLogVec P.P₁ (P.le_P₁ hL) hB₀ hBU.1 hB₀sub
    intro j
    obtain ⟨G, hG⟩ := hv₁ j
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem hB₀.measurableSet] with y hy
    have hy2 : |y 1| < 2 := hB₀sub (subset_closure hy)
    have heq : (preglueMap P.P₁ L (P.le_P₁ hL)).outward true y =
        A₁.exp (y 0 : FloerTime) (preglueLogVec (m₁ := m₁) (m₂ := m₂) A₁ L y) :=
      preglueMapFun_eq_neck P.P₁ (P.le_P₁ hL) (y 0 : FloerTime) hy2
    have hdom := P.P₁.hρ_dom (y 0 : FloerTime) (preglueLogVec (m₁ := m₁) (m₂ := m₂) A₁ L y)
      ((preglue_neck_log_mem P.P₁ (P.le_P₁ hL) (y 0 : FloerTime) hy2).2.2.trans
        (by linarith [P.P₁.hρ_pos]))
    change A₁.log (y 0 : FloerTime) ((preglueMap P.P₁ L (P.le_P₁ hL)).outward true y) j =
      preglueLogVec (m₁ := m₁) (m₂ := m₂) A₁ L y j
    rw [heq, (A₁.log_exp _ _ hdom).2]
  · letI := T.σ.manifold
    letI := T.σ.finite
    let W₁₂ : Set (ℝ × (Fin A₂.n → ℝ)) :=
      {z | z.2 ∈ A₂.dom (z.1 : FloerTime) ∧ A₂.exp (z.1 : FloerTime) z.2 ∈ A₁.image (z.1 : FloerTime)}
    have hW₁₂ : IsOpen W₁₂ :=
      (continuousOn_fst.prod A₂.smoothExp.continuousOn).isOpen_inter_preimage A₂.openDom A₁.openImage
    let Ψ : ℝ × (Fin A₂.n → ℝ) → Fin A₁.n → ℝ :=
      fun z => A₁.log (z.1 : FloerTime) (A₂.exp (z.1 : FloerTime) z.2)
    have hΨ : ContDiffOn ℝ ∞ Ψ W₁₂ := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × (Fin A₂.n → ℝ) => (z.1, A₂.exp (z.1 : FloerTime) z.2)) W₁₂ :=
        (contMDiff_fst.contMDiffOn).prod_mk (A₂.smoothExp.mono fun _ hz => hz.1)
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) 𝓘(ℝ, Fin A₁.n → ℝ) ∞ Ψ W₁₂ :=
        A₁.smoothLog.comp h1 fun _ hz => hz.2
      have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
      simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3
    let v₂ := preglueLogVec (m₁ := m₁) (m₂ := m₂) A₂ L
    have hv₂_sob : IsChartSobolevVec U₀ k 2 v₂ :=
      isChartSobolevVec_preglueLogVec P.P₂ (P.le_P₂ hL) hU₀ hU₀c hU₀sub
    let O : Set PlaneCoord := {y : PlaneCoord | |y 1| < 2}
    have hv₂_cont : ContinuousOn (fun y : PlaneCoord => (y 0, v₂ y)) O := by
      have hlog1 : ContinuousOn
          (fun y : PlaneCoord => A₂.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))) O :=
        A₂.smoothLog.continuousOn.comp
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
            (m₁.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
                ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const)))).continuousOn
          fun y hy => (preglue_neck_log_mem P.P₂ (P.le_P₂ hL) (y 0 : FloerTime) hy).1
      have hlog2 : ContinuousOn
          (fun y : PlaneCoord => A₂.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) O :=
        A₂.smoothLog.continuousOn.comp
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
            (m₂.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
                ((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const)))).continuousOn
          fun y hy => (preglue_neck_log_mem P.P₂ (P.le_P₂ hL) (y 0 : FloerTime) hy).2.1
      have hstep : Continuous (fun y : PlaneCoord => floerStep (y 1)) :=
        contDiff_floerStep.continuous.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod
        ((hstep.continuousOn.smul hlog1).add ((continuous_const.sub hstep).continuousOn.smul hlog2))
    have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, v₂ y)) '' closure U₀) :=
      hU₀c.image_of_continuousOn (hv₂_cont.mono hU₀sub)
    have hKW : (fun y : PlaneCoord => (y 0, v₂ y)) '' closure U₀ ⊆ W₁₂ := by
      rintro _ ⟨y, hy, rfl⟩
      have hy2 : |y 1| < 2 := hU₀sub hy
      have hov := P.hoverlap (y 0 : FloerTime) (v₂ y) (preglue₂_in_A₁ P hL (y 0 : FloerTime) hy2).1
      exact ⟨hov.1, hov.2.1⟩
    have hRne : (∑ j, chartSobolevENorm U₀ k 2 (fun y => v₂ y j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ =>
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU₀ (hv₂_sob j)
    obtain ⟨_, _, hcomp⟩ := Tube.Comp.compositionGeneralBound
      A₂.n A₁.n k hk4 U₀ B₀ hU₀ hB₀ hBU W₁₂ _ hW₁₂ hK_comp hKW Ψ hΨ _ hRne
    have hres := (hcomp v₂
      (continuous_snd.comp_continuousOn (hv₂_cont.mono (subset_closure.trans hU₀sub)))
      (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
    intro j
    obtain ⟨G, hG⟩ := hres j
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem hB₀.measurableSet] with y hy
    have hy2 : |y 1| < 2 := hB₀sub (subset_closure hy)
    have heq : (preglueMap P.P₂ L (P.le_P₂ hL)).outward true y = A₂.exp (y 0 : FloerTime) (v₂ y) :=
      preglueMapFun_eq_neck P.P₂ (P.le_P₂ hL) (y 0 : FloerTime) hy2
    change A₁.log (y 0 : FloerTime) ((preglueMap P.P₂ L (P.le_P₂ hL)).outward true y) j = Ψ (y 0, v₂ y) j
    rw [heq]

/-- For every `τ ∈ unitInterval`, `deformMap P L hL τ` is `W^{k,2,δ}`. -/
theorem deformMap_weighted {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : P.L₀ ≤ L) (τ : unitInterval) :
    (deformMap P L hL τ).weighted k δ := by
  let uτ := deformMap P L hL τ
  let u₁L := preglueMap P.P₁ L (P.le_P₁ hL)
  have hu₁L_w : u₁L.weighted k δ := preglueMap_weighted P.P₁ (P.le_P₁ hL)
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  constructor
  · -- 1. `localW k`
    intro x V hV hVc hpatch n e i
    refine isChartSobolev_of_compact_local hV hVc fun y₀ hy₀ => ?_
    by_cases h1 : 1 < |y₀ 1|
    · -- Outside `|y 1| ≤ 1`: agrees identically with `u₁L`
      have hopen1 : IsOpen {y : PlaneCoord | 1 < |y 1|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
      have hopen2 : IsOpen (uτ.outward true ⁻¹' (extChartAt T.I x).source) :=
        (isOpen_extChartAt_source x).preimage (Tube.outward_cont uτ true)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) y₀ ⟨h1, hpatch hy₀⟩
      let ρ₀ : ℝ := r₁ / 2
      have hρ₀ : 0 < ρ₀ := by positivity
      let B : Set PlaneCoord := ball y₀ ρ₀
      have hclB : closure B ⊆ {y : PlaneCoord | 1 < |y 1|} ∩
          (uτ.outward true ⁻¹' (extChartAt T.I x).source) := fun y hy => by
        rw [closure_ball y₀ hρ₀.ne'] at hy
        exact hball₁ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by dsimp [ρ₀]; linarith)))
      have hin₁ : u₁L.inPatch x B := fun y hy => by
        have h1y : 1 < |y 1| := (hclB hy).1
        have hsrc : uτ.outward true y ∈ (extChartAt T.I x).source := (hclB hy).2
        have heq : uτ.outward true y = u₁L.outward true y :=
          deformMap_outside P hL τ (y 0 : FloerTime) h1y.le
        rwa [← heq]
      have hsob₁ := hu₁L_w.1 x B isOpen_ball
        (by rw [closure_ball y₀ hρ₀.ne']; exact isCompact_closedBall _ _) hin₁ n e i
      refine ⟨B, isOpen_ball, mem_ball_self hρ₀, ?_⟩
      obtain ⟨G, hG⟩ := hsob₁
      refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have h1y : 1 < |y 1| := (hclB (subset_closure hy)).1
      show uτ.coord x e y i = u₁L.coord x e y i
      simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
      rw [deformMap_outside P hL τ _ h1y.le]
    · -- Neck region `|y₀ 1| ≤ 1`: compose smooth `e ∘ extChartAt x ∘ A₁.exp` with `deformLogVec`
      letI := T.σ.manifold
      letI := T.σ.finite
      have hmid : |y₀ 1| < 2 := lt_of_le_of_lt (not_lt.1 h1) (by norm_num)
      let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
        {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
      have hW : IsOpen W :=
        A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
      let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
        fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
      have hΦ : ContDiffOn ℝ ∞ Φ W := by
        have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
          A₁.smoothExp.mono fun _ hz => hz.1
        have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
          (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
            (fun _ hz => by simpa [extChartAt_source] using hz.2)
        exact e.contDiff.comp_contDiffOn (by
          have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
          simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
      let v := deformLogVec P L hL τ
      let O : Set PlaneCoord := {y : PlaneCoord | |y 1| < 2}
      have hO : IsOpen O := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const
      have hv_cont : ContinuousOn (fun y : PlaneCoord => (y 0, v y)) O := by
        have hlog1 : ContinuousOn
            (fun y : PlaneCoord => A₁.log (y 0 : FloerTime) (u₁L.outward true y)) O :=
          A₁.smoothLog.continuousOn.comp
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk (Tube.outward_cont u₁L true)).continuousOn
            fun y hy => (preglue₁_in_A₁ P hL (y 0 : FloerTime) hy).1
        have hlog2 : ContinuousOn
            (fun y : PlaneCoord => A₁.log (y 0 : FloerTime)
              ((preglueMap P.P₂ L (P.le_P₂ hL)).outward true y)) O :=
          A₁.smoothLog.continuousOn.comp
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
              (Tube.outward_cont (preglueMap P.P₂ L (P.le_P₂ hL)) true)).continuousOn
            fun y hy => (preglue₂_in_A₁ P hL (y 0 : FloerTime) hy).2.1
        exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod
          ((continuousOn_const.smul hlog1).add (continuousOn_const.smul hlog2))
      have hy₀W : (y₀ 0, v y₀) ∈ W := by
        refine ⟨P.P₁.hρ_dom _ _ ((deformLogVec_norm_le P hL τ (y₀ 0 : FloerTime) hmid).trans
          (by linarith [P.P₁.hρ_pos])), ?_⟩
        have heq : A₁.exp (y₀ 0 : FloerTime) (v y₀) = uτ.outward true y₀ :=
          (deformMapFun_eq_neck P hL τ (y₀ 0 : FloerTime) hmid).symm
        rw [heq]
        exact hpatch hy₀
      have hpreW : IsOpen (O ∩ (fun y : PlaneCoord => (y 0, v y)) ⁻¹' W) :=
        hv_cont.isOpen_inter_preimage hO hW
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hpreW y₀ ⟨hmid, hy₀W⟩
      let U₁ : Set PlaneCoord := ball y₀ (3 * r₁ / 4)
      let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
      let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
      have hclU₁ : closure U₁ ⊆ O ∩ (fun y : PlaneCoord => (y 0, v y)) ⁻¹' W := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
      have hclU₀ : closure U₀ ⊆ O ∩ (fun y : PlaneCoord => (y 0, v y)) ⁻¹' W := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
      have hU₁c : IsCompact (closure U₁) := by
        rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
      have hU₀c : IsCompact (closure U₀) := by
        rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
      have hU₀U₁ : IsChartRelCompact U₀ U₁ :=
        ⟨hU₀c, fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      obtain ⟨hlog1_sob, hlog2_sob⟩ := isChartSobolevVec_endpoint_logs P hL
        isOpen_ball hU₁c isOpen_ball hU₀U₁ (fun y hy => (hclU₁ hy).1)
      have hv_sob : ∀ j, IsChartSobolev U₀ k 2 (fun y => v y j) := fun j =>
        isChartSobolev_add_2 isOpen_ball
          (isChartSobolevVec_smul_smooth isOpen_ball hU₀c contDiff_const hlog1_sob j)
          (isChartSobolevVec_smul_smooth isOpen_ball hU₀c contDiff_const hlog2_sob j)
      have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, v y)) '' closure U₀) :=
        hU₀c.image_of_continuousOn (hv_cont.mono fun y hy => (hclU₀ hy).1)
      have hKW : (fun y : PlaneCoord => (y 0, v y)) '' closure U₀ ⊆ W := by
        rintro _ ⟨y, hy, rfl⟩; exact (hclU₀ hy).2
      have hRne : (∑ j, chartSobolevENorm U₀ k 2 (fun y => v y j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun j _ =>
          FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hv_sob j)
      have hBU : IsChartRelCompact B₀ U₀ :=
        ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _,
          fun y hy => by
            rw [closure_ball y₀ (by positivity)] at hy
            exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      obtain ⟨_, _, hcomp⟩ := Tube.Comp.compositionGeneralBound
        A₁.n n k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp hKW Φ hΦ _ hRne
      have hres := (hcomp v
        (continuous_snd.comp_continuousOn (hv_cont.mono fun y hy => (hclU₀ (subset_closure hy)).1))
        (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
      refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), ?_⟩
      obtain ⟨G, hG⟩ := hres i
      refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyO : |y 1| < 2 := (hclU₀ (subset_closure (hBU.2 (subset_closure hy)))).1
      show uτ.coord x e y i = Φ (y 0, v y) i
      simp only [FloerCylinderMap.coord, Φ]
      have heq : uτ.outward true y = A₁.exp (y 0 : FloerTime) (v y) :=
        deformMapFun_eq_neck P hL τ (y 0 : FloerTime) hyO
      rw [heq]
  · -- 2. Weighted tails on both ends: agrees identically with `u₁L` for `y 1 ≥ max N 1`
    intro b
    obtain ⟨B, N, hN0, hon⟩ := hu₁L_w.2 b
    let M : ℝ := max N 1
    refine ⟨B, M, hN0.trans (le_max_left _ _), ?_, ?_⟩
    · intro y hy
      have hy1 : 1 ≤ |if b then y 1 else -(y 1)| := by
        have h1 : 1 ≤ y 1 := (le_max_right N 1).trans hy
        cases b <;> simp [abs_of_nonneg (by linarith : 0 ≤ y 1), h1]
      have heq : uτ.outward b y = u₁L.outward b y :=
        deformMap_outside P hL τ (y 0 : FloerTime) hy1
      change uτ.outward b y ∈ B.image (y 0 : FloerTime)
      rw [heq]
      exact hon.1 y ((le_max_left N 1).trans hy)
    · obtain ⟨G, hG, hlt⟩ := floerTailBound_mono_N (le_max_left N 1) hon.2
      refine ⟨G, fun j ab hab => ⟨?_, (hG j ab hab).2.1, (hG j ab hab).2.2⟩, hlt⟩
      refine (chartWeakDerivWord_congr _ _ ?_ _).2 (hG j ab hab).1
      filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
      have hy1 : 1 ≤ |if b then y 1 else -(y 1)| := by
        have h1 : 1 ≤ y 1 := (le_max_right N 1).trans (show M < y 1 from hy).le
        cases b <;> simp [abs_of_nonneg (by linarith : 0 ≤ y 1), h1]
      show uτ.logAt b B y j = u₁L.logAt b B y j
      simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward]
      rw [deformMap_outside P hL τ (y 0 : FloerTime) hy1]

/-- Package `(gluedPath, deformMap)` as a `FloerStage` at the common radius `Nat.ceil L + max m₁.R m₂.R`. -/
def deformStage {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (hm : m₁.stage.path.matches m₂.stage.path)
    (L : ℝ) (hL : P.L₀ ≤ L) (τ : unitInterval) :
    FloerStage T p r k δ (Nat.ceil L + max m₁.R m₂.R) :=
  have hL₁ : (m₁.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans (P.le_P₁ hL)
    have h2 := le_max_left (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hL₂ : (m₂.R : ℝ) + 1 ≤ L := by
    have h1 := (le_max_left _ _).trans (P.le_P₁ hL)
    have h2 := le_max_right (m₁.R : ℝ) (m₂.R : ℝ)
    linarith
  have hR₁ : L + (m₁.R : ℝ) ≤ ((Nat.ceil L + max m₁.R m₂.R : ℕ) : ℝ) := by
    push_cast
    have hc : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hm1 : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
    linarith
  have hR₂ : L + (m₂.R : ℝ) ≤ ((Nat.ceil L + max m₁.R m₂.R : ℕ) : ℝ) := by
    push_cast
    have hc : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hm2 : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
    linarith
  { path := gluedPath m₁ m₂ hm L hL₁ hL₂
    small := gluedPath_admissible m₁ m₂ hm L hL₁ hL₂
    map := deformMap P L hL τ
    weighted := deformMap_weighted P hL τ
    left := gluedPath_left m₁ m₂ hm L hL₁ hL₂ _ hR₂
    right := gluedPath_right m₁ m₂ hm L hL₁ hL₂ _ hR₁ }

end DeformMap

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom

end
