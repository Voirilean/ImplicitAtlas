import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Neumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedSpace
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TwoPieceCutGlue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay.TailDecay
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.RotationBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
# Canonical neck cut-off (`CutY`), gluing (`GlueY`), and adapted Banach target `Y_ad`

For sufficiently large neck length `L` and any pregluing diagram `d` (`d.IsPregluing A L`),
constructs bounded linear maps
- `CutY : d.glued.Y →L[ℝ] P₁.Y₀ × P₂.Y₀` satisfying `IsNeckCutRep`,
- `GlueY : P₁.Y₀ × P₂.Y₀ →L[ℝ] d.glued.Y` satisfying `GlueY (CutY y) = y`,
and the adapted Banach target `Y_ad := LinearMap.range CutY.toLinearMap` with continuous linear
equivalence `eY : d.glued.Y ≃L[ℝ] Y_ad` satisfying `‖eY y‖ ≤ ‖CutY y‖`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (four_le_order four_le_pred_order alongSet_change inward tube_local tail_glue)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (antiForm antiForm_zero antiForm_one antiForm_antilinear snd_of_antilinear
    jField jField_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (isFloerTail_of_zero_far isLocalSobolev_add isLocalSobolev_neg tubeExpr_periodic_of_periodic
    isFloerTail_shift_any)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local
  (mkLinearFromRep')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal

private lemma real_tendsto_unique {f : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : a = b := by
  by_contra h
  have hpos : 0 < |a - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha _ hpos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb _ hpos
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  have htri : |a - b| ≤ |f (max N₁ N₂) - a| + |f (max N₁ N₂) - b| := by
    have : a - b = -(f (max N₁ N₂) - a) + (f (max N₁ N₂) - b) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

private theorem isChartSobolev_mul_smooth_axis_local {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {m : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    IsChartSobolev U m 2 (fun y => a (y 1) * f y) := by
  let M : PlaneCoord → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y => Matrix.diagonal (fun _ => a (y 1))
  have h1c : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Set.univ := fun r => by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    fin_cases i; fin_cases j
    simpa [M] using (h1c.of_le (mod_cast le_top)).contDiffOn
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin 1) Set.univ isOpen_univ M hM m 2 hp U hU ⟨hUc, subset_univ _⟩
  have hres := (hmul (fun y _ => f y) (fun _ => hf)).1 0
  have heq : (fun y => (M y).mulVec (fun _ : Fin 1 => f y) 0) = fun y => a (y 1) * f y := by
    funext y
    simp [M, Matrix.mulVec_diagonal]
  rwa [heq] at hres

/-! ### 1. Tube domain ball and uniform neck containment -/

section TubeContainment

variable {T : FloerTarget}

/-- Every `FloerTube` contains a uniform ball around `0` in `A.dom t` for all `t : FloerTime`. -/
theorem tube_dom_ball {q : FloerEnd T} (A : FloerTube q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < ε → v ∈ A.dom t := by
  let K : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ {(0 : Fin A.n → ℝ)}
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKO : K ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨r, v⟩ ⟨_, hv⟩
    simp only [Set.mem_singleton_iff] at hv
    simp only [Set.mem_setOf_eq, hv]
    exact A.zero _
  obtain ⟨ε, hε, hsub⟩ := hKc.exists_thickening_subset_open A.openDom hKO
  refine ⟨ε, hε, fun t v hv => ?_⟩
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t
  let r : ℝ := Int.fract t₀
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hrt : (r : FloerTime) = t := by
    have h1 : (r : ℝ) + (⌊t₀⌋ : ℤ) = t₀ := Int.fract_add_floor _
    have h3 : (((⌊t₀⌋ : ℤ) : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊t₀⌋, by simp⟩
    have h4 : ((r : FloerTime) + (((⌊t₀⌋ : ℤ) : ℝ) : FloerTime)) =
        (t₀ : FloerTime) := by
      simpa only [← AddCircle.coe_add] using
        congrArg (fun x : ℝ => (x : FloerTime)) h1
    rw [h3, add_zero, ht₀] at h4
    exact h4
  have hmem : (r, v) ∈ Metric.thickening ε K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(r, 0), ⟨hr, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hε hv
  have := hsub hmem
  simpa only [Set.mem_setOf_eq, hrt] using this

/-- For sufficiently large `s` on the end of `u`, `u.outward b y ∈ A.image` and
`‖A.log (y 0) (u.outward b y)‖ < ε`. -/
theorem eventually_inTube_norm_lt {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ y : PlaneCoord, N ≤ y 1 →
      u.outward b y ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (u.outward b y)‖ < ε := by
  letI := T.σ.manifold
  let S₁ : Set (ℝ × T.M) :=
    {z | z.2 ∈ A.image (z.1 : FloerTime)} ∩
      (fun z : ℝ × T.M => ‖A.log (z.1 : FloerTime) z.2‖) ⁻¹' Set.Iio ε
  have hlog_cont : ContinuousOn (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2)
      {z | z.2 ∈ A.image (z.1 : FloerTime)} := A.smoothLog.continuousOn
  have hS₁_open : IsOpen S₁ :=
    hlog_cont.norm.isOpen_inter_preimage A.openImage isOpen_Iio
  have hopen : IsOpen {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ε} := by
    have hm : IsOpenMap (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) :=
      (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp
        (Homeomorph.prodComm ℝ T.M).isOpenMap
    have e : {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ε} =
        (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) '' S₁ := by
      ext ⟨x, t⟩
      constructor
      · intro h
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(r, x), h, rfl⟩
      · rintro ⟨⟨r, x'⟩, h, he⟩
        cases he
        exact h
    rw [e]
    exact hm _ hS₁_open
  have hloop : ∀ t, ((floerOrbitAt p q b).loop t, t) ∈
      {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ε} := fun t => by
    refine ⟨?_, ?_⟩
    · have h := (A.log_exp t 0 (A.zero t)).1
      rwa [A.center] at h
    · rw [A.log_center, norm_zero]
      exact hε
  cases b with
  | true =>
    have h := tendstoLoop_of_angle u.positive _ hopen hloop
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    exact ⟨M, fun y hy => hM (y 1) hy (y 0 : FloerTime)⟩
  | false =>
    have h := tendstoLoop_of_angle u.negative _ hopen hloop
    obtain ⟨M, hM⟩ := eventually_atBot.mp h
    exact ⟨-M, fun y hy => hM (-(y 1)) (by linarith) (y 0 : FloerTime)⟩

/-- Uniform neck length `L_tube` ensuring that for every pregluing `d` of length `L ≥ L_tube`,
`m₁`, `m₂`, and `d.glued` all land inside `A.image` on the neck `|s| ≤ 4`. -/
theorem exists_neck_inTube {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) :
    ∃ L_tube : ℝ, 4 ≤ L_tube ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L_tube ≤ L →
      (∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t) ∧
      (∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t) ∧
      (∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t) := by
  obtain ⟨ε, hε, hdom⟩ := tube_dom_ball A
  obtain ⟨N₁, hN₁⟩ := eventually_inTube_norm_lt m₁.stage.map false A hε
  obtain ⟨N₂, hN₂⟩ := eventually_inTube_norm_lt m₂.stage.map true A hε
  refine ⟨max 4 (max (N₁ + 4) (N₂ + 4)), le_max_left _ _, fun L d hd hL => ?_⟩
  have hL₁ : N₁ + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL₂ : N₂ + 4 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hm1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L →
      m₁.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, s))‖ < ε := by
    intro t s hs
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t
    have h := hN₁ (!₂[t₀, -s]) (by show N₁ ≤ -s; linarith)
    have h0 : ((!₂[t₀, -s] : PlaneCoord) 0 : FloerTime) = t := ht₀
    have hout : m₁.stage.map.outward false (!₂[t₀, -s]) = m₁.stage.map.u (t, s) := by
      simp [FloerCylinderMap.outward, ht₀]
    rwa [h0, hout] at h
  have hm2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s →
      m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ < ε := by
    intro t s hs
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t
    have h := hN₂ (!₂[t₀, s]) (by show N₂ ≤ s; linarith)
    have h0 : ((!₂[t₀, s] : PlaneCoord) 0 : FloerTime) = t := ht₀
    have hout : m₂.stage.map.outward true (!₂[t₀, s]) = m₂.stage.map.u (t, s) := by
      simp [FloerCylinderMap.outward, ht₀]
    rwa [h0, hout] at h
  refine ⟨fun t s hs => (hm1 t s hs).1, fun t s hs => (hm2 t s hs).1, fun t s hs => ?_⟩
  have hs' := abs_le.mp hs
  by_cases h1 : 1 ≤ s
  · rw [hd.2.2.2.2.2.1 t s h1]
    exact (hm1 t (s - L) (by linarith)).1
  · by_cases h2 : s ≤ -1
    · rw [hd.2.2.2.2.2.2.1 t s h2]
      exact (hm2 t (s + L) (by linarith)).1
    · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hpg := hd.2.2.2.2.2.2.2 t s habs
      rw [hpg.2.2]
      have hst0 : 0 ≤ floerStep s := Real.smoothTransition.nonneg _
      have hst1 : floerStep s ≤ 1 := Real.smoothTransition.le_one _
      have hv1 : ‖A.log t (m₁.stage.map.u (t, s - L))‖ < ε := (hm1 t (s - L) (by linarith)).2
      have hv2 : ‖A.log t (m₂.stage.map.u (t, s + L))‖ < ε := (hm2 t (s + L) (by linarith)).2
      have hcomb_lt : ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
          (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖ < ε := by
        calc ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
              (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖
            ≤ ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L))‖ +
              ‖(1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖ := norm_add_le _ _
          _ = floerStep s * ‖A.log t (m₁.stage.map.u (t, s - L))‖ +
              (1 - floerStep s) * ‖A.log t (m₂.stage.map.u (t, s + L))‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hst0,
                  Real.norm_of_nonneg (by linarith)]
          _ < floerStep s * ε + (1 - floerStep s) * ε := by
                rcases eq_or_lt_of_le hst0 with h0 | h0
                · rw [← h0]; linarith
                · rcases eq_or_lt_of_le hst1 with h1' | h1'
                  · rw [h1']; linarith
                  · exact add_lt_add (mul_lt_mul_of_pos_left hv1 h0)
                      (mul_lt_mul_of_pos_left hv2 (by linarith))
          _ = ε := by ring
      exact (A.log_exp t _ (hdom t _ hcomb_lt)).1

end TubeContainment

/-! ### 2. `mfderiv` inverse identities for `FloerTube` -/

section TubeDeriv

variable {T : FloerTarget}

private theorem isOpen_tube_image_slice {q : FloerEnd T} (A : FloerTube q) (t : FloerTime) :
    IsOpen (A.image t) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t
  have h : A.image t = (fun x : T.M => (r, x)) ⁻¹'
      {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} := by
    ext x; simp [hr]
  rw [h]
  exact A.openImage.preimage (continuous_const.prod_mk continuous_id)

private theorem isOpen_tube_dom_slice {q : FloerEnd T} (A : FloerTube q) (t : FloerTime) :
    IsOpen (A.dom t) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t
  have h : A.dom t = (fun v : Fin A.n → ℝ => (r, v)) ⁻¹'
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    ext v; simp [hr]
  rw [h]
  exact A.openDom.preimage (continuous_const.prod_mk continuous_id)

private theorem mdifferentiableAt_tube_log {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {x : T.M} (hx : x ∈ A.image t) :
    letI := T.σ.manifold
    MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x := by
  letI := T.σ.manifold
  let r : ℝ := Quotient.out t
  have hr : (r : FloerTime) = t := Quotient.out_eq t
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin A.n → ℝ) ∞
      (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2) (r, x) :=
    A.smoothLog.contMDiffAt (A.openImage.mem_nhds (by simpa [hr] using hx))
  have h2 : ContMDiffAt T.I (𝓘(ℝ, ℝ).prod T.I) ∞ (fun y : T.M => (r, y)) x :=
    contMDiffAt_const.prod_mk contMDiffAt_id
  have hcomp : ContMDiffAt T.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log t) x := by
    convert h1.comp x h2 using 1
    funext y; simp [hr]
  exact hcomp.mdifferentiableAt (by exact_mod_cast le_top)

private theorem mdifferentiableAt_tube_exp {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {v : Fin A.n → ℝ} (hv : v ∈ A.dom t) :
    letI := T.σ.manifold
    MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) v := by
  letI := T.σ.manifold
  let r : ℝ := Quotient.out t
  have hr : (r : FloerTime) = t := Quotient.out_eq t
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞
      (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) (r, v) :=
    A.smoothExp.contMDiffAt (A.openDom.mem_nhds (by simpa [hr] using hv))
  have h2 : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
      (fun w : Fin A.n → ℝ => (r, w)) v :=
    contMDiffAt_const.prod_mk contMDiffAt_id
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) T.I ∞ (A.exp t) v := by
    convert h1.comp v h2 using 1
    funext w; simp [hr]
  exact hcomp.mdifferentiableAt (by exact_mod_cast le_top)

theorem mfderiv_tube_exp_log {q : FloerEnd T} (A : FloerTube q) (t : FloerTime)
    {x : T.M} (hx : x ∈ A.image t) (v : T.E) :
    letI := T.σ.manifold
    (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x) : (Fin A.n → ℝ) →L[ℝ] T.E)
      ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x : T.E →L[ℝ] (Fin A.n → ℝ)) v) = v := by
  letI := T.σ.manifold
  have hlog : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x :=
    mdifferentiableAt_tube_log A t hx
  have hexp : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x) :=
    mdifferentiableAt_tube_exp A t (A.exp_log t x hx).1
  have h := mfderiv_comp x hexp hlog
  have hev : (A.exp t ∘ A.log t) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((isOpen_tube_image_slice A t).mem_nhds hx)
      fun y hy => (A.exp_log t y hy).2
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem mfderiv_tube_log_exp {q : FloerEnd T} (A : FloerTube q) (t : FloerTime)
    {x : T.M} (hx : x ∈ A.image t) (w : Fin A.n → ℝ) :
    letI := T.σ.manifold
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x : T.E →L[ℝ] (Fin A.n → ℝ))
      ((mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x) : (Fin A.n → ℝ) →L[ℝ] T.E) w) = w := by
  letI := T.σ.manifold
  have hv : A.log t x ∈ A.dom t := (A.exp_log t x hx).1
  have hexp : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x) :=
    mdifferentiableAt_tube_exp A t hv
  have hlog : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t (A.log t x)) :=
    mdifferentiableAt_tube_log A t (A.log_exp t _ hv).1
  have h := mfderiv_comp (A.log t x) hlog hexp
  have hev : (A.log t ∘ A.exp t) =ᶠ[𝓝 (A.log t x)] id :=
    Filter.eventually_of_mem ((isOpen_tube_dom_slice A t).mem_nhds hv)
      fun u hu => (A.log_exp t u hu).2
  rw [hev.mfderiv_eq, mfderiv_id, (A.exp_log t x hx).2] at h
  exact (DFunLike.congr_fun h w).symm

end TubeDeriv

/-! ### 3. General smooth tube transport and local Sobolev regularity -/

section TubeTransport

variable {T : FloerTarget}

/-- Tube-coordinate transport of a section `ξ` along `u_src (· + !₂[0, c₀])` to `u_dst`,
weighted by `ψ (y 1)`. -/
def tubeTransport {q : FloerEnd T} (A : FloerTube q)
    (u_src u_dst : PlaneCoord → T.M) (ψ : ℝ → ℝ) (c₀ : ℝ)
    (ξ : PlaneCoord → T.E) (y : PlaneCoord) : T.E :=
  letI := T.σ.manifold
  ψ (y 1) • (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
      (A.log (y 0 : FloerTime) (u_dst y)) : (Fin A.n → ℝ) →L[ℝ] T.E)
    ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
      (u_src (y + !₂[0, c₀])) : T.E →L[ℝ] (Fin A.n → ℝ))
      (ξ (y + !₂[0, c₀])))

theorem tubeTransport_add {q : FloerEnd T} (A : FloerTube q)
    (u_src u_dst : PlaneCoord → T.M) (ψ : ℝ → ℝ) (c₀ : ℝ)
    (ξ ζ : PlaneCoord → T.E) (y : PlaneCoord) :
    tubeTransport A u_src u_dst ψ c₀ (fun w => ξ w + ζ w) y =
      tubeTransport A u_src u_dst ψ c₀ ξ y + tubeTransport A u_src u_dst ψ c₀ ζ y := by
  simp only [tubeTransport, map_add, smul_add]

theorem tubeTransport_smul {q : FloerEnd T} (A : FloerTube q)
    (u_src u_dst : PlaneCoord → T.M) (ψ : ℝ → ℝ) (c₀ : ℝ) (r : ℝ)
    (ξ : PlaneCoord → T.E) (y : PlaneCoord) :
    tubeTransport A u_src u_dst ψ c₀ (fun w => r • ξ w) y =
      r • tubeTransport A u_src u_dst ψ c₀ ξ y := by
  unfold tubeTransport
  rw [_root_.map_smul, _root_.map_smul, smul_comm]

/-- Local `W^{m,2}` regularity of `tubeTransport` on an open ball around `z₀` where `u_src (· + c₀)`
and `u_dst` lie inside `A.image`. -/
theorem tubeTransport_local_ball {q : FloerEnd T} (A : FloerTube q)
    {x_src x_dst : FloerOperatorDatum}
    (ht_s : x_src.raw.target = T) (ht_d : x_dst.raw.target = T)
    (hk : x_src.raw.k = x_dst.raw.k)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x_dst.raw.k)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c₀ : ℝ)
    {I_s : Set ℝ} (hIo : IsOpen I_s)
    (hsrc_in : ∀ y : PlaneCoord, y 1 ∈ I_s →
      (ht_s ▸ x_src.raw.liftMap (y + !₂[0, c₀]) : T.M) ∈ A.image (y 0 : FloerTime))
    (hdst_in : ∀ y : PlaneCoord, y 1 ∈ I_s →
      (ht_d ▸ x_dst.raw.liftMap y : T.M) ∈ A.image (y 0 : FloerTime))
    {ξ : PlaneCoord → T.E}
    (hξ : x_src.raw.IsLocalSobolev m (fun y => ht_s.symm ▸ ξ y))
    (P : FloerPatch x_dst.raw) (z₀ : PlaneCoord) (hz₀ : z₀ ∈ closure P.region)
    (hz₀I : z₀ 1 ∈ I_s) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z₀ ∈ V ∧
      ∀ j : Fin P.dim, IsChartSobolev V m 2 (fun y =>
        P.expr (fun w => ht_d.symm ▸
          tubeTransport A (fun u => ht_s ▸ x_src.raw.liftMap u)
            (fun u => ht_d ▸ x_dst.raw.liftMap u) ψ c₀ ξ w) y j) := by
  cases x_src with | mk raw_s ws =>
  cases x_dst with | mk raw_d wd =>
  cases raw_s with | mk Ts ps qs paths maps ks δs sms =>
  cases raw_d with | mk Td pd qd pathd mapd kd δd smd =>
  dsimp only at ht_s ht_d hk hmk hsrc_in hdst_in hξ P hz₀ ⊢
  rcases ht_s.symm with rfl; rcases ht_d.symm with rfl; rcases hk with rfl
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set x_s : FloerOperatorDatum := ⟨⟨T, ps, qs, paths, maps, ks, δs, sms⟩, ws⟩
  set x_d : FloerOperatorDatum := ⟨⟨T, pd, qd, pathd, mapd, ks, δd, smd⟩, wd⟩
  set p_d : T.M := P.base
  set ch_d := extChartAt T.I p_d
  set p_s : T.M := maps.outward true (z₀ + !₂[0, c₀])
  set ch_s := extChartAt T.I p_s
  set d := P.dim
  set e_d : T.E ≃L[ℝ] (Fin d → ℝ) := P.frame
  have huc_d : Continuous (mapd.outward true) := outward_cont mapd true
  have huc_s : Continuous (fun y : PlaneCoord => maps.outward true (y + !₂[0, c₀])) :=
    (outward_cont maps true).comp (continuous_id.add continuous_const)
  have hS_open : IsOpen {y : PlaneCoord |
      mapd.outward true y ∈ ch_d.source ∧
      maps.outward true (y + !₂[0, c₀]) ∈ ch_s.source ∧
      y 1 ∈ I_s} :=
    ((isOpen_extChartAt_source (I := T.I) p_d).preimage huc_d).inter
      (((isOpen_extChartAt_source (I := T.I) p_s).preimage huc_s).inter
        (hIo.preimage cont1))
  have hz₀_S : z₀ ∈ {y : PlaneCoord |
      mapd.outward true y ∈ ch_d.source ∧
      maps.outward true (y + !₂[0, c₀]) ∈ ch_s.source ∧
      y 1 ∈ I_s} :=
    ⟨P.inPatch hz₀, mem_extChartAt_source _, hz₀I⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS_open z₀ hz₀_S
  have hclos : closedBall z₀ (r / 2) ⊆ {y : PlaneCoord |
      mapd.outward true y ∈ ch_d.source ∧
      maps.outward true (y + !₂[0, c₀]) ∈ ch_s.source ∧
      y 1 ∈ I_s} := (closedBall_subset_ball (by linarith)).trans hsub
  have hcl : closure (ball z₀ (r / 2)) ⊆ closedBall z₀ (r / 2) := closure_ball_subset_closedBall
  have hcomp_cl : IsCompact (closure (ball z₀ (r / 2))) :=
    (isCompact_closedBall z₀ (r / 2)).of_isClosed_subset isClosed_closure hcl
  have hindex : chartMultiIndices m ⊆ chartMultiIndices ks := by
    rintro ⟨a, b⟩ hab; rw [FloerModels.mem_multiIndices] at hab ⊢; exact hab.trans hmk
  set w_d : PlaneCoord → Fin d → ℝ := fun y => e_d (ch_d (mapd.outward true y))
  set w_s : PlaneCoord → Fin d → ℝ := fun y => e_d (ch_s (maps.outward true (y + !₂[0, c₀])))
  set w : PlaneCoord → Fin (d + d) → ℝ := fun y => Fin.append (w_d y) (w_s y)
  have hwd_S : ∀ i, IsChartSobolev (ball z₀ (r / 2)) m 2 (fun y => w_d y i) := fun i => by
    obtain ⟨G, hG⟩ := wd.1 p_d (ball z₀ (r / 2)) isOpen_ball hcomp_cl
      (fun y hy => (hclos (hcl hy)).1) d e_d i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  let B_s : Set PlaneCoord := ball (z₀ + !₂[0, c₀]) (r / 2)
  have hB_s_cl : closure B_s ⊆ closedBall (z₀ + !₂[0, c₀]) (r / 2) := closure_ball_subset_closedBall
  have hB_s_comp : IsCompact (closure B_s) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hB_s_cl
  have hB_s_in : maps.inPatch p_s B_s := fun y hy => by
    have h1 : y - !₂[0, c₀] ∈ closedBall z₀ (r / 2) := by
      have h2 := hB_s_cl hy
      rw [mem_closedBall, dist_eq_norm] at h2 ⊢
      rwa [show y - !₂[0, c₀] - z₀ = y - (z₀ + !₂[0, c₀]) by abel]
    have h3 := (hclos h1).2.1
    rwa [sub_add_cancel] at h3
  let P_s : FloerPatch x_s.raw :=
    { base := p_s, dim := d, frame := e_d, region := B_s,
      isOpen_region := isOpen_ball, isCompact_closure := hB_s_comp, inPatch := hB_s_in }
  have hshift_pre : (fun y : PlaneCoord => y + !₂[0, c₀]) ⁻¹' B_s = ball z₀ (r / 2) := by
    ext y; simp [B_s, mem_ball, dist_eq_norm]
  have hws_S : ∀ i, IsChartSobolev (ball z₀ (r / 2)) m 2 (fun y => w_s y i) := fun i => by
    have h0 := ws.1 p_s B_s isOpen_ball hB_s_comp hB_s_in d e_d i
    have h1 : IsChartSobolev B_s m 2 (fun y => maps.coord p_s e_d y i) := by
      obtain ⟨G, hG⟩ := h0; exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
    have h2 := FloerLinearization.Continuity.Operator.Tail.sob_shift isOpen_ball (!₂[0, c₀]) h1
    rwa [hshift_pre] at h2
  have hwS : ∀ i : Fin (d + d), IsChartSobolev (ball z₀ (r / 2)) m 2 (fun y => w y i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa [w, Fin.append_left] using hwd_S i
    · have hnat : i.addNat d = Fin.natAdd d i := Fin.ext (Nat.add_comm i d)
      simpa only [w, hnat, Fin.append_right] using hws_S i
  set g : PlaneCoord → Fin d → ℝ := fun y => P_s.expr ξ (y + !₂[0, c₀])
  have hgS : ∀ i : Fin d, IsChartSobolev (ball z₀ (r / 2)) m 2 (fun y => g y i) := fun i => by
    have h1 := FloerLinearization.Continuity.Operator.Tail.sob_shift isOpen_ball (!₂[0, c₀]) (hξ P_s i)
    rwa [hshift_pre] at h1
  let pr₁ : (Fin (d + d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd d i)
  let pr₂ : (Fin (d + d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd d i)
  set D_s : Set (ℝ × (Fin d → ℝ)) :=
    {u | e_d.symm u.2 ∈ ch_s.target} ∩
      (fun u : ℝ × (Fin d → ℝ) => (u.1, ch_s.symm (e_d.symm u.2))) ⁻¹'
        {v | v.2 ∈ A.image (v.1 : FloerTime)}
  have hD_s_open : IsOpen D_s := by
    have h1 : IsOpen {u : ℝ × (Fin d → ℝ) | e_d.symm u.2 ∈ ch_s.target} :=
      (isOpen_extChartAt_target (I := T.I) p_s).preimage (e_d.symm.continuous.comp continuous_snd)
    have h2 : ContinuousOn (fun u : ℝ × (Fin d → ℝ) => (u.1, ch_s.symm (e_d.symm u.2)))
        {u | e_d.symm u.2 ∈ ch_s.target} :=
      continuous_fst.continuousOn.prod
        ((continuousOn_extChartAt_symm (I := T.I) p_s).comp
          (e_d.symm.continuous.comp continuous_snd).continuousOn fun _ hu => hu)
    exact h2.isOpen_inter_preimage h1 A.openImage
  set Ψ_log : ℝ × (Fin d → ℝ) → Fin A.n → ℝ := fun u =>
    A.log (u.1 : FloerTime) (ch_s.symm (e_d.symm u.2))
  have hΨ_log_sm : ContDiffOn ℝ ∞ Ψ_log D_s := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) T.I ∞
        (fun u : ℝ × (Fin d → ℝ) => ch_s.symm (e_d.symm u.2)) D_s :=
      (contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p_s).comp
        ((e_d.symm : (Fin d → ℝ) →L[ℝ] T.E).contMDiff.comp contMDiff_snd).contMDiffOn
        fun _ hu => hu.1
    have h2 := A.smoothLog.comp (contMDiffOn_fst.prod_mk h1) fun _ hu => hu.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  set Φ_log : ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
    fun u => fderiv ℝ (fun v => Ψ_log (u.1, v)) u.2
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hΦ_log_sm : ContDiffOn ℝ ∞ Φ_log D_s := by
    refine ((hΨ_log_sm.fderiv_of_isOpen hD_s_open (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))).congr fun u hu => ?_
    exact ((((hΨ_log_sm.contDiffAt (hD_s_open.mem_nhds hu)).differentiableAt hone).hasFDerivAt).comp
      u.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) u.1 u.2)).fderiv
  set D_exp : Set (ℝ × (Fin A.n → ℝ)) :=
    {u | u.2 ∈ A.dom (u.1 : FloerTime)} ∩
      (fun u : ℝ × (Fin A.n → ℝ) => A.exp (u.1 : FloerTime) u.2) ⁻¹' ch_d.source
  have hD_exp_open : IsOpen D_exp :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source (I := T.I) p_d)
  set Ψ_exp : ℝ × (Fin A.n → ℝ) → Fin d → ℝ := fun u =>
    e_d (ch_d (A.exp (u.1 : FloerTime) u.2))
  have hΨ_exp_sm : ContDiffOn ℝ ∞ Ψ_exp D_exp := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, T.E) ∞
        (fun u : ℝ × (Fin A.n → ℝ) => ch_d (A.exp (u.1 : FloerTime) u.2)) D_exp :=
      (contMDiffOn_extChartAt (I := T.I) (x := p_d) (n := ∞)).comp
        (A.smoothExp.mono fun _ hu => hu.1)
        (fun _ hu => by simpa only [ch_d, extChartAt_source] using hu.2)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞ Ψ_exp D_exp :=
      (e_d : T.E →L[ℝ] (Fin d → ℝ)).contMDiff.comp_contMDiffOn h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  set Φ_exp0 : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun u => fderiv ℝ (fun v => Ψ_exp (u.1, v)) u.2
  have hΦ_exp0_sm : ContDiffOn ℝ ∞ Φ_exp0 D_exp := by
    refine ((hΨ_exp_sm.fderiv_of_isOpen hD_exp_open (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)))).congr fun u hu => ?_
    exact ((((hΨ_exp_sm.contDiffAt (hD_exp_open.mem_nhds hu)).differentiableAt hone).hasFDerivAt).comp
      u.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) u.1 u.2)).fderiv
  set D_d : Set (ℝ × (Fin d → ℝ)) :=
    {u | e_d.symm u.2 ∈ ch_d.target} ∩
      (fun u : ℝ × (Fin d → ℝ) => (u.1, ch_d.symm (e_d.symm u.2))) ⁻¹'
        {v | v.2 ∈ A.image (v.1 : FloerTime)}
  have hD_d_open : IsOpen D_d := by
    have h1 : IsOpen {u : ℝ × (Fin d → ℝ) | e_d.symm u.2 ∈ ch_d.target} :=
      (isOpen_extChartAt_target (I := T.I) p_d).preimage (e_d.symm.continuous.comp continuous_snd)
    have h2 : ContinuousOn (fun u : ℝ × (Fin d → ℝ) => (u.1, ch_d.symm (e_d.symm u.2)))
        {u | e_d.symm u.2 ∈ ch_d.target} :=
      continuous_fst.continuousOn.prod
        ((continuousOn_extChartAt_symm (I := T.I) p_d).comp
          (e_d.symm.continuous.comp continuous_snd).continuousOn fun _ hu => hu)
    exact h2.isOpen_inter_preimage h1 A.openImage
  set Ψ_logd : ℝ × (Fin d → ℝ) → Fin A.n → ℝ := fun u =>
    A.log (u.1 : FloerTime) (ch_d.symm (e_d.symm u.2))
  have hΨ_logd_sm : ContDiffOn ℝ ∞ Ψ_logd D_d := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) T.I ∞
        (fun u : ℝ × (Fin d → ℝ) => ch_d.symm (e_d.symm u.2)) D_d :=
      (contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p_d).comp
        ((e_d.symm : (Fin d → ℝ) →L[ℝ] T.E).contMDiff.comp contMDiff_snd).contMDiffOn
        fun _ hu => hu.1
    have h2 := A.smoothLog.comp (contMDiffOn_fst.prod_mk h1) fun _ hu => hu.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  set Φ_exp : ℝ × (Fin d → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun u => Φ_exp0 (u.1, Ψ_logd u)
  have hΦ_exp_sm : ContDiffOn ℝ ∞ Φ_exp D_d :=
    hΦ_exp0_sm.comp (contDiffOn_fst.prod hΨ_logd_sm) fun u hu => by
      refine ⟨(A.exp_log _ _ hu.2).1, ?_⟩
      show A.exp (u.1 : FloerTime) (A.log (u.1 : FloerTime) (ch_d.symm (e_d.symm u.2))) ∈ ch_d.source
      rw [(A.exp_log _ _ hu.2).2]
      exact ch_d.map_target hu.1
  set W : Set (ℝ × (Fin (d + d) → ℝ)) :=
    (fun u : ℝ × (Fin (d + d) → ℝ) => (u.1, pr₁ u.2)) ⁻¹' D_d ∩
    (fun u : ℝ × (Fin (d + d) → ℝ) => (u.1, pr₂ u.2)) ⁻¹' D_s
  have hWo : IsOpen W :=
    (hD_d_open.preimage (continuous_fst.prod_mk (pr₁.continuous.comp continuous_snd))).inter
      (hD_s_open.preimage (continuous_fst.prod_mk (pr₂.continuous.comp continuous_snd)))
  set Φ : ℝ × (Fin (d + d) → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun u =>
    (Φ_exp (u.1, pr₁ u.2)).comp (Φ_log (u.1, pr₂ u.2))
  have hΦs : ContDiffOn ℝ ∞ Φ W :=
    (hΦ_exp_sm.comp (contDiff_fst.prod (pr₁.contDiff.comp contDiff_snd)).contDiffOn
      fun _ hu => hu.1).clm_comp
      (hΦ_log_sm.comp (contDiff_fst.prod (pr₂.contDiff.comp contDiff_snd)).contDiffOn
        fun _ hu => hu.2)
  have hwc : ContinuousOn w (closedBall z₀ (r / 2)) := by
    have hcd : ContinuousOn w_d (closedBall z₀ (r / 2)) :=
      e_d.continuous.comp_continuousOn ((continuousOn_extChartAt (I := T.I) p_d).comp
        huc_d.continuousOn fun y hy => (hclos hy).1)
    have hcs : ContinuousOn w_s (closedBall z₀ (r / 2)) :=
      e_d.continuous.comp_continuousOn ((continuousOn_extChartAt (I := T.I) p_s).comp
        huc_s.continuousOn fun y hy => (hclos hy).2.1)
    refine continuousOn_pi.2 (Fin.addCases (fun i => ?_) (fun i => ?_))
    · simpa [w, Fin.append_left] using (continuous_apply i).comp_continuousOn hcd
    · have hnat : i.addNat d = Fin.natAdd d i := Fin.ext (Nat.add_comm i d)
      simpa only [w, hnat, Fin.append_right] using (continuous_apply i).comp_continuousOn hcs
  set K : Set (ℝ × (Fin (d + d) → ℝ)) := (fun y => (y 0, w y)) '' closedBall z₀ (r / 2)
  have hKc : IsCompact K :=
    (isCompact_closedBall z₀ (r / 2)).image_of_continuousOn (cont0.continuousOn.prod hwc)
  have hpr1 : ∀ y, pr₁ (w y) = w_d y := fun y => by
    ext i; change Fin.append (w_d y) (w_s y) (Fin.castAdd d i) = w_d y i
    exact Fin.append_left _ _ _
  have hpr2 : ∀ y, pr₂ (w y) = w_s y := fun y => by
    ext i; change Fin.append (w_d y) (w_s y) (Fin.natAdd d i) = w_s y i
    exact Fin.append_right _ _ _
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := hclos hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show e_d.symm (pr₁ (w y)) ∈ ch_d.target
      rw [hpr1, show w_d y = e_d (ch_d (mapd.outward true y)) from rfl, e_d.symm_apply_apply]
      exact ch_d.map_source hy'.1
    · show ch_d.symm (e_d.symm (pr₁ (w y))) ∈ A.image (y 0 : FloerTime)
      rw [hpr1, show w_d y = e_d (ch_d (mapd.outward true y)) from rfl, e_d.symm_apply_apply,
        ch_d.left_inv hy'.1]
      exact hdst_in y hy'.2.2
    · show e_d.symm (pr₂ (w y)) ∈ ch_s.target
      rw [hpr2, show w_s y = e_d (ch_s (maps.outward true (y + !₂[0, c₀]))) from rfl,
        e_d.symm_apply_apply]
      exact ch_s.map_source hy'.2.1
    · show ch_s.symm (e_d.symm (pr₂ (w y))) ∈ A.image (y 0 : FloerTime)
      rw [hpr2, show w_s y = e_d (ch_s (maps.outward true (y + !₂[0, c₀]))) from rfl,
        e_d.symm_apply_apply, ch_s.left_inv hy'.2.1]
      exact hsrc_in y hy'.2.2
  have hfin : (∑ i, chartSobolevENorm (ball z₀ (r / 2)) m 2 (fun y => w y i)) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    obtain ⟨G, hG⟩ := hwS i
    refine lt_of_le_of_lt (enorm_le_jet hG) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
    rw [jetPow_eq]
    exact (ENNReal.sum_lt_top.2 fun ab hab => sq_finite (hG ab hab).2).ne
  have hrel : IsChartRelCompact (ball z₀ (r / 4)) (ball z₀ (r / 2)) :=
    ⟨(isCompact_closedBall z₀ (r / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, _, hC⟩ := Multiplier.linearMultiplier (d + d) d d m hm (ball z₀ (r / 2))
    (ball z₀ (r / 4)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs _ hfin
  have hres := (hC w g (hwc.mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hgS).1
  have hsmall : ball z₀ (r / 4) ⊆ closedBall z₀ (r / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hcomp_small : IsCompact (closure (ball z₀ (r / 4))) :=
    (isCompact_closedBall z₀ (r / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  refine ⟨ball z₀ (r / 4), isOpen_ball, mem_ball_self (by linarith), fun j => ?_⟩
  have hmul := isChartSobolev_mul_smooth_axis_local isOpen_ball hcomp_small hψ (hres j)
  have heq : (fun y => ψ (y 1) * Φ (y 0, w y) (g y) j) =ᵐ[volume.restrict (ball z₀ (r / 4))]
      fun y => P.expr (tubeTransport A (fun u => maps.outward true u) (fun u => mapd.outward true u)
        ψ c₀ ξ) y j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hy' := hclos (hsmall hy)
    have hmemW : (y 0, w y) ∈ W := hKW ⟨y, hsmall hy, rfl⟩
    have hlog_eq : Φ_log (y 0, w_s y) (g y) =
        (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (maps.outward true (y + !₂[0, c₀])) : T.E →L[ℝ] (Fin A.n → ℝ))
          (ξ (y + !₂[0, c₀])) := by
      have hΨd : DifferentiableAt ℝ (fun v => Ψ_log (y 0, v)) (w_s y) :=
        (((hΨ_log_sm.contDiffAt (hD_s_open.mem_nhds (by
          show (y 0, w_s y) ∈ D_s; rw [← hpr2]; exact hmemW.2))).differentiableAt hone).comp
          (w_s y) (hasFDerivAt_prod_mk_right (𝕜 := ℝ) (y 0) (w_s y)).differentiableAt)
      have hev : A.log (y 0 : FloerTime) =ᶠ[𝓝 (maps.outward true (y + !₂[0, c₀]))]
          fun q => Ψ_log (y 0, e_d (ch_s q)) := by
        filter_upwards [(isOpen_extChartAt_source (I := T.I) p_s).mem_nhds hy'.2.1] with q hq
        show A.log (y 0 : FloerTime) q = A.log (y 0 : FloerTime) (ch_s.symm (e_d.symm (e_d (ch_s q))))
        rw [e_d.symm_apply_apply, ch_s.left_inv hq]
      have h1 : HasMFDerivAt T.I 𝓘(ℝ, T.E) ch_s (maps.outward true (y + !₂[0, c₀]))
          (mfderiv T.I 𝓘(ℝ, T.E) ch_s (maps.outward true (y + !₂[0, c₀]))) :=
        (mdifferentiableAt_extChartAt (I := T.I) (x := p_s) (by
          have h := hy'.2.1; rwa [extChartAt_source] at h)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A.n → ℝ) (fun u => Ψ_log (y 0, e_d u))
          (ch_s (maps.outward true (y + !₂[0, c₀])))
          ((fderiv ℝ (fun v => Ψ_log (y 0, v)) (w_s y)).comp (e_d : T.E →L[ℝ] (Fin d → ℝ))) := by
        rw [hasMFDerivAt_iff_hasFDerivAt]
        exact hΨd.hasFDerivAt.comp (ch_s (maps.outward true (y + !₂[0, c₀])))
          (e_d : T.E →L[ℝ] (Fin d → ℝ)).hasFDerivAt
      have h3 := (h2.comp _ h1).congr_of_eventuallyEq hev
      rw [h3.mfderiv]; rfl
    have hexp_eq : ∀ v : Fin A.n → ℝ, Φ_exp (y 0, w_d y) v =
        e_d ((mfderiv T.I 𝓘(ℝ, T.E) ch_d (mapd.outward true y) : T.E →L[ℝ] T.E)
          ((mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (mapd.outward true y)) : (Fin A.n → ℝ) →L[ℝ] T.E) v)) := by
      intro v
      have hlogd : Ψ_logd (y 0, w_d y) = A.log (y 0 : FloerTime) (mapd.outward true y) := by
        show A.log (y 0 : FloerTime) (ch_d.symm (e_d.symm (e_d (ch_d (mapd.outward true y))))) = _
        rw [e_d.symm_apply_apply, ch_d.left_inv hy'.1]
      have hdin : mapd.outward true y ∈ A.image (y 0 : FloerTime) := hdst_in y hy'.2.2
      have h1 : HasMFDerivAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
          (A.log (y 0 : FloerTime) (mapd.outward true y))
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (mapd.outward true y))) :=
        (mdifferentiableAt_tube_exp A (y 0 : FloerTime) (A.exp_log _ _ hdin).1).hasMFDerivAt
      have h2 : HasMFDerivAt T.I 𝓘(ℝ, T.E) ch_d (mapd.outward true y)
          (mfderiv T.I 𝓘(ℝ, T.E) ch_d (mapd.outward true y)) :=
        (mdifferentiableAt_extChartAt (I := T.I) (x := p_d) (by
          have h := hy'.1; rwa [extChartAt_source] at h)).hasMFDerivAt
      have h3 : HasMFDerivAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin d → ℝ) e_d (ch_d (mapd.outward true y))
          (e_d : T.E →L[ℝ] (Fin d → ℝ)) := by
        rw [hasMFDerivAt_iff_hasFDerivAt]; exact e_d.hasFDerivAt
      have h2' : HasMFDerivAt T.I 𝓘(ℝ, T.E) ch_d
          (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (mapd.outward true y)))
          (mfderiv T.I 𝓘(ℝ, T.E) ch_d (mapd.outward true y)) := by
        rwa [(A.exp_log _ _ hdin).2]
      have h3' : HasMFDerivAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin d → ℝ) e_d
          (ch_d (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (mapd.outward true y))))
          (e_d : T.E →L[ℝ] (Fin d → ℝ)) := by
        rwa [(A.exp_log _ _ hdin).2]
      have hcomp := (h3'.comp _ h2').comp _ h1
      have hfd := (hasMFDerivAt_iff_hasFDerivAt.mp hcomp).fderiv
      show Φ_exp0 (y 0, Ψ_logd (y 0, w_d y)) v = _
      rw [hlogd]
      change (fderiv ℝ ((⇑e_d ∘ ⇑ch_d) ∘ A.exp (y 0 : FloerTime))
        (A.log (y 0 : FloerTime) (mapd.outward true y))) v = _
      rw [hfd]; rfl
    have hpt : Φ (y 0, w y) (g y) =
        P.expr (tubeTransport A (fun u => maps.outward true u) (fun u => mapd.outward true u)
          (fun _ => 1) c₀ ξ) y := by
      show Φ_exp (y 0, pr₁ (w y)) (Φ_log (y 0, pr₂ (w y)) (g y)) = _
      rw [hpr1, hpr2, hlog_eq, hexp_eq]
      simp only [FloerPatch.expr, tubeTransport, one_smul, FloerCylinderInput.liftMap]; rfl
    have hpt2 : ψ (y 1) * Φ (y 0, w y) (g y) j =
        P.expr (tubeTransport A (fun u => maps.outward true u) (fun u => mapd.outward true u)
          ψ c₀ ξ) y j := by
      rw [hpt]
      simp only [FloerPatch.expr, tubeTransport, one_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    exact hpt2
  obtain ⟨G, hG⟩ := hmul
  exact ⟨G, fun ab hab => ⟨word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

end TubeTransport

/-! ### 4. Tail transfer and mixed-weight a.e. convergence helpers -/

section TailAndAEHelpers

private theorem measurableSet_endPeriod (N : ℝ) : MeasurableSet (endPeriod N) := by
  have heq : endPeriod N =
      {y : PlaneCoord | 0 ≤ y 0} ∩ ({y : PlaneCoord | y 0 < 1} ∩ {y : PlaneCoord | N ≤ y 1}) := by
    ext y; simp [endPeriod, Set.mem_inter_iff, and_assoc]
  rw [heq]
  exact (isClosed_le continuous_const cont0).measurableSet.inter
    ((isOpen_lt cont0 continuous_const).measurableSet.inter
      (isClosed_le continuous_const cont1).measurableSet)

private theorem volume_line_eq_zero' (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  let H : AffineSubspace ℝ PlaneCoord :=
    { carrier := {y : PlaneCoord | y 1 = c}
      smul_vsub_vadd_mem := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        show (r • (p₁ - p₂) + p₃) 1 = c
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hp₁, hp₂, hp₃]; ring }
  have hne : H ≠ ⊤ := by
    intro htop
    have hm : (!₂[(0 : ℝ), c + 1] : PlaneCoord) ∈ H := by rw [htop]; trivial
    have h1 : (!₂[(0 : ℝ), c + 1] : PlaneCoord) 1 = c := hm
    simp at h1
  exact Measure.addHaar_affineSubspace volume H hne

private theorem restrict_endPeriod_le_endStrip (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsub : s ∩ endPeriod N ⊆ (s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N} := by
    rintro y ⟨hys, hy⟩
    rcases lt_or_eq_of_le hy.2.2 with hlt | heq
    · exact Or.inl ⟨hys, hlt⟩
    · exact Or.inr heq.symm
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono hsub
    _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [volume_line_eq_zero' N, add_zero]

private theorem ae_restrict_endPeriod_of_endStrip (N : ℝ) {p : PlaneCoord → Prop}
    (hp : ∀ᵐ y ∂(volume.restrict (endStrip N)), p y) :
    ∀ᵐ y ∂(volume.restrict (endPeriod N)), p y :=
  ae_mono (restrict_endPeriod_le_endStrip N) hp

private theorem tail_congr_local {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (h : f =ᵐ[volume.restrict (endStrip N)] g) (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ N g := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, fun i ab hab => ?_, hfin⟩
  exact ⟨word_congr_left (h.mono fun y hy => congrFun hy i) _ _ (hG i ab hab).1, (hG i ab hab).2⟩

theorem isFloerTail_zero_of_pos {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m 0 N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, hG, lt_of_le_of_lt ?_ hfin⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono_ae' (measurableSet_endPeriod N) (Eventually.of_forall fun y hy => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ Real.exp (2 * δ * y 1) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ y 1 := le_trans hN hy.2.2
    positivity
  have h0 : Real.exp (2 * (0 : ℝ) * y 1) = 1 := by simp
  rw [h0, mul_one]
  exact le_mul_of_one_le_right (sq_nonneg _) h1

/-- Transfer weighted tail regularity of arbitrary order `4 ≤ m ≤ x.raw.k` from `c.tube b` to
any other tube `B` around the same orbit. -/
theorem tubeExpr_isFloerTail_of_tube_order (x : FloerOperatorDatum) (c : FloerNormChoice x.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    (b : Bool) (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b))
    {ξ : FloerAlong x.raw}
    (hξ : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) :
    ∃ R : ℝ, 0 ≤ R ∧ IsFloerTail m x.raw.δ (R + 1) (x.raw.tubeExpr b B ξ) := by
  classical
  let A' : ∀ b' : Bool, FloerTube (floerOrbitAt x.raw.p x.raw.q b') := fun b' =>
    if h : b' = b then h ▸ B else c.tube b'
  have hA'b : A' b = B := by simp [A']
  have hev : ∀ᶠ N : ℝ in atTop,
      0 ≤ N ∧ x.raw.map.inTube b (A' b) N ∧ x.raw.map.inTube (!b) (A' (!b)) N :=
    (eventually_ge_atTop (0 : ℝ)).and
      ((eventually_inTube x.raw.map b (A' b)).and
        (eventually_inTube x.raw.map (!b) (A' (!b))))
  obtain ⟨N, hN, hinb, hinnb⟩ := hev.exists
  have hin : ∀ b' : Bool, x.raw.map.inTube b' (A' b') N := fun b' => by
    by_cases h : b' = b
    · subst h; exact hinb
    · have hnb : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hnb; exact hinnb
  let c' : FloerNormChoice x.raw := IndexAdd.mkNormChoice x.raw N hN A' hin
  have hc'tube : c'.tube b = B := hA'b
  have hδ0 : 0 ≤ x.raw.δ := x.raw.small.2.1.le
  obtain ⟨R, W, K, Φ, hcR, -, hW, hK, hKW, hΦ, hlog, hlogc, hlogK, hper, heq⟩ :=
    Bound.farGeometry x c c' m hm hmk b
  obtain ⟨_, _, hmul⟩ := Bound.farWeightedMultiplier
    (c.tube b).n (c.tube b).n (c'.tube b).n m hm x.raw.δ c.cut R
    hδ0 c.zero_le_cut hcR (x.raw.map.logAt b (c.tube b)) W K hW hK hKW Φ hΦ
    hlog hlogc hlogK hper
  have htail := (hmul (x.raw.tubeExpr b (c.tube b) ξ) (x.raw.tubeExpr b (c'.tube b) ξ)
    hξ (fun y hy => heq ξ y hy)).1
  refine ⟨R, c.zero_le_cut.trans hcR, ?_⟩
  generalize hA₀ : c'.tube b = A₀ at htail hc'tube
  subst hc'tube
  exact htail

/-- Shift-far weighted tail transfer allowing different tubes on `x_a` and `x_b` (at the same
endpoint orbit) by first transferring `x_a` to `c_b.tube b`. -/
theorem isFloerTail_of_shift_far_diffTube {T : FloerTarget} {x_a x_b : FloerOperatorDatum}
    (ht_a : x_a.raw.target = T) (ht_b : x_b.raw.target = T)
    (hk : x_a.raw.k = x_b.raw.k) (hδ : x_a.raw.δ = x_b.raw.δ)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x_b.raw.k)
    (b : Bool)
    (horb : HEq (floerOrbitAt x_a.raw.p x_a.raw.q b) (floerOrbitAt x_b.raw.p x_b.raw.q b))
    (c_a : FloerNormChoice x_a.raw) (c_b : FloerNormChoice x_b.raw)
    (c₀ : ℝ)
    {ξ : FloerAlong x_a.raw} {f : FloerAlong x_b.raw}
    (hξ_tail : IsFloerTail m x_a.raw.δ c_a.cut (x_a.raw.tubeExpr b (c_a.tube b) ξ))
    (hper : IsPeriodicAE f) (hloc : x_b.raw.IsLocalSobolev m f)
    (R_far : ℝ)
    (hagree : ∀ y : PlaneCoord, R_far ≤ y 1 →
      HEq (x_b.raw.map.outward b y)
          (x_a.raw.map.outward b (y + !₂[0, -(if b then c₀ else -c₀)])) ∧
      HEq (f (reflectAt b y))
          (ξ (reflectAt b (y + !₂[0, -(if b then c₀ else -c₀)])))) :
    IsFloerTail m x_b.raw.δ c_b.cut (x_b.raw.tubeExpr b (c_b.tube b) f) := by
  cases x_a with | mk raw_a wa =>
  cases x_b with | mk raw_b wb =>
  cases raw_a with | mk Ta pa qa patha mapa ka δa sma =>
  cases raw_b with | mk Tb pb qb pathb mapb kb δb smb =>
  dsimp only at ht_a ht_b hk hδ horb hmk hξ_tail hper hloc hagree ⊢
  rcases ht_a.symm with rfl; rcases ht_b.symm with rfl; rcases hk with rfl; rcases hδ with rfl
  have horb' : floerOrbitAt pa qa b = floerOrbitAt pb qb b := eq_of_heq horb
  let B_a : FloerTube (floerOrbitAt pa qa b) := horb'.symm ▸ c_b.tube b
  obtain ⟨R_t, _, hξ_B⟩ := tubeExpr_isFloerTail_of_tube_order
    ⟨⟨T, pa, qa, patha, mapa, ka, δa, sma⟩, wa⟩ c_a hm hmk b B_a hξ_tail
  let L_s : ℝ := if b then c₀ else -c₀
  let M : ℝ := max c_b.cut (max R_far (R_t + 1 + L_s + 1))
  have hshift_a : IsFloerTail m δa M
      (fun y => (⟨T, pa, qa, patha, mapa, ka, δa, sma⟩ : FloerCylinderInput).tubeExpr b B_a ξ
        (y + !₂[0, -L_s])) :=
    isFloerTail_shift_any L_s (by
      have h1 : R_t + 1 + L_s + 1 ≤ max R_far (R_t + 1 + L_s + 1) := le_max_right _ _
      have h2 : max R_far (R_t + 1 + L_s + 1) ≤ M := le_max_right _ _
      linarith) hξ_B
  have hfar_b : IsFloerTail m δa M
      ((⟨T, pb, qb, pathb, mapb, ka, δa, smb⟩ : FloerCylinderInput).tubeExpr b (c_b.tube b) f) := by
    have hshift_a' : IsFloerTail m δa M (fun y =>
        mfderiv T.I 𝓘(ℝ, Fin B_a.n → ℝ) (B_a.log (y 0 : FloerTime))
          (mapa.outward b (y + !₂[0, -L_s])) (ξ (reflectAt b (y + !₂[0, -L_s])))) := by
      refine tail_congr_local (Eventually.of_forall fun y => ?_) hshift_a
      have h0 : (y + !₂[0, -L_s]) 0 = y 0 := by simp
      unfold FloerCylinderInput.tubeExpr
      rw [h0]
    exact Associativity.TripleLinear.isFloerTail_heq_transfer horb' B_a (c_b.tube b)
      (by simp [B_a])
      (fun y => mapa.outward b (y + !₂[0, -L_s])) (fun y => mapb.outward b y)
      (fun y => ξ (reflectAt b (y + !₂[0, -L_s]))) (fun y => f (reflectAt b y))
      (fun y hy => by
        have hRy : R_far ≤ y 1 := by
          have h1 : R_far ≤ max R_far (R_t + 1 + L_s + 1) := le_max_left _ _
          have h2 : max R_far (R_t + 1 + L_s + 1) ≤ M := le_max_right _ _
          linarith [show M < y 1 from hy]
        obtain ⟨hu, hf_eq⟩ := hagree y hRy
        exact ⟨eq_of_heq hu, eq_of_heq hf_eq⟩)
      hshift_a'
  let x_b' : FloerOperatorDatum := ⟨⟨T, pb, qb, pathb, mapb, ka, δa, smb⟩, wb⟩
  set g : FloerAlong x_b'.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy; exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]; congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hg_loc : x_b'.raw.IsLocalSobolev m g := by
    intro P i
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
      m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hloc P i)).1
    filter_upwards [ae_restrict_of_ae hgf] with y hy
    simp only [FloerPatch.expr, hy]
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
        ext j; fin_cases j <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
      simpa only [href] using refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  have hfar_g : IsFloerTail m δa M (x_b'.raw.tubeExpr b (c_b.tube b) g) :=
    tail_congr_local
      (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy]; rfl)
      hfar_b
  obtain ⟨M', hM', hin⟩ := inward (x := x_b') c_b b
  have hg_tail : IsFloerTail m δa c_b.cut (x_b'.raw.tubeExpr b (c_b.tube b) g) :=
    tail_glue x_b'.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c_b.tube b) g hgp)
      (fun z hz => tube_local (x := x_b') hm hmk b (c_b.tube b) M' hin g hg_loc z hz)
      hfar_g (le_max_left _ _)
  exact tail_congr_local
    (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy]; rfl)
    hg_tail

set_option maxHeartbeats 2500000 in
/-- Direct Borel-Cantelli a.e. convergence for `mixedAlongNorm` (works for any `c.cut ≥ 0`,
without requiring `2 ≤ c.cut`). -/
theorem mixedAlong_ae_tendsto_zero (x : FloerOperatorDatum) (c : FloerNormChoice x.raw)
    (m : ℕ) (b₀ : Bool) (f : ℕ → FloerAlong x.raw)
    (hf : ∀ n, f n ∈ mixedAlongSet x.raw c m b₀)
    (hn : ∀ n, mixedAlongNorm c m x.raw.δ b₀ (f n) ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  let P : PlaneCoord → Prop := fun y => Tendsto (fun n => f n y) atTop (𝓝 0)
  have hnonneg : ∀ n j, 0 ≤ chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (f n)) :=
    fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have htnonneg : ∀ n b, 0 ≤ floerTailNorm m (mixedEndWeight x.raw.δ b₀ b) c.cut
      (x.raw.tubeExpr b (c.tube b) (f n)) := fun _ _ => ENNReal.toReal_nonneg
  -- 1. Patch convergence
  have hpatch : ∀ j : Fin c.m, ∀ᵐ y : PlaneCoord, y ∈ (c.patch j).region → P y := by
    intro j
    set Q := c.patch j
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    have hcomp : ∀ i : Fin Q.dim, ∀ᵐ y ∂(volume.restrict Q.region),
        Tendsto (fun n => Q.expr (f n) y i) atTop (𝓝 0) := by
      intro i
      choose G hG using fun n => (hf n).2.1 Q i
      have he : ∀ n, (fun y => Q.expr (f n) y i) =ᵐ[volume.restrict Q.region] G n (0, 0) :=
        fun n => (hG n (0, 0) h00).1
      have hsq_le : ∀ n, ∫⁻ y in Q.region, ENNReal.ofReal ((G n (0, 0) y) ^ 2) ≤
          ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
        intro n
        have hle_sum : chartSobolevNorm Q.region m 2 (fun y => Q.expr (f n) y i) ≤ (1 / 2 : ℝ) ^ n := by
          have h1 : chartSobolevNorm Q.region m 2 (fun y => Q.expr (f n) y i) ≤
              chartSobolevNormVec Q.region m 2 (Q.expr (f n)) :=
            Finset.single_le_sum (f := fun i' => chartSobolevNorm Q.region m 2 (fun y => Q.expr (f n) y i'))
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
          have h2 : chartSobolevNormVec Q.region m 2 (Q.expr (f n)) ≤
              ∑ j', chartSobolevNormVec (c.patch j').region m 2 ((c.patch j').expr (f n)) :=
            Finset.single_le_sum (f := fun j' => chartSobolevNormVec (c.patch j').region m 2 ((c.patch j').expr (f n)))
              (fun j' _ => hnonneg n j') (Finset.mem_univ j)
          have h3 : ∑ j', chartSobolevNormVec (c.patch j').region m 2 ((c.patch j').expr (f n)) ≤
              mixedAlongNorm c m x.raw.δ b₀ (f n) :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => htnonneg n b)
          exact h1.trans (h2.trans (h3.trans (hn n)))
        have hpow_fin : chartJetNormPow Q.region m 2 (G n) < ⊤ := by
          rw [jetPow_eq]
          exact ENNReal.sum_lt_top.2 fun ab hab => sq_finite (hG n ab hab).2
        have hinf_eq : chartSobolevENorm Q.region m 2 (fun y => Q.expr (f n) y i) =
            (chartJetNormPow Q.region m 2 (G n)) ^ (1 / ENNReal.toReal 2) :=
          le_antisymm (enorm_le_jet (hG n)) (by
            unfold chartSobolevENorm chartSobolevNormPow
            exact ENNReal.rpow_le_rpow (le_iInf₂ fun G' hG' => by
              unfold chartJetNormPow
              refine Finset.sum_le_sum fun ab hab => ?_
              refine (lintegral_congr_ae ?_).le
              have huniq := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                Q.isOpen_region (chartDirectionWord ab) _ _ _ (hG n ab hab).1 (hG' ab hab).1
              filter_upwards [huniq] with y hy; rw [hy]) (by norm_num))
        have hen_le : chartSobolevENorm Q.region m 2 (fun y => Q.expr (f n) y i) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          have hlt : chartSobolevENorm Q.region m 2 (fun y => Q.expr (f n) y i) < ⊤ := by
            rw [hinf_eq]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hpow_fin.ne
          exact (ENNReal.le_ofReal_iff_toReal_le hlt.ne (by positivity)).2 hle_sum
        have hpow_le : chartJetNormPow Q.region m 2 (G n) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
          rw [hinf_eq] at hen_le
          have h2r : ENNReal.toReal 2 = 2 := by norm_num
          rw [h2r] at hen_le
          have hsq := ENNReal.rpow_le_rpow hen_le (show (0 : ℝ) ≤ 2 by norm_num)
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hsq
          have hrhs : (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ (2 : ℝ) =
              ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ← ENNReal.ofReal_pow (by positivity)]
          exact hsq.trans_eq hrhs
        calc ∫⁻ y in Q.region, ENNReal.ofReal ((G n (0, 0) y) ^ 2)
            = ∫⁻ y in Q.region, (‖G n (0, 0) y‖₊ : ℝ≥0∞) ^ ENNReal.toReal 2 := by
                refine lintegral_congr fun y => ?_
                rw [show ENNReal.toReal 2 = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
                  ← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
                congr 1; ext; simp [Real.norm_eq_abs, sq_abs]
          _ ≤ chartJetNormPow Q.region m 2 (G n) :=
                Finset.single_le_sum (f := fun ab => ∫⁻ y in Q.region, (‖G n ab y‖₊ : ℝ≥0∞) ^ ENNReal.toReal 2)
                  (fun _ _ => zero_le _) h00
          _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := hpow_le
      have haesm_q : ∀ n, AEMeasurable (fun y => ENNReal.ofReal ((G n (0, 0) y) ^ 2))
          (volume.restrict Q.region) := fun n =>
        ((hG n (0, 0) h00).2.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      have htsum_lt : ∫⁻ y in Q.region, ∑' n, ENNReal.ofReal ((G n (0, 0) y) ^ 2) < ⊤ := by
        rw [lintegral_tsum haesm_q]
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hsq_le) ?_
        have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) := by
          have : (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) = fun n => (1 / 4 : ℝ) ^ n := by
            funext n; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hgeom]
        exact ENNReal.ofReal_lt_top
      have hae_fin := ae_lt_top' (AEMeasurable.ennreal_tsum haesm_q) htsum_lt.ne
      filter_upwards [hae_fin, ae_all_iff.2 he] with y hy hey
      have hsum_r : Summable (fun n => (G n (0, 0) y) ^ 2) :=
        (ENNReal.summable_toReal hy.ne).congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
      have ht0 : Tendsto (fun n => (G n (0, 0) y) ^ 2) atTop (𝓝 0) := hsum_r.tendsto_atTop_zero
      have habs0 : Tendsto (fun n => |G n (0, 0) y|) atTop (𝓝 0) := by
        have hsq := (Real.continuous_sqrt.tendsto 0).comp ht0
        rw [Real.sqrt_zero] at hsq
        exact hsq.congr fun n => Real.sqrt_sq_eq_abs _
      have hG0 : Tendsto (fun n => G n (0, 0) y) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using habs0)
      exact hG0.congr fun n => (hey n).symm
    have hall : ∀ᵐ y ∂(volume.restrict Q.region), P y := by
      filter_upwards [ae_all_iff.2 hcomp, ae_restrict_mem Q.isOpen_region.measurableSet]
        with y hy hmem
      have hsrc : x.raw.liftMap y ∈ (extChartAt x.raw.target.I Q.base).source :=
        Q.inPatch (subset_closure hmem)
      let M : x.raw.target.E →L[ℝ] x.raw.target.E :=
        mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Q.base).symm
          (extChartAt x.raw.target.I Q.base (x.raw.liftMap y))
      have h1 : Tendsto (fun n => Q.expr (f n) y) atTop (𝓝 0) := tendsto_pi_nhds.2 hy
      have h3 := (M.continuous.comp Q.frame.symm.continuous).tendsto (0 : Fin Q.dim → ℝ)
      rw [Function.comp_apply, map_zero, map_zero] at h3
      exact (h3.comp h1).congr fun n => by
        simp only [Function.comp_apply, FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply]
        exact FloerBridge.mfderiv_chart_inv (I := x.raw.target.I) Q.base hsrc (f n y)
    exact (ae_restrict_iff' Q.isOpen_region.measurableSet).1 hall
  -- 2. End convergence
  have htail : ∀ b : Bool, ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut → P (reflectAt b y) := by
    intro b
    set A := c.tube b
    set w_b : ℝ := mixedEndWeight x.raw.δ b₀ b
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    choose G hG hGf using fun n => (hf n).2.2 b
    have hper : ∀ᵐ y : PlaneCoord, y ∈ endPeriod c.cut →
        ∀ i, Tendsto (fun n => G n i (0, 0) y) atTop (𝓝 0) := by
      have hcomp : ∀ i : Fin A.n, ∀ᵐ y ∂(volume.restrict (endPeriod c.cut)),
          Tendsto (fun n => G n i (0, 0) y) atTop (𝓝 0) := by
        intro i
        have hsq_le : ∀ n, ∫⁻ y in endPeriod c.cut,
            ENNReal.ofReal ((G n i (0, 0) y) ^ 2 * Real.exp (2 * w_b * y 1)) ≤
            ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
          intro n
          have hnorm_le : floerTailNorm m w_b c.cut (x.raw.tubeExpr b A (f n)) ≤ (1 / 2 : ℝ) ^ n := by
            have h1 : floerTailNorm m w_b c.cut (x.raw.tubeExpr b A (f n)) ≤
                ∑ b' : Bool, floerTailNorm m (mixedEndWeight x.raw.δ b₀ b') c.cut
                  (x.raw.tubeExpr b' (c.tube b') (f n)) :=
              Finset.single_le_sum (f := fun b' => floerTailNorm m (mixedEndWeight x.raw.δ b₀ b') c.cut
                (x.raw.tubeExpr b' (c.tube b') (f n))) (fun b' _ => htnonneg n b') (Finset.mem_univ b)
            exact h1.trans ((le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hnonneg n j)).trans (hn n))
          have hjet_eq : floerTailNorm m w_b c.cut (x.raw.tubeExpr b (c.tube b) (f n)) =
              ((floerTailJetPow m w_b c.cut (G n)) ^ (1 / 2 : ℝ)).toReal := by
            unfold floerTailNorm
            congr 2
            exact le_antisymm (iInf₂_le (G n) (hG n)) (le_iInf₂ fun G' hG' => by
              unfold floerTailJetPow
              refine Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun ab hab => ?_
              refine (lintegral_congr_ae ?_).le
              have huniq := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                (Seminorm.isOpen_endStrip' c.cut) (chartDirectionWord ab) _ _ _ (hG n i' ab hab).1 (hG' i' ab hab).1
              filter_upwards [ae_restrict_endPeriod_of_endStrip c.cut huniq] with y hy
              rw [hy])
          have hrpow_lt : (floerTailJetPow m w_b c.cut (G n)) ^ (1 / 2 : ℝ) < ⊤ :=
            ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hGf n).ne
          have hrpow_le : (floerTailJetPow m w_b c.cut (G n)) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            (ENNReal.le_ofReal_iff_toReal_le hrpow_lt.ne (by positivity)).2 (hjet_eq ▸ hnorm_le)
          have hsum_le : floerTailJetPow m w_b c.cut (G n) ≤
              ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
            have hsq := ENNReal.rpow_le_rpow hrpow_le (show (0 : ℝ) ≤ 2 by norm_num)
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hsq
            have hrhs : (ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ^ (2 : ℝ) =
                ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (by positivity)]
            exact hsq.trans_eq hrhs
          refine le_trans ?_ hsum_le
          unfold floerTailJetPow
          refine le_trans (Finset.single_le_sum
            (f := fun ab => ∫⁻ y in endPeriod c.cut, ENNReal.ofReal ((G n i ab y) ^ 2 * Real.exp (2 * w_b * y 1)))
            (fun _ _ => zero_le _) h00) ?_
          exact Finset.single_le_sum
            (f := fun i' : Fin (c.tube b).n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c.cut, ENNReal.ofReal ((G n i' ab y) ^ 2 * Real.exp (2 * w_b * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
        have haesm : ∀ n, AEMeasurable (fun y => ENNReal.ofReal ((G n i (0, 0) y) ^ 2 * Real.exp (2 * w_b * y 1)))
            (volume.restrict (endPeriod c.cut)) := fun n => by
          have h1 : AEMeasurable (fun y => (G n i (0, 0) y) ^ 2) (volume.restrict (endPeriod c.cut)) :=
            ((hG n i (0, 0) h00).2.2.mono_measure (restrict_endPeriod_le_endStrip c.cut)).aemeasurable.pow_const 2
          have h2 : Continuous (fun y : PlaneCoord => Real.exp (2 * w_b * y 1)) :=
            Real.continuous_exp.comp (continuous_const.mul cont1)
          exact (h1.mul h2.aemeasurable).ennreal_ofReal
        have htsum_lt : ∫⁻ y in endPeriod c.cut,
            ∑' n, ENNReal.ofReal ((G n i (0, 0) y) ^ 2 * Real.exp (2 * w_b * y 1)) < ⊤ := by
          rw [lintegral_tsum haesm]
          refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hsq_le) ?_
          have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) := by
            have : (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) = fun n => (1 / 4 : ℝ) ^ n := by
              funext n; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [this]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hgeom]
          exact ENNReal.ofReal_lt_top
        have hae_fin := ae_lt_top' (AEMeasurable.ennreal_tsum haesm) htsum_lt.ne
        filter_upwards [hae_fin] with y hy
        have hsum_r : Summable (fun n => (G n i (0, 0) y) ^ 2 * Real.exp (2 * w_b * y 1)) :=
          (ENNReal.summable_toReal hy.ne).congr fun n =>
            ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        have ht0 := (hsum_r.tendsto_atTop_zero.mul_const (Real.exp (-(2 * w_b * y 1))))
        rw [zero_mul] at ht0
        have ht0' : Tendsto (fun n => (G n i (0, 0) y) ^ 2) atTop (𝓝 0) :=
          ht0.congr fun n => by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        have habs0 : Tendsto (fun n => |G n i (0, 0) y|) atTop (𝓝 0) := by
          have hsq := (Real.continuous_sqrt.tendsto 0).comp ht0'
          rw [Real.sqrt_zero] at hsq
          exact hsq.congr fun n => Real.sqrt_sq_eq_abs _
        exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using habs0)
      exact (ae_restrict_iff' (measurableSet_endPeriod c.cut)).1 (ae_all_iff.2 hcomp)
    have hshift : ∀ᵐ y : PlaneCoord, ∀ k : ℤ,
        y + (k : ℝ) • planeDir 0 ∈ endPeriod c.cut →
        ∀ i, Tendsto (fun n => G n i (0, 0) (y + (k : ℝ) • planeDir 0)) atTop (𝓝 0) :=
      ae_all_iff.2 fun k => Seminorm.ae_shift ((k : ℝ) • planeDir 0) hper
    have hval : ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut →
        ∀ n i, x.raw.tubeExpr b A (f n) y i = G n i (0, 0) y := by
      refine (ae_restrict_iff' (Seminorm.isOpen_endStrip' c.cut).measurableSet).1 ?_
      exact ae_all_iff.2 fun n => ae_all_iff.2 fun i => (hG n i (0, 0) h00).1
    filter_upwards [hshift, hval] with y hs hv hy
    set k_z : ℤ := -⌊y 0⌋
    set w := y + (k_z : ℝ) • planeDir 0
    have hw0 : w 0 = Int.fract (y 0) := by simp [w, k_z, planeDir, Int.fract, sub_eq_add_neg]
    have hw1 : w 1 = y 1 := by simp [w, planeDir]
    have hmem : w ∈ endPeriod c.cut :=
      ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ Int.fract_lt_one _, hw1 ▸ le_of_lt hy⟩
    have hG0 := hs k_z hmem
    have hGy : ∀ n i, G n i (0, 0) w = G n i (0, 0) y := fun n i => by
      have hp := (hG n i (0, 0) h00).2.1.zsmul k_z y
      rwa [← Int.cast_smul_eq_zsmul ℝ] at hp
    have htube : Tendsto (fun n => x.raw.tubeExpr b A (f n) y) atTop (𝓝 0) :=
      tendsto_pi_nhds.2 fun i => (hG0 i).congr fun n => by rw [hGy n i, hv hy n i]
    have hin : x.raw.map.outward b y ∈ A.image (y 0 : FloerTime) := c.inTube b y (le_of_lt hy)
    let M : (Fin A.n → ℝ) →L[ℝ] x.raw.target.E :=
      mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
        (A.log (y 0 : FloerTime) (x.raw.map.outward b y))
    have h3 := M.continuous.tendsto (0 : Fin A.n → ℝ)
    rw [map_zero] at h3
    exact (h3.comp htube).congr fun n => by
      exact mfderiv_tube_exp_log A (y 0 : FloerTime) hin (f n (reflectAt b y))
  -- 3. Combine compact core + two ends
  have hpos : ∀ᵐ y : PlaneCoord, c.cut < y 1 → P y := by
    filter_upwards [htail true] with y hy h; simpa [reflectAt] using hy h
  have hneg : ∀ᵐ y : PlaneCoord, y 1 < -c.cut → P y := by
    have href : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
      ext j; fin_cases j <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
    have h1 := refl1.measurePreserving.quasiMeasurePreserving.ae (htail false)
    filter_upwards [h1] with y hy h
    have hmem : refl1 y ∈ endStrip c.cut := by show c.cut < refl1 y 1; rw [refl1_one]; linarith
    have := hy hmem
    rw [href, refl1_refl1] at this
    exact this
  have hperiod : ∀ᵐ y : PlaneCoord, ∀ (k_z : ℤ) (n : ℕ),
      f n (y + (k_z : ℝ) • planeDir 0) = f n y := by
    have h1 : ∀ᵐ y : PlaneCoord, ∀ n, f n (y + planeDir 0) = f n y :=
      ae_all_iff.2 fun n => (hf n).1
    refine ae_all_iff.2 fun k_z => ?_
    have h2 := fun n => Bound.Compact.Core.Shift.periodicAE_zsmul (hf n).1 k_z
    filter_upwards [ae_all_iff.2 h2] with y hy n
    simpa only [← Int.cast_smul_eq_zsmul ℝ] using hy n
  have hcompact : ∀ᵐ y : PlaneCoord, |y 1| ≤ c.cut → P y := by
    have hU : ∀ᵐ y : PlaneCoord, y ∈ ⋃ j, (c.patch j).region → P y := by
      filter_upwards [ae_all_iff.2 hpatch] with y hy h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h; exact hy j hj
    have hshift : ∀ᵐ y : PlaneCoord, ∀ k_z : ℤ,
        y + (k_z : ℝ) • planeDir 0 ∈ ⋃ j, (c.patch j).region → P (y + (k_z : ℝ) • planeDir 0) :=
      ae_all_iff.2 fun k_z => Seminorm.ae_shift ((k_z : ℝ) • planeDir 0) hU
    filter_upwards [hshift, hperiod] with y hs hp hy
    set k_z : ℤ := -⌊y 0⌋
    set w := y + (k_z : ℝ) • planeDir 0
    have hw0 : w 0 = Int.fract (y 0) := by simp [w, k_z, planeDir, Int.fract, sub_eq_add_neg]
    have hw1 : w 1 = y 1 := by simp [w, planeDir]
    have hmem : w ∈ ⋃ j, (c.patch j).region :=
      c.covers ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ (Int.fract_lt_one _).le, hw1 ▸ hy⟩
    exact (hs k_z hmem).congr fun n => hp k_z n
  filter_upwards [hpos, hneg, hcompact] with y h1 h3 h4
  by_cases hy1 : c.cut < y 1
  · exact h1 hy1
  by_cases hy2 : y 1 < -c.cut
  · exact h3 hy2
  exact h4 (abs_le.2 ⟨not_lt.1 hy2, not_lt.1 hy1⟩)

end TailAndAEHelpers

/-! ### 5. Representative formulas for `CutY₁`, `CutY₂`, `GlueY₁`, `GlueY₂` -/

section CutGlueReps

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- `∂_s`-component of `CutY₁` on `m₁` (shift `+L`, supported on `z 1 + L ≥ -1`). -/
def cutY1Snd (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  if 1 ≤ z 1 + L then η (z + !₂[0, L]) (planeDir 1)
  else if z 1 + L ≤ -1 then 0
  else tubeTransport A d.glued.stage.includeData.1.raw.liftMap m₁.stage.includeData.1.raw.liftMap
    (fun s => floerStep (s + L)) L (fun w => η w (planeDir 1)) z

/-- Representative of `CutY₁` as an `m₁`-antilinear `(0, 1)`-form. -/
def cutY1Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) :
    FloerForms m₁.stage.includeData.1.raw :=
  antiForm m₁.stage.includeData.1
    (fun w => -(jField m₁.stage.includeData.1.raw (cutY1Snd d A L η) w))

/-- `∂_s`-component of `CutY₂` on `m₂` (shift `-L`, supported on `z 1 - L ≤ 1`). -/
def cutY2Snd (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  if z 1 - L ≤ -1 then η (z - !₂[0, L]) (planeDir 1)
  else if 1 ≤ z 1 - L then 0
  else tubeTransport A d.glued.stage.includeData.1.raw.liftMap m₂.stage.includeData.1.raw.liftMap
    (fun s => 1 - floerStep (s - L)) (-L) (fun w => η w (planeDir 1)) z

/-- Representative of `CutY₂` as an `m₂`-antilinear `(0, 1)`-form. -/
def cutY2Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) :
    FloerForms m₂.stage.includeData.1.raw :=
  antiForm m₂.stage.includeData.1
    (fun w => -(jField m₂.stage.includeData.1.raw (cutY2Snd d A L η) w))

/-- `∂_s`-component of `GlueY₁` on `d.glued` (shift `-L`, cutoff `smoothTransition (s + 2)`). -/
def glueY1Snd (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₁ : FloerForms m₁.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  if 1 ≤ z 1 then η₁ (z - !₂[0, L]) (planeDir 1)
  else if z 1 ≤ -2 then 0
  else tubeTransport A m₁.stage.includeData.1.raw.liftMap d.glued.stage.includeData.1.raw.liftMap
    (fun s => Real.smoothTransition (s + 2)) (-L) (fun w => η₁ w (planeDir 1)) z

/-- Representative of `GlueY₁` as a `d.glued`-antilinear `(0, 1)`-form. -/
def glueY1Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₁ : FloerForms m₁.stage.includeData.1.raw) :
    FloerForms d.glued.stage.includeData.1.raw :=
  antiForm d.glued.stage.includeData.1
    (fun w => -(jField d.glued.stage.includeData.1.raw (glueY1Snd d A L η₁) w))

/-- `∂_s`-component of `GlueY₂` on `d.glued` (shift `+L`, cutoff `smoothTransition (2 - s)`). -/
def glueY2Snd (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₂ : FloerForms m₂.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  if z 1 ≤ -1 then η₂ (z + !₂[0, L]) (planeDir 1)
  else if 2 ≤ z 1 then 0
  else tubeTransport A m₂.stage.includeData.1.raw.liftMap d.glued.stage.includeData.1.raw.liftMap
    (fun s => Real.smoothTransition (2 - s)) L (fun w => η₂ w (planeDir 1)) z

/-- Representative of `GlueY₂` as a `d.glued`-antilinear `(0, 1)`-form. -/
def glueY2Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₂ : FloerForms m₂.stage.includeData.1.raw) :
    FloerForms d.glued.stage.includeData.1.raw :=
  antiForm d.glued.stage.includeData.1
    (fun w => -(jField d.glued.stage.includeData.1.raw (glueY2Snd d A L η₂) w))

private theorem antiForm_neg_jField_one (x : FloerOperatorDatum) (ξ : FloerAlong x.raw)
    (z : PlaneCoord) :
    antiForm x (fun w => -(jField x.raw ξ w)) z (planeDir 1) = ξ z := by
  rw [antiForm_one]
  change ((x.raw.path.J (z 1)).endo (x.raw.liftMap z))
    (-((x.raw.path.J (z 1)).endo (x.raw.liftMap z) (ξ z))) = ξ z
  rw [map_neg, (x.raw.path.J (z 1)).sq, neg_neg]

private theorem antiForm_neg_jField_add (x : FloerOperatorDatum) (ξ ζ : FloerAlong x.raw) :
    antiForm x (fun w => -(jField x.raw (fun u => ξ u + ζ u) w)) =
      antiForm x (fun w => -(jField x.raw ξ w)) + antiForm x (fun w => -(jField x.raw ζ w)) := by
  funext z; ext v
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply, antiForm, jField,
    ContinuousLinearMap.smulRight_apply, map_add, neg_add, smul_add]
  abel

private theorem antiForm_neg_jField_smul (x : FloerOperatorDatum) (r : ℝ) (ξ : FloerAlong x.raw) :
    antiForm x (fun w => -(jField x.raw (fun u => r • ξ u) w)) =
      r • antiForm x (fun w => -(jField x.raw ξ w)) := by
  funext z; ext v
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, antiForm, jField,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    map_neg, _root_.map_smul, smul_neg, smul_add]
  rw [smul_comm ((EuclideanSpace.proj (0 : Fin 2)) v) r,
    smul_comm ((EuclideanSpace.proj (1 : Fin 2)) v) r]

private theorem antiForm_neg_jField_eq_of_antilinear (x : FloerOperatorDatum)
    {η : FloerForms x.raw} {z : PlaneCoord}
    (hanti : ∀ v : PlaneCoord, η z (planeRot v) =
      -((x.raw.path.J (z 1)).endo (x.raw.liftMap z)) (η z v)) :
    antiForm x (fun w => -(jField x.raw (fun u => η u (planeDir 1)) w)) z = η z := by
  have h1 : η z (planeDir 1) = (x.raw.path.J (z 1)).endo (x.raw.liftMap z) (η z (planeDir 0)) := by
    have e : planeRot (planeDir 0) = -(planeDir 1) := by
      have h0 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
      have h1' : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
      rw [planeRot, h0, h1', zero_smul, one_smul, zero_sub]
    have ha := hanti (planeDir 0)
    rw [e, _root_.map_neg, neg_inj] at ha
    exact ha
  have h0 : -(jField x.raw (fun u => η u (planeDir 1)) z) = η z (planeDir 0) := by
    change -((x.raw.path.J (z 1)).endo (x.raw.liftMap z) (η z (planeDir 1))) = η z (planeDir 0)
    rw [h1, (x.raw.path.J (z 1)).sq, neg_neg]
  ext v
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  conv_rhs => rw [hv]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  show v 0 • (-(jField x.raw (fun u => η u (planeDir 1)) z)) +
      v 1 • jField x.raw (fun w => -(jField x.raw (fun u => η u (planeDir 1)) w)) z = _
  rw [h0]
  have hj1 : jField x.raw (fun w => -(jField x.raw (fun u => η u (planeDir 1)) w)) z =
      η z (planeDir 1) := by
    change (x.raw.path.J (z 1)).endo (x.raw.liftMap z)
      (-((x.raw.path.J (z 1)).endo (x.raw.liftMap z) (η z (planeDir 1)))) = η z (planeDir 1)
    rw [map_neg, (x.raw.path.J (z 1)).sq, neg_neg]
  rw [hj1]

private theorem cutY1Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η θ : FloerForms d.glued.stage.includeData.1.raw) :
    cutY1Rep d A L (η + θ) = cutY1Rep d A L η + cutY1Rep d A L θ := by
  have hsnd : cutY1Snd d A L (η + θ) = fun z => cutY1Snd d A L η z + cutY1Snd d A L θ z := by
    funext z; unfold cutY1Snd; split_ifs <;> simp [tubeTransport_add]
  unfold cutY1Rep; rw [hsnd]; exact antiForm_neg_jField_add _ _ _

private theorem cutY1Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) (c : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) :
    cutY1Rep d A L (c • η) = c • cutY1Rep d A L η := by
  have hsnd : cutY1Snd d A L (c • η) = fun z => c • cutY1Snd d A L η z := by
    funext z; unfold cutY1Snd; split_ifs <;> simp [tubeTransport_smul]
  unfold cutY1Rep; rw [hsnd]; exact antiForm_neg_jField_smul _ _ _

private theorem cutY2Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η θ : FloerForms d.glued.stage.includeData.1.raw) :
    cutY2Rep d A L (η + θ) = cutY2Rep d A L η + cutY2Rep d A L θ := by
  have hsnd : cutY2Snd d A L (η + θ) = fun z => cutY2Snd d A L η z + cutY2Snd d A L θ z := by
    funext z; unfold cutY2Snd; split_ifs <;> simp [tubeTransport_add]
  unfold cutY2Rep; rw [hsnd]; exact antiForm_neg_jField_add _ _ _

private theorem cutY2Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) (c : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) :
    cutY2Rep d A L (c • η) = c • cutY2Rep d A L η := by
  have hsnd : cutY2Snd d A L (c • η) = fun z => c • cutY2Snd d A L η z := by
    funext z; unfold cutY2Snd; split_ifs <;> simp [tubeTransport_smul]
  unfold cutY2Rep; rw [hsnd]; exact antiForm_neg_jField_smul _ _ _

private theorem glueY1Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η θ : FloerForms m₁.stage.includeData.1.raw) :
    glueY1Rep d A L (η + θ) = glueY1Rep d A L η + glueY1Rep d A L θ := by
  have hsnd : glueY1Snd d A L (η + θ) = fun z => glueY1Snd d A L η z + glueY1Snd d A L θ z := by
    funext z; unfold glueY1Snd; split_ifs <;> simp [tubeTransport_add]
  unfold glueY1Rep; rw [hsnd]; exact antiForm_neg_jField_add _ _ _

private theorem glueY1Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) (c : ℝ)
    (η : FloerForms m₁.stage.includeData.1.raw) :
    glueY1Rep d A L (c • η) = c • glueY1Rep d A L η := by
  have hsnd : glueY1Snd d A L (c • η) = fun z => c • glueY1Snd d A L η z := by
    funext z; unfold glueY1Snd; split_ifs <;> simp [tubeTransport_smul]
  unfold glueY1Rep; rw [hsnd]; exact antiForm_neg_jField_smul _ _ _

private theorem glueY2Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η θ : FloerForms m₂.stage.includeData.1.raw) :
    glueY2Rep d A L (η + θ) = glueY2Rep d A L η + glueY2Rep d A L θ := by
  have hsnd : glueY2Snd d A L (η + θ) = fun z => glueY2Snd d A L η z + glueY2Snd d A L θ z := by
    funext z; unfold glueY2Snd; split_ifs <;> simp [tubeTransport_add]
  unfold glueY2Rep; rw [hsnd]; exact antiForm_neg_jField_add _ _ _

private theorem glueY2Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) (c : ℝ)
    (η : FloerForms m₂.stage.includeData.1.raw) :
    glueY2Rep d A L (c • η) = c • glueY2Rep d A L η := by
  have hsnd : glueY2Snd d A L (c • η) = fun z => c • glueY2Snd d A L η z := by
    funext z; unfold glueY2Snd; split_ifs <;> simp [tubeTransport_smul]
  unfold glueY2Rep; rw [hsnd]; exact antiForm_neg_jField_smul _ _ _

/-- Helper: local `W^{m,2}` regularity on a single patch from three overlapping open `s`-regions:
`I_id` (shifted identity), `I_zero` (zero), and `I_tube` (tube transport). -/
theorem isLocalSobolev_three_region {q : FloerEnd T} (A : FloerTube q)
    {x_src x_dst : FloerOperatorDatum}
    (ht_s : x_src.raw.target = T) (ht_d : x_dst.raw.target = T)
    (hk : x_src.raw.k = x_dst.raw.k)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x_dst.raw.k)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c₀ : ℝ)
    (I_id I_zero I_tube : Set ℝ)
    (hI_id : IsOpen I_id) (hI_zero : IsOpen I_zero) (hI_tube : IsOpen I_tube)
    (hcover : ∀ s : ℝ, s ∈ I_id ∨ s ∈ I_zero ∨ s ∈ I_tube)
    (hu_id : ∀ y : PlaneCoord, y 1 ∈ I_id →
      (ht_d ▸ x_dst.raw.liftMap y : T.M) = (ht_s ▸ x_src.raw.liftMap (y + !₂[0, c₀]) : T.M))
    (hsrc_in : ∀ y : PlaneCoord, y 1 ∈ I_tube →
      (ht_s ▸ x_src.raw.liftMap (y + !₂[0, c₀]) : T.M) ∈ A.image (y 0 : FloerTime))
    (hdst_in : ∀ y : PlaneCoord, y 1 ∈ I_tube →
      (ht_d ▸ x_dst.raw.liftMap y : T.M) ∈ A.image (y 0 : FloerTime))
    {ξ f : PlaneCoord → T.E}
    (hξ : x_src.raw.IsLocalSobolev m (fun y => ht_s.symm ▸ ξ y))
    (hf_id : ∀ y : PlaneCoord, y 1 ∈ I_id → f y = ξ (y + !₂[0, c₀]))
    (hf_zero : ∀ y : PlaneCoord, y 1 ∈ I_zero → f y = 0)
    (hf_tube : ∀ y : PlaneCoord, y 1 ∈ I_tube →
      f y = tubeTransport A (fun u => ht_s ▸ x_src.raw.liftMap u)
        (fun u => ht_d ▸ x_dst.raw.liftMap u) ψ c₀ ξ y) :
    x_dst.raw.IsLocalSobolev m (fun y => ht_d.symm ▸ f y) := by
  cases x_src with | mk raw_s ws =>
  cases x_dst with | mk raw_d wd =>
  cases raw_s with | mk Ts ps qs paths maps ks δs sms =>
  cases raw_d with | mk Td pd qd pathd mapd kd δd smd =>
  dsimp only at ht_s ht_d hk hmk hu_id hsrc_in hdst_in hξ hf_id hf_zero hf_tube ⊢
  subst Ts; subst Td; subst kd
  dsimp only at hu_id hsrc_in hdst_in hξ hf_id hf_zero hf_tube ⊢
  set x_s : FloerOperatorDatum := ⟨⟨T, ps, qs, paths, maps, ks, δs, sms⟩, ws⟩
  set x_d : FloerOperatorDatum := ⟨⟨T, pd, qd, pathd, mapd, ks, δd, smd⟩, wd⟩
  intro P j
  refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z₀ hz₀ => ?_
  rcases hcover (z₀ 1) with h1 | h2 | h3
  · have hO : IsOpen {y : PlaneCoord | mapd.outward true y ∈ (extChartAt T.I P.base).source ∧ y 1 ∈ I_id} :=
      ((isOpen_extChartAt_source (I := T.I) P.base).preimage (outward_cont mapd true)).inter
        (hI_id.preimage cont1)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z₀ ⟨P.inPatch hz₀, h1⟩
    have hclos : closedBall z₀ (r / 2) ⊆
        {y : PlaneCoord | mapd.outward true y ∈ (extChartAt T.I P.base).source ∧ y 1 ∈ I_id} :=
      (closedBall_subset_ball (by linarith)).trans hsub
    let B_s : Set PlaneCoord := ball (z₀ + !₂[0, c₀]) (r / 2)
    have hB_s_cl : closure B_s ⊆ closedBall (z₀ + !₂[0, c₀]) (r / 2) := closure_ball_subset_closedBall
    have hB_s_comp : IsCompact (closure B_s) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hB_s_cl
    let P_s : FloerPatch x_s.raw :=
      { base := P.base, dim := P.dim, frame := P.frame, region := B_s,
        isOpen_region := isOpen_ball, isCompact_closure := hB_s_comp,
        inPatch := fun y hy => by
          have hmem : y - !₂[0, c₀] ∈ closedBall z₀ (r / 2) := by
            have h2' := hB_s_cl hy
            rw [mem_closedBall, dist_eq_norm] at h2' ⊢
            rwa [show y - !₂[0, c₀] - z₀ = y - (z₀ + !₂[0, c₀]) by abel]
          have h3' := hclos hmem
          have hu : mapd.outward true (y - !₂[0, c₀]) = maps.outward true y := by
            have h := hu_id (y - !₂[0, c₀]) h3'.2
            rw [sub_add_cancel] at h
            exact h
          change maps.outward true y ∈ (extChartAt T.I P.base).source
          rw [← hu]; exact h3'.1 }
    have hshift_pre : (fun y : PlaneCoord => y + !₂[0, c₀]) ⁻¹' B_s = ball z₀ (r / 2) := by
      ext y; simp [B_s, mem_ball, dist_eq_norm]
    have hsob : IsChartSobolev (ball z₀ (r / 2)) m 2 (fun y => P_s.expr ξ (y + !₂[0, c₀]) j) := by
      have h := FloerLinearization.Continuity.Operator.Tail.sob_shift isOpen_ball (!₂[0, c₀]) (hξ P_s j)
      rwa [hshift_pre] at h
    refine ⟨ball z₀ (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
    obtain ⟨G, hG⟩ := hsob
    refine ⟨G, fun ab hab => ⟨word_congr_left ?_ _ _ (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyI : y 1 ∈ I_id := (hclos (ball_subset_closedBall hy)).2
    have hu : mapd.outward true y = maps.outward true (y + !₂[0, c₀]) := hu_id y hyI
    simp only [FloerPatch.expr, P_s, FloerCylinderInput.liftMap]
    rw [hu, hf_id y hyI]
  · have hO : IsOpen {y : PlaneCoord | y 1 ∈ I_zero} := hI_zero.preimage cont1
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z₀ h2
    refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, ?_⟩
    have h0 : IsChartSobolev (ball z₀ r) m 2 (fun _ => (0 : ℝ)) := by
      refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, Memℒp.zero⟩⟩
      change chartWeakDerivWord (ball z₀ r) (chartDirectionWord ab) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
      clear * -
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons v w ih => exact ⟨fun _ => 0, ih, Seminorm.weakDeriv_zero _ v⟩
    obtain ⟨G, hG⟩ := h0
    refine ⟨G, fun ab hab => ⟨word_congr_left ?_ _ _ (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    simp only [FloerPatch.expr, hf_zero y (hsub hy), map_zero, Pi.zero_apply]
  · obtain ⟨V, hVo, hzV, hV⟩ := tubeTransport_local_ball A (x_src := x_s) (x_dst := x_d) rfl rfl rfl hm hmk ψ hψ c₀
      hI_tube hsrc_in hdst_in hξ P z₀ hz₀ h3
    have hV' : IsOpen (V ∩ {y : PlaneCoord | y 1 ∈ I_tube}) := hVo.inter (hI_tube.preimage cont1)
    refine ⟨V ∩ {y : PlaneCoord | y 1 ∈ I_tube}, hV', ⟨hzV, h3⟩, ?_⟩
    have hres := FloerBridge.sob_restrict hVo hV' inter_subset_left (hV j)
    obtain ⟨G, hG⟩ := hres
    refine ⟨G, fun ab hab => ⟨word_congr_left ?_ _ _ (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem hV'.measurableSet] with y hy
    simp only [FloerPatch.expr]
    rw [hf_tube y hy.2]

end CutGlueReps

/-! ### 6. Bundled `GluingCutData` and existence theorem -/

/-- Bundled neck cut-off `CutY` and gluing `GlueY` maps with `GlueY ∘ CutY = id`. -/
structure GluingCutData
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂) where
  CutY : d.glued.Y →L[ℝ] P₁.Y₀ × P₂.Y₀
  GlueY : P₁.Y₀ × P₂.Y₀ →L[ℝ] d.glued.Y
  glue_cut : ∀ y : d.glued.Y, GlueY (CutY y) = y
  cut_rep : ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    d.glued.tgt.rel y η → IsNeckCutRep d A L P₁ P₂ η (CutY y).1 (CutY y).2

section BuildCutGlue

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private theorem periodicAE_of_snd_periodic {x : FloerOperatorDatum} {ξ : FloerAlong x.raw}
    (hper : IsPeriodicAE ξ) :
    IsPeriodicAE (antiForm x (fun w => -(jField x.raw ξ w))) := by
  filter_upwards [hper] with z hz
  ext v
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  have h2 : x.raw.liftMap (z + planeDir 0) = x.raw.liftMap z := by
    show x.raw.map.u (((z + planeDir 0) 0 : FloerTime), (z + planeDir 0) 1) =
      x.raw.map.u ((z 0 : FloerTime), z 1)
    have h0 : ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
      have : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
      have h1_zero : ((1 : ℝ) : FloerTime) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
      rw [this, AddCircle.coe_add, h1_zero, add_zero]
    rw [h0, h1]
  show v 0 • (-((x.raw.path.J ((z + planeDir 0) 1)).endo (x.raw.liftMap (z + planeDir 0)) (ξ (z + planeDir 0)))) +
      v 1 • ((x.raw.path.J ((z + planeDir 0) 1)).endo (x.raw.liftMap (z + planeDir 0))
        (-((x.raw.path.J ((z + planeDir 0) 1)).endo (x.raw.liftMap (z + planeDir 0)) (ξ (z + planeDir 0))))) =
    v 0 • (-((x.raw.path.J (z 1)).endo (x.raw.liftMap z) (ξ z))) +
      v 1 • ((x.raw.path.J (z 1)).endo (x.raw.liftMap z)
        (-((x.raw.path.J (z 1)).endo (x.raw.liftMap z) (ξ z))))
  rw [h1, h2, hz]

private theorem tubeTransport_periodic_ae {q : FloerEnd T} (A : FloerTube q)
    {u_src u_dst : PlaneCoord → T.M}
    (hu_s : Function.Periodic u_src (planeDir 0))
    (hu_d : Function.Periodic u_dst (planeDir 0))
    (ψ : ℝ → ℝ) (c₀ : ℝ) {ξ : PlaneCoord → T.E} (hper : IsPeriodicAE ξ) :
    IsPeriodicAE (tubeTransport A u_src u_dst ψ c₀ ξ) := by
  have hsh := (measurePreserving_add_right volume !₂[0, c₀]).quasiMeasurePreserving.ae hper
  filter_upwards [hsh] with z hz
  have h0 : ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
    have : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
    have h1_zero : ((1 : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
    rw [this, AddCircle.coe_add, h1_zero, add_zero]
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  have hcomm : z + planeDir 0 + !₂[0, c₀] = (z + !₂[0, c₀]) + planeDir 0 := by abel
  unfold tubeTransport
  rw [h0, h1, hcomm, hu_s, hu_d, hz]

private theorem liftMap_periodic (x : FloerOperatorDatum) :
    Function.Periodic x.raw.liftMap (planeDir 0) := fun z => by
  show x.raw.map.u (((z + planeDir 0) 0 : FloerTime), (z + planeDir 0) 1) =
    x.raw.map.u ((z 0 : FloerTime), z 1)
  have h0 : ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
    have : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
    have h1_zero : ((1 : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
    rw [this, AddCircle.coe_add, h1_zero, add_zero]
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  rw [h0, h1]

/-- Closed-graph continuity criterion for a linear map `L : E₁ →ₗ[ℝ] E₂` between Banach spaces
from a.e. pointwise convergence of form representatives. -/
private theorem continuous_of_ae_pointwise
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {x₁ x₂ : FloerOperatorDatum}
    (L : E₁ →ₗ[ℝ] E₂)
    (rel₁ : E₁ → FloerForms x₁.raw → Prop) (rel₂ : E₂ → FloerForms x₂.raw → Prop)
    (hrep₁ : ∀ u, ∃ η, rel₁ u η) (hrep₂ : ∀ v, ∃ ζ, rel₂ v ζ)
    (hsub₂ : ∀ u v η ζ, rel₂ u η → rel₂ v ζ → rel₂ (u - v) (η - ζ))
    (hae₁ : ∀ (a : ℕ → E₁) (η : ℕ → FloerForms x₁.raw),
      (∀ n, rel₁ (a n) (η n)) → (∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) →
      ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => η n y (planeDir dir)) atTop (𝓝 0))
    (hae₂ : ∀ (b : ℕ → E₂) (ζ : ℕ → FloerForms x₂.raw),
      (∀ n, rel₂ (b n) (ζ n)) → (∀ n, ‖b n‖ ≤ (1 / 2 : ℝ) ^ n) →
      ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => ζ n y (planeDir dir)) atTop (𝓝 0))
    (hzero₂ : ∀ (v : E₂) (ζ : FloerForms x₂.raw), rel₂ v ζ →
      (∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, ζ y (planeDir dir) = 0) → v = 0)
    (opRep : FloerForms x₁.raw → FloerForms x₂.raw)
    (hop : ∀ u η, rel₁ u η → rel₂ (L u) (opRep η))
    (hpt : ∀ (η : ℕ → FloerForms x₁.raw),
      (∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => η n y (planeDir dir)) atTop (𝓝 0)) →
      ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => opRep (η n) y (planeDir dir)) atTop (𝓝 0)) :
    Continuous L := by
  refine LinearMap.continuous_of_seq_closed_graph L fun u w y hu hy => ?_
  have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub_const w
  set z : E₂ := y - L w
  have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
    have : (fun n => L (u n - w)) = fun n => (L ∘ u) n - L w := by
      funext n; exact map_sub L (u n) w
    rw [this]; exact hy.sub_const (L w)
  have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
      ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
    ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
  obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually hev
  choose η hη using fun n => hrep₁ (u (φ n) - w)
  obtain ⟨ζ, hζ⟩ := hrep₂ z
  have hη0 := hae₁ (fun n => u (φ n) - w) η hη (fun n => (hφ n).1)
  have hop0 := hpt η hη0
  have hdiff0 := hae₂ (fun n => L (u (φ n) - w) - z) (fun n => opRep (η n) - ζ)
    (fun n => hsub₂ _ _ _ _ (hop _ _ (hη n)) hζ) (fun n => (hφ n).2)
  have hζ0 : ∀ dir : Fin 2, ∀ᵐ y' : PlaneCoord, ζ y' (planeDir dir) = 0 := fun dir => by
    filter_upwards [hop0 dir, hdiff0 dir] with y' h1 h2
    have hsub' : (fun n => (opRep (η n) - ζ) y' (planeDir dir)) =
        fun n => opRep (η n) y' (planeDir dir) - ζ y' (planeDir dir) := rfl
    rw [hsub'] at h2
    have hnorm1 : Tendsto (fun n => ‖opRep (η n) y' (planeDir dir) - ζ y' (planeDir dir)‖) atTop (𝓝 ‖-(ζ y' (planeDir dir))‖) := by
      have h1' := (h1.sub_const (ζ y' (planeDir dir))).norm
      simpa only [zero_sub] using h1'
    have hnorm2 : Tendsto (fun n => ‖opRep (η n) y' (planeDir dir) - ζ y' (planeDir dir)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using h2.norm
    have hlim := real_tendsto_unique hnorm1 hnorm2
    rw [norm_neg, norm_eq_zero] at hlim
    exact hlim
  have hz0 : z = 0 := hzero₂ z ζ hζ hζ0
  exact sub_eq_zero.mp hz0

private theorem target_ae_tendsto_zero {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)
    (a : ℕ → Y) (η : ℕ → FloerForms x.raw)
    (hrel : ∀ n, mt.rel (a n) (η n)) (hbd : ∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => η n y (planeDir dir)) atTop (𝓝 0) := fun dir => by
  refine (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
    (fun n y => η n y (planeDir dir))
    (fun n => by
      have hm := mt.isRealization.rep_mem _ _ (hrel n)
      exact ⟨hm.1.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy,
        (hm.2.2 dir).1, (hm.2.2 dir).2⟩)
    (fun n => by
      have h1 : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η n y (planeDir dir)) ≤
          mt.choice.targetNorm (η n) :=
        Finset.single_le_sum (f := fun d' : Fin 2 =>
          mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η n y (planeDir d')))
          (fun _ _ => FloerModels.alongNorm_nonneg _) (Finset.mem_univ dir)
      rw [← mt.isRealization.norm_rep _ _ (hrel n)] at h1
      exact h1.trans (hbd n))

private theorem mixedTarget_ae_tendsto_zero {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (b₀ : Bool) {Y₀ : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (r₀ : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀))
    (a : ℕ → Y₀) (η : ℕ → FloerForms x.raw)
    (hrel : ∀ n, tgtRel (a n) (η n)) (hbd : ∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, Tendsto (fun n => η n y (planeDir dir)) atTop (𝓝 0) := fun dir => by
  refine mixedAlong_ae_tendsto_zero x c (x.raw.k - 1) b₀ (fun n y => η n y (planeDir dir))
    (fun n => by
      have hm := r₀.rep_mem _ _ (hrel n)
      exact ⟨hm.1.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy,
        (hm.2.2 dir).1, (hm.2.2 dir).2⟩)
    (fun n => by
      have h1 : mixedAlongNorm c (x.raw.k - 1) x.raw.δ b₀ (fun y => η n y (planeDir dir)) ≤
          mixedTargetNorm c b₀ (η n) :=
        Finset.single_le_sum (f := fun d' : Fin 2 =>
          mixedAlongNorm c (x.raw.k - 1) x.raw.δ b₀ (fun y => η n y (planeDir d')))
          (fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
          (Finset.mem_univ dir)
      rw [← r₀.norm_rep _ _ (hrel n)] at h1
      exact h1.trans (hbd n))

private theorem target_zero_of_ae_zero {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)
    (v : Y) (ζ : FloerForms x.raw) (hζ : mt.rel v ζ)
    (h0 : ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, ζ y (planeDir dir) = 0) : v = 0 := by
  rw [← norm_eq_zero, mt.isRealization.norm_rep _ _ hζ]
  exact Finset.sum_eq_zero fun dir _ =>
    ((Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).1 _ (h0 dir)).2

private theorem mixedTarget_zero_of_ae_zero {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (b₀ : Bool) {Y₀ : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (r₀ : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀))
    (v : Y₀) (ζ : FloerForms x.raw) (hζ : tgtRel v ζ)
    (h0 : ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord, ζ y (planeDir dir) = 0) : v = 0 := by
  rw [← norm_eq_zero, r₀.norm_rep _ _ hζ]
  exact Finset.sum_eq_zero fun dir _ => (mixedAlongSeminorm_zero c (x.raw.k - 1) b₀ _ (h0 dir)).2

private theorem antiForm_tendsto_zero (x : FloerOperatorDatum)
    (ξ : ℕ → FloerAlong x.raw)
    (hξ : ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0)) :
    ∀ dir : Fin 2, ∀ᵐ y : PlaneCoord,
      Tendsto (fun n => antiForm x (fun w => -(jField x.raw (ξ n) w)) y (planeDir dir)) atTop (𝓝 0) := by
  intro dir
  filter_upwards [hξ] with y hy
  fin_cases dir
  · change Tendsto (fun n => antiForm x (fun w => -(jField x.raw (ξ n) w)) y (planeDir 0)) atTop (𝓝 0)
    have heq : (fun n => antiForm x (fun w => -(jField x.raw (ξ n) w)) y (planeDir 0)) =
        fun n => -((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ξ n y)) := by
      funext n; exact antiForm_zero _ y
    rw [heq]
    have hcont : Continuous (fun v : x.raw.target.E => -((x.raw.path.J (y 1)).endo (x.raw.liftMap y) v)) :=
      ((x.raw.path.J (y 1)).endo (x.raw.liftMap y)).continuous.neg
    have h0 := hcont.tendsto 0
    rw [map_zero, neg_zero] at h0
    exact h0.comp hy
  · change Tendsto (fun n => antiForm x (fun w => -(jField x.raw (ξ n) w)) y (planeDir 1)) atTop (𝓝 0)
    have heq : (fun n => antiForm x (fun w => -(jField x.raw (ξ n) w)) y (planeDir 1)) =
        fun n => ξ n y := by
      funext n; exact antiForm_neg_jField_one x (ξ n) y
    rw [heq]; exact hy

set_option maxHeartbeats 4000000 in
private theorem cutY1Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {η : FloerForms d.glued.stage.includeData.1.raw}
    (hη : η ∈ d.glued.tgt.choice.targetCarrier) :
    cutY1Rep d A L η ∈ mixedTargetCarrier P₁.choice false := by
  let x₁ := m₁.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k - 1 := four_le_pred_order x₁
  have hmk : k - 1 ≤ k := Nat.sub_le k 1
  have hδpos : 0 < δ := x₁.raw.small.2.1
  have hshift_vol : ∀ c₀ : ℝ,
      Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, c₀]) volume volume :=
    fun c₀ => (measurePreserving_add_right volume (!₂[0, c₀] : PlaneCoord)).quasiMeasurePreserving
  have hη_snd_per : IsPeriodicAE (fun y => η y (planeDir 1)) :=
    hη.1.mono fun y hy => congrArg (fun M => M (planeDir 1)) hy
  have hcut1_snd_per : IsPeriodicAE (cutY1Snd d A L η) := by
    have hsh := (hshift_vol L).ae hη_snd_per
    have htr := tubeTransport_periodic_ae A (liftMap_periodic x₃) (liftMap_periodic x₁)
      (fun s => floerStep (s + L)) L hη_snd_per
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
    unfold cutY1Snd; rw [h1]; split_ifs
    · rw [hcomm]; exact hz1
    · rfl
    · exact hz2
  have hcut1_per : IsPeriodicAE (cutY1Rep d A L η) := periodicAE_of_snd_periodic hcut1_snd_per
  have hcut1_snd_loc : x₁.raw.IsLocalSobolev (k - 1) (cutY1Snd d A L η) := by
    refine isLocalSobolev_three_region A (x_src := x₃) (x_dst := x₁) rfl rfl rfl hk4 hmk
      (fun s => floerStep (s + L))
      (show ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s + L + 1) / 2)) from
        Real.smoothTransition.contDiff.comp
          (((contDiff_id.add contDiff_const).add contDiff_const).div_const (2 : ℝ)))
      L (Set.Ioi (1 - L)) (Set.Iio (-1 - L)) (Set.Ioo (-2 - L) (2 - L))
      isOpen_Ioi isOpen_Iio isOpen_Ioo
      (fun s => by
        by_cases h1 : 1 - L < s; · exact Or.inl h1
        by_cases h2 : s < -1 - L; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : 1 ≤ y 1 + L := by change 1 - L < y 1 at hy; linarith
        change m₁.stage.map.u ((y 0 : FloerTime), y 1) =
          d.glued.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
        have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1, add_sub_cancel_right])
      (fun y hy => by
        have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : |(y + !₂[0, L]) 1| ≤ 4 := by
          have : (y + !₂[0, L]) 1 = y 1 + L := rfl
          rw [this, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        change d.glued.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn3 _ _ hy1)
      (fun y hy => by
        change m₁.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn1 _ _ (by linarith [hy.2]))
      (hη.2.2 1).1
      (fun y hy => by unfold cutY1Snd; rw [if_pos (by change 1 - L < y 1 at hy; linarith)])
      (fun y hy => by
        unfold cutY1Snd
        rw [if_neg (by change y 1 < -1 - L at hy; linarith), if_pos (by change y 1 < -1 - L at hy; linarith)])
      (fun y hy => by
        unfold cutY1Snd
        by_cases h1 : 1 ≤ y 1 + L
        · rw [if_pos h1]
          have hst : floerStep (y 1 + L) = 1 := by
            unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith)
          have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hlift3 : x₃.raw.liftMap (y + !₂[0, L]) = x₁.raw.liftMap y := by
            change d.glued.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
              m₁.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
            rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1, add_sub_cancel_right]
          have hin1 : x₁.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn1 (y 0) (y 1) (by linarith [hy.2])
          unfold tubeTransport; dsimp only; rw [hst, one_smul, hlift3,
            mfderiv_tube_exp_log A _ hin1]
        · by_cases h2 : y 1 + L ≤ -1
          · rw [if_neg h1, if_pos h2]
            have hst : floerStep (y 1 + L) = 0 := by
              unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith)
            unfold tubeTransport; dsimp only; rw [hst, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hcut1_per, antiForm_antilinear _, fun dir => ?_⟩
  have hloc_dir : x₁.raw.IsLocalSobolev (k - 1) (fun y => cutY1Rep d A L η y (planeDir dir)) := by
    fin_cases dir
    · change x₁.raw.IsLocalSobolev (k - 1) (fun y => cutY1Rep d A L η y (planeDir 0))
      rw [show (fun y => cutY1Rep d A L η y (planeDir 0)) =
          fun y => -(jField x₁.raw (cutY1Snd d A L η) y) from funext fun y => antiForm_zero _ y]
      exact isLocalSobolev_neg (jField_local x₁ hk4 hmk _ hcut1_snd_loc)
    · change x₁.raw.IsLocalSobolev (k - 1) (fun y => cutY1Rep d A L η y (planeDir 1))
      rw [show (fun y => cutY1Rep d A L η y (planeDir 1)) = cutY1Snd d A L η from
          funext fun y => antiForm_neg_jField_one x₁ _ y]
      exact hcut1_snd_loc
  have hper_dir : IsPeriodicAE (fun y => cutY1Rep d A L η y (planeDir dir)) :=
    hcut1_per.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy
  refine ⟨hloc_dir, fun b => ?_⟩
  cases b with
  | false =>
    change IsFloerTail (k - 1) 0 P₁.choice.cut _
    exact isFloerTail_zero_of_pos hδpos.le P₁.choice.zero_le_cut
      (isFloerTail_of_zero_far (x := x₁) (m := k - 1) hk4 hmk P₁.choice false _ hper_dir hloc_dir
        (L + 2) fun y hy => by
          have h1 : (reflectAt false y) 1 + L ≤ -1 := by
            have : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            linarith
          have hsnd0 : cutY1Snd d A L η (reflectAt false y) = 0 := by
            unfold cutY1Snd; rw [if_neg (by linarith), if_pos h1]
          unfold cutY1Rep antiForm jField; simp [hsnd0])
  | true =>
    change IsFloerTail (k - 1) δ P₁.choice.cut _
    let η' : FloerForms x₃.raw :=
      antiForm x₃ (fun w => -(jField x₃.raw (fun u => η u (planeDir 1)) w))
    have hη'_ae : ∀ᵐ z : PlaneCoord, η' z = η z :=
      hη.2.1.mono fun z hz => antiForm_neg_jField_eq_of_antilinear x₃ hz
    have hη'_tail : IsFloerTail (k - 1) δ d.glued.tgt.choice.cut
        (x₃.raw.tubeExpr true (d.glued.tgt.choice.tube true) (fun y => η' y (planeDir dir))) :=
      tail_congr_local (by
        filter_upwards [ae_restrict_of_ae hη'_ae] with y hy
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, hy]; rfl)
        ((hη.2.2 dir).2 true)
    exact isFloerTail_of_shift_far_diffTube (x_a := x₃) (x_b := x₁) rfl rfl rfl rfl
      hk4 hmk true HEq.rfl d.glued.tgt.choice P₁.choice (-L) hη'_tail hper_dir hloc_dir 2
      fun y hy => by
        have h1 : 1 ≤ y 1 + L := by linarith
        have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        have hu : m₁.stage.map.u ((y 0 : FloerTime), y 1) =
            d.glued.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) := by
          rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1, add_sub_cancel_right]
        have hJ : m₁.stage.path.J (y 1) = d.glued.stage.path.J (y 1 + L) := by
          have := (hd.2.2.2.1 (y 1 + L) (by linarith)).2
          rw [add_sub_cancel_right] at this; exact this.symm
        have hneg : -(if true then -L else -(-L)) = L := by simp
        refine ⟨heq_of_eq (by simp only [↓reduceIte, neg_neg, FloerCylinderMap.outward]; exact hu),
          heq_of_eq ?_⟩
        simp only [↓reduceIte, neg_neg, reflectAt]
        have hsnd : cutY1Snd d A L η y = η (y + !₂[0, L]) (planeDir 1) := by
          unfold cutY1Snd; rw [if_pos h1]
        have hlift : x₁.raw.liftMap y = x₃.raw.liftMap (y + !₂[0, L]) := hu
        fin_cases dir
        · change cutY1Rep d A L η y (planeDir 0) = η' (y + !₂[0, L]) (planeDir 0)
          simp only [cutY1Rep, η', antiForm_zero, jField, hsnd, hy1]
          change -((m₁.stage.path.J (y 1)).endo (x₁.raw.liftMap y) (η (y + !₂[0, L]) (planeDir 1))) =
            -((d.glued.stage.path.J (y 1 + L)).endo (x₃.raw.liftMap (y + !₂[0, L])) (η (y + !₂[0, L]) (planeDir 1)))
          rw [hlift, hJ]
        · change cutY1Rep d A L η y (planeDir 1) = η' (y + !₂[0, L]) (planeDir 1)
          simp only [cutY1Rep, η', antiForm_neg_jField_one, hsnd]

set_option maxHeartbeats 4000000 in
private theorem cutY2Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂) (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {η : FloerForms d.glued.stage.includeData.1.raw}
    (hη : η ∈ d.glued.tgt.choice.targetCarrier) :
    cutY2Rep d A L η ∈ mixedTargetCarrier P₂.choice true := by
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k - 1 := four_le_pred_order x₂
  have hmk : k - 1 ≤ k := Nat.sub_le k 1
  have hδpos : 0 < δ := x₂.raw.small.2.1
  have hshift_vol : ∀ c₀ : ℝ,
      Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, c₀]) volume volume :=
    fun c₀ => (measurePreserving_add_right volume (!₂[0, c₀] : PlaneCoord)).quasiMeasurePreserving
  have hη_snd_per : IsPeriodicAE (fun y => η y (planeDir 1)) :=
    hη.1.mono fun y hy => congrArg (fun M => M (planeDir 1)) hy
  have hcut2_snd_per : IsPeriodicAE (cutY2Snd d A L η) := by
    have hsh := (hshift_vol (-L)).ae hη_snd_per
    have htr := tubeTransport_periodic_ae A (liftMap_periodic x₃) (liftMap_periodic x₂)
      (fun s => 1 - floerStep (s - L)) (-L) hη_snd_per
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, L] = (z + !₂[0, -L]) + planeDir 0 := by
      ext i; fin_cases i <;> simp [planeDir]; ring
    have hsub : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    unfold cutY2Snd; rw [h1]; split_ifs
    · rw [hcomm, hsub]; exact hz1
    · rfl
    · exact hz2
  have hcut2_per : IsPeriodicAE (cutY2Rep d A L η) := periodicAE_of_snd_periodic hcut2_snd_per
  have hcut2_snd_loc : x₂.raw.IsLocalSobolev (k - 1) (cutY2Snd d A L η) := by
    refine isLocalSobolev_three_region A (x_src := x₃) (x_dst := x₂) rfl rfl rfl hk4 hmk
      (fun s => 1 - floerStep (s - L))
      (show ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.smoothTransition ((s - L + 1) / 2)) from
        contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (((contDiff_id.sub contDiff_const).add contDiff_const).div_const (2 : ℝ))))
      (-L) (Set.Iio (L - 1)) (Set.Ioi (L + 1)) (Set.Ioo (L - 2) (L + 2))
      isOpen_Iio isOpen_Ioi isOpen_Ioo
      (fun s => by
        by_cases h1 : s < L - 1; · exact Or.inl h1
        by_cases h2 : L + 1 < s; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : y 1 - L ≤ -1 := by change y 1 < L - 1 at hy; linarith
        change m₂.stage.map.u ((y 0 : FloerTime), y 1) =
          d.glued.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1, sub_add_cancel])
      (fun y hy => by
        have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : |(y + !₂[0, -L]) 1| ≤ 4 := by
          have : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
          rw [this, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        change d.glued.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn3 _ _ hy1)
      (fun y hy => by
        change m₂.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn2 _ _ (by linarith [hy.1]))
      (hη.2.2 1).1
      (fun y hy => by
        have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        unfold cutY2Snd; rw [if_pos (by change y 1 < L - 1 at hy; linarith), hsub])
      (fun y hy => by
        unfold cutY2Snd
        rw [if_neg (by change L + 1 < y 1 at hy; linarith), if_pos (by change L + 1 < y 1 at hy; linarith)])
      (fun y hy => by
        unfold cutY2Snd
        by_cases h1 : y 1 - L ≤ -1
        · rw [if_pos h1]
          have hst : 1 - floerStep (y 1 - L) = 1 := by
            rw [show floerStep (y 1 - L) = 0 from by
              unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
          have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
          have hlift3 : x₃.raw.liftMap (y + !₂[0, -L]) = x₂.raw.liftMap y := by
            change d.glued.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
              m₂.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
            rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1, sub_add_cancel]
          have hin2 : x₂.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn2 (y 0) (y 1) (by linarith [hy.1])
          unfold tubeTransport; dsimp only; rw [hst, one_smul, hlift3, hsub,
            mfderiv_tube_exp_log A _ hin2]
        · by_cases h2 : 1 ≤ y 1 - L
          · rw [if_neg h1, if_pos h2]
            have hst : 1 - floerStep (y 1 - L) = 0 := by
              rw [show floerStep (y 1 - L) = 1 from by
                unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith), sub_self]
            unfold tubeTransport; dsimp only; rw [hst, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hcut2_per, antiForm_antilinear _, fun dir => ?_⟩
  have hloc_dir : x₂.raw.IsLocalSobolev (k - 1) (fun y => cutY2Rep d A L η y (planeDir dir)) := by
    fin_cases dir
    · change x₂.raw.IsLocalSobolev (k - 1) (fun y => cutY2Rep d A L η y (planeDir 0))
      rw [show (fun y => cutY2Rep d A L η y (planeDir 0)) =
          fun y => -(jField x₂.raw (cutY2Snd d A L η) y) from funext fun y => antiForm_zero _ y]
      exact isLocalSobolev_neg (jField_local x₂ hk4 hmk _ hcut2_snd_loc)
    · change x₂.raw.IsLocalSobolev (k - 1) (fun y => cutY2Rep d A L η y (planeDir 1))
      rw [show (fun y => cutY2Rep d A L η y (planeDir 1)) = cutY2Snd d A L η from
          funext fun y => antiForm_neg_jField_one x₂ _ y]
      exact hcut2_snd_loc
  have hper_dir : IsPeriodicAE (fun y => cutY2Rep d A L η y (planeDir dir)) :=
    hcut2_per.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy
  refine ⟨hloc_dir, fun b => ?_⟩
  cases b with
  | true =>
    change IsFloerTail (k - 1) 0 P₂.choice.cut _
    exact isFloerTail_zero_of_pos hδpos.le P₂.choice.zero_le_cut
      (isFloerTail_of_zero_far (x := x₂) (m := k - 1) hk4 hmk P₂.choice true _ hper_dir hloc_dir
        (L + 2) fun y hy => by
          have h1 : 1 ≤ y 1 - L := by linarith
          have hsnd0 : cutY2Snd d A L η y = 0 := by
            unfold cutY2Snd; rw [if_neg (by linarith), if_pos h1]
          unfold cutY2Rep antiForm jField; simp [reflectAt, hsnd0])
  | false =>
    change IsFloerTail (k - 1) δ P₂.choice.cut _
    let η' : FloerForms x₃.raw :=
      antiForm x₃ (fun w => -(jField x₃.raw (fun u => η u (planeDir 1)) w))
    have hη'_ae : ∀ᵐ z : PlaneCoord, η' z = η z :=
      hη.2.1.mono fun z hz => antiForm_neg_jField_eq_of_antilinear x₃ hz
    have hη'_tail : IsFloerTail (k - 1) δ d.glued.tgt.choice.cut
        (x₃.raw.tubeExpr false (d.glued.tgt.choice.tube false) (fun y => η' y (planeDir dir))) := by
      have hhref : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
        ext j; fin_cases j <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
      have hη'_ref := refl1.measurePreserving.quasiMeasurePreserving.ae hη'_ae
      refine tail_congr_local ?_ ((hη.2.2 dir).2 false)
      filter_upwards [ae_restrict_of_ae hη'_ref] with y hy
      simp only [FloerCylinderInput.tubeExpr, hhref, hy]; rfl
    exact isFloerTail_of_shift_far_diffTube (x_a := x₃) (x_b := x₂) rfl rfl rfl rfl
      hk4 hmk false HEq.rfl d.glued.tgt.choice P₂.choice L hη'_tail hper_dir hloc_dir 2
      fun y hy => by
        have h1 : (-y 1) - L ≤ -1 := by linarith
        have hneg : -(if false then L else -L) = L := by simp
        have href1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have href0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have hcomm_ref : reflectAt false (y + !₂[0, L]) = reflectAt false y - !₂[0, L] := by
          ext i; fin_cases i <;> simp [reflectAt, planeDir]; ring
        have hu : m₂.stage.map.outward false y =
            d.glued.stage.map.outward false (y + !₂[0, L]) := by
          change m₂.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            d.glued.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), -((y + !₂[0, L]) 1))
          have h0' : (y + !₂[0, L]) 0 = y 0 := by simp
          have h1' : -((y + !₂[0, L]) 1) = -(y 1) - L := by simp; ring
          rw [h0', h1', hd.2.2.2.2.2.2.1 _ _ h1, sub_add_cancel]
        have hJ : m₂.stage.path.J (-(y 1)) = d.glued.stage.path.J (-(y 1) - L) := by
          have := (hd.2.2.2.2.1 (-(y 1) - L) (by linarith)).2
          rw [sub_add_cancel] at this; exact this.symm
        refine ⟨heq_of_eq (by simpa only [hneg] using hu), heq_of_eq ?_⟩
        rw [hneg, hcomm_ref]
        have hsnd : cutY2Snd d A L η (reflectAt false y) =
            η (reflectAt false y - !₂[0, L]) (planeDir 1) := by
          unfold cutY2Snd; rw [if_pos (by linarith)]
        have hlift : x₂.raw.liftMap (reflectAt false y) =
            x₃.raw.liftMap (reflectAt false y - !₂[0, L]) := by
          change m₂.stage.map.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1) =
            d.glued.stage.map.u (((reflectAt false y - !₂[0, L]) 0 : FloerTime),
              (reflectAt false y - !₂[0, L]) 1)
          have h0' : (reflectAt false y - !₂[0, L]) 0 = y 0 := by simp [reflectAt, planeDir]
          have h1' : (reflectAt false y - !₂[0, L]) 1 = -(y 1) - L := by
            change (reflectAt false y) 1 - L = -(y 1) - L; rw [href1]
          rw [href0, href1, h0', h1', hd.2.2.2.2.2.2.1 _ _ h1, sub_add_cancel]
        have hsub1 : (reflectAt false y - !₂[0, L]) 1 = -(y 1) - L := by
          change (reflectAt false y) 1 - L = -(y 1) - L; rw [href1]
        fin_cases dir
        · change cutY2Rep d A L η (reflectAt false y) (planeDir 0) = η' (reflectAt false y - !₂[0, L]) (planeDir 0)
          simp only [cutY2Rep, η', antiForm_zero, jField, hsnd, href1, hsub1]
          change -((m₂.stage.path.J (-(y 1))).endo (x₂.raw.liftMap (reflectAt false y)) (η (reflectAt false y - !₂[0, L]) (planeDir 1))) =
            -((d.glued.stage.path.J (-(y 1) - L)).endo (x₃.raw.liftMap (reflectAt false y - !₂[0, L])) (η (reflectAt false y - !₂[0, L]) (planeDir 1)))
          rw [hlift, hJ]
        · change cutY2Rep d A L η (reflectAt false y) (planeDir 1) = η' (reflectAt false y - !₂[0, L]) (planeDir 1)
          simp only [cutY2Rep, η', antiForm_neg_jField_one, hsnd]

set_option maxHeartbeats 4000000 in
private theorem glueY1Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (_hL4 : 4 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {η₁ : FloerForms m₁.stage.includeData.1.raw}
    (hη₁ : η₁ ∈ mixedTargetCarrier P₁.choice false) :
    glueY1Rep d A L η₁ ∈ d.glued.tgt.choice.targetCarrier := by
  let x₁ := m₁.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k - 1 := four_le_pred_order x₁
  have hmk : k - 1 ≤ k := Nat.sub_le k 1
  have hshift_vol : ∀ c₀ : ℝ,
      Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, c₀]) volume volume :=
    fun c₀ => (measurePreserving_add_right volume (!₂[0, c₀] : PlaneCoord)).quasiMeasurePreserving
  have hη₁_snd_per : IsPeriodicAE (fun y => η₁ y (planeDir 1)) :=
    hη₁.1.mono fun y hy => congrArg (fun M => M (planeDir 1)) hy
  have hglue1_snd_per : IsPeriodicAE (glueY1Snd d A L η₁) := by
    have hsh := (hshift_vol (-L)).ae hη₁_snd_per
    have htr := tubeTransport_periodic_ae A (liftMap_periodic x₁) (liftMap_periodic x₃)
      (fun s => Real.smoothTransition (s + 2)) (-L) hη₁_snd_per
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, L] = (z + !₂[0, -L]) + planeDir 0 := by
      ext i; fin_cases i <;> simp [planeDir]; ring
    have hsub : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    unfold glueY1Snd; rw [h1]; split_ifs
    · rw [hcomm, hsub]; exact hz1
    · rfl
    · exact hz2
  have hglue1_per : IsPeriodicAE (glueY1Rep d A L η₁) := periodicAE_of_snd_periodic hglue1_snd_per
  have hglue1_snd_loc : x₃.raw.IsLocalSobolev (k - 1) (glueY1Snd d A L η₁) := by
    refine isLocalSobolev_three_region A (x_src := x₁) (x_dst := x₃) rfl rfl rfl hk4 hmk
      (fun s => Real.smoothTransition (s + 2))
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
      (-L) (Set.Ioi 1) (Set.Iio (-2)) (Set.Ioo (-3) 2)
      isOpen_Ioi isOpen_Iio isOpen_Ioo
      (fun s => by
        by_cases h1 : 1 < s; · exact Or.inl h1
        by_cases h2 : s < -2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : 1 ≤ y 1 := le_of_lt hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1])
      (fun y hy => by
        have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : (y + !₂[0, -L]) 1 ≤ 4 - L := by
          have : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
          linarith [hy.2]
        change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn1 _ _ hy1)
      (fun y hy => by
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn3 _ _ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      (hη₁.2.2 1).1
      (fun y hy => by
        have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        unfold glueY1Snd; rw [if_pos (le_of_lt hy), hsub])
      (fun y hy => by
        unfold glueY1Snd; rw [if_neg (by change y 1 < -2 at hy; linarith), if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueY1Snd
        by_cases h1 : 1 ≤ y 1
        · rw [if_pos h1]
          have hst : Real.smoothTransition (y 1 + 2) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith)
          have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
          have hlift1 : x₁.raw.liftMap (y + !₂[0, -L]) = x₃.raw.liftMap y := by
            change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
            rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
          have hin3 : x₃.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn3 (y 0) (y 1) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          unfold tubeTransport; dsimp only; rw [hst, one_smul, hlift1, hsub,
            mfderiv_tube_exp_log A _ hin3]
        · by_cases h2 : y 1 ≤ -2
          · rw [if_neg h1, if_pos h2]
            have hst : Real.smoothTransition (y 1 + 2) = 0 :=
              Real.smoothTransition.zero_of_nonpos (by linarith)
            unfold tubeTransport; dsimp only; rw [hst, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hglue1_per, antiForm_antilinear _, fun dir => ?_⟩
  have hloc_dir : x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY1Rep d A L η₁ y (planeDir dir)) := by
    fin_cases dir
    · change x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY1Rep d A L η₁ y (planeDir 0))
      rw [show (fun y => glueY1Rep d A L η₁ y (planeDir 0)) =
          fun y => -(jField x₃.raw (glueY1Snd d A L η₁) y) from funext fun y => antiForm_zero _ y]
      exact isLocalSobolev_neg (jField_local x₃ hk4 hmk _ hglue1_snd_loc)
    · change x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY1Rep d A L η₁ y (planeDir 1))
      rw [show (fun y => glueY1Rep d A L η₁ y (planeDir 1)) = glueY1Snd d A L η₁ from
          funext fun y => antiForm_neg_jField_one x₃ _ y]
      exact hglue1_snd_loc
  have hper_dir : IsPeriodicAE (fun y => glueY1Rep d A L η₁ y (planeDir dir)) :=
    hglue1_per.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy
  refine ⟨hloc_dir, fun b => ?_⟩
  cases b with
  | false =>
    exact isFloerTail_of_zero_far (x := x₃) (m := k - 1) hk4 hmk d.glued.tgt.choice false _
      hper_dir hloc_dir 3 fun y hy => by
        have h1 : (reflectAt false y) 1 ≤ -2 := by
          have : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          linarith
        have hsnd0 : glueY1Snd d A L η₁ (reflectAt false y) = 0 := by
          unfold glueY1Snd; rw [if_neg (by linarith), if_pos h1]
        unfold glueY1Rep antiForm jField; simp [hsnd0]
  | true =>
    let η₁' : FloerForms x₁.raw :=
      antiForm x₁ (fun w => -(jField x₁.raw (fun u => η₁ u (planeDir 1)) w))
    have hη₁'_ae : ∀ᵐ z : PlaneCoord, η₁' z = η₁ z :=
      hη₁.2.1.mono fun z hz => antiForm_neg_jField_eq_of_antilinear x₁ hz
    have hη₁'_tail : IsFloerTail (k - 1) δ P₁.choice.cut
        (x₁.raw.tubeExpr true (P₁.choice.tube true) (fun y => η₁' y (planeDir dir))) :=
      tail_congr_local (by
        filter_upwards [ae_restrict_of_ae hη₁'_ae] with y hy
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, hy]; rfl)
        ((hη₁.2.2 dir).2 true)
    exact isFloerTail_of_shift_far_diffTube (x_a := x₁) (x_b := x₃) rfl rfl rfl rfl
      hk4 hmk true HEq.rfl P₁.choice d.glued.tgt.choice L hη₁'_tail hper_dir hloc_dir 2
      fun y hy => by
        have h1 : 1 ≤ y 1 := by linarith
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        have hu : d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) := by
          rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
        have hJ : d.glued.stage.path.J (y 1) = m₁.stage.path.J (y 1 - L) :=
          (hd.2.2.2.1 (y 1) (by linarith)).2
        have hneg : -(if true then L else -L) = -L := by simp
        refine ⟨heq_of_eq (by simpa only [hneg, FloerCylinderMap.outward, ↓reduceIte] using hu),
          heq_of_eq ?_⟩
        simp only [hneg, reflectAt, ↓reduceIte]
        have hsnd : glueY1Snd d A L η₁ y = η₁ (y + !₂[0, -L]) (planeDir 1) := by
          unfold glueY1Snd; rw [if_pos h1, hsub]
        have hlift : x₃.raw.liftMap y = x₁.raw.liftMap (y + !₂[0, -L]) := hu
        fin_cases dir
        · change glueY1Rep d A L η₁ y (planeDir 0) = η₁' (y + !₂[0, -L]) (planeDir 0)
          simp only [glueY1Rep, η₁', antiForm_zero, jField, hsnd, hy1]
          change -((d.glued.stage.path.J (y 1)).endo (x₃.raw.liftMap y) (η₁ (y + !₂[0, -L]) (planeDir 1))) =
            -((m₁.stage.path.J (y 1 - L)).endo (x₁.raw.liftMap (y + !₂[0, -L])) (η₁ (y + !₂[0, -L]) (planeDir 1)))
          rw [hlift, hJ]
        · change glueY1Rep d A L η₁ y (planeDir 1) = η₁' (y + !₂[0, -L]) (planeDir 1)
          simp only [glueY1Rep, η₁', antiForm_neg_jField_one, hsnd]

set_option maxHeartbeats 4000000 in
private theorem glueY2Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂) (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (_hL4 : 4 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {η₂ : FloerForms m₂.stage.includeData.1.raw}
    (hη₂ : η₂ ∈ mixedTargetCarrier P₂.choice true) :
    glueY2Rep d A L η₂ ∈ d.glued.tgt.choice.targetCarrier := by
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k - 1 := four_le_pred_order x₂
  have hmk : k - 1 ≤ k := Nat.sub_le k 1
  have hshift_vol : ∀ c₀ : ℝ,
      Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, c₀]) volume volume :=
    fun c₀ => (measurePreserving_add_right volume (!₂[0, c₀] : PlaneCoord)).quasiMeasurePreserving
  have hη₂_snd_per : IsPeriodicAE (fun y => η₂ y (planeDir 1)) :=
    hη₂.1.mono fun y hy => congrArg (fun M => M (planeDir 1)) hy
  have hglue2_snd_per : IsPeriodicAE (glueY2Snd d A L η₂) := by
    have hsh := (hshift_vol L).ae hη₂_snd_per
    have htr := tubeTransport_periodic_ae A (liftMap_periodic x₂) (liftMap_periodic x₃)
      (fun s => Real.smoothTransition (2 - s)) L hη₂_snd_per
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
    unfold glueY2Snd; rw [h1]; split_ifs
    · rw [hcomm]; exact hz1
    · rfl
    · exact hz2
  have hglue2_per : IsPeriodicAE (glueY2Rep d A L η₂) := periodicAE_of_snd_periodic hglue2_snd_per
  have hglue2_snd_loc : x₃.raw.IsLocalSobolev (k - 1) (glueY2Snd d A L η₂) := by
    refine isLocalSobolev_three_region A (x_src := x₂) (x_dst := x₃) rfl rfl rfl hk4 hmk
      (fun s => Real.smoothTransition (2 - s))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      L (Set.Iio (-1)) (Set.Ioi 2) (Set.Ioo (-2) 3)
      isOpen_Iio isOpen_Ioi isOpen_Ioo
      (fun s => by
        by_cases h1 : s < -1; · exact Or.inl h1
        by_cases h2 : 2 < s; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : y 1 ≤ -1 := le_of_lt hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
        have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1])
      (fun y hy => by
        have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : L - 4 ≤ (y + !₂[0, L]) 1 := by
          have : (y + !₂[0, L]) 1 = y 1 + L := rfl
          linarith [hy.1]
        change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn2 _ _ hy1)
      (fun y hy => by
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn3 _ _ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      (hη₂.2.2 1).1
      (fun y hy => by unfold glueY2Snd; rw [if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueY2Snd; rw [if_neg (by change 2 < y 1 at hy; linarith), if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueY2Snd
        by_cases h1 : y 1 ≤ -1
        · rw [if_pos h1]
          have hst : Real.smoothTransition (2 - y 1) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith)
          have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hlift2 : x₂.raw.liftMap (y + !₂[0, L]) = x₃.raw.liftMap y := by
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
            rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1]
          have hin3 : x₃.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn3 (y 0) (y 1) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          unfold tubeTransport; dsimp only; rw [hst, one_smul, hlift2,
            mfderiv_tube_exp_log A _ hin3]
        · by_cases h2 : 2 ≤ y 1
          · rw [if_neg h1, if_pos h2]
            have hst : Real.smoothTransition (2 - y 1) = 0 :=
              Real.smoothTransition.zero_of_nonpos (by linarith)
            unfold tubeTransport; dsimp only; rw [hst, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hglue2_per, antiForm_antilinear _, fun dir => ?_⟩
  have hloc_dir : x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY2Rep d A L η₂ y (planeDir dir)) := by
    fin_cases dir
    · change x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY2Rep d A L η₂ y (planeDir 0))
      rw [show (fun y => glueY2Rep d A L η₂ y (planeDir 0)) =
          fun y => -(jField x₃.raw (glueY2Snd d A L η₂) y) from funext fun y => antiForm_zero _ y]
      exact isLocalSobolev_neg (jField_local x₃ hk4 hmk _ hglue2_snd_loc)
    · change x₃.raw.IsLocalSobolev (k - 1) (fun y => glueY2Rep d A L η₂ y (planeDir 1))
      rw [show (fun y => glueY2Rep d A L η₂ y (planeDir 1)) = glueY2Snd d A L η₂ from
          funext fun y => antiForm_neg_jField_one x₃ _ y]
      exact hglue2_snd_loc
  have hper_dir : IsPeriodicAE (fun y => glueY2Rep d A L η₂ y (planeDir dir)) :=
    hglue2_per.mono fun y hy => congrArg (fun M => M (planeDir dir)) hy
  refine ⟨hloc_dir, fun b => ?_⟩
  cases b with
  | true =>
    exact isFloerTail_of_zero_far (x := x₃) (m := k - 1) hk4 hmk d.glued.tgt.choice true _
      hper_dir hloc_dir 3 fun y hy => by
        have hsnd0 : glueY2Snd d A L η₂ y = 0 := by
          unfold glueY2Snd; rw [if_neg (by linarith), if_pos (by linarith)]
        unfold glueY2Rep antiForm jField; simp [reflectAt, hsnd0]
  | false =>
    let η₂' : FloerForms x₂.raw :=
      antiForm x₂ (fun w => -(jField x₂.raw (fun u => η₂ u (planeDir 1)) w))
    have hη₂'_ae : ∀ᵐ z : PlaneCoord, η₂' z = η₂ z :=
      hη₂.2.1.mono fun z hz => antiForm_neg_jField_eq_of_antilinear x₂ hz
    have hη₂'_tail : IsFloerTail (k - 1) δ P₂.choice.cut
        (x₂.raw.tubeExpr false (P₂.choice.tube false) (fun y => η₂' y (planeDir dir))) := by
      have hhref : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
        ext j; fin_cases j <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
      have hη₂'_ref := refl1.measurePreserving.quasiMeasurePreserving.ae hη₂'_ae
      refine tail_congr_local ?_ ((hη₂.2.2 dir).2 false)
      filter_upwards [ae_restrict_of_ae hη₂'_ref] with y hy
      simp only [FloerCylinderInput.tubeExpr, hhref, hy]; rfl
    exact isFloerTail_of_shift_far_diffTube (x_a := x₂) (x_b := x₃) rfl rfl rfl rfl
      hk4 hmk false HEq.rfl P₂.choice d.glued.tgt.choice (-L) hη₂'_tail hper_dir hloc_dir 2
      fun y hy => by
        have h1 : -(y 1) ≤ -1 := by linarith
        have hneg : -(if false then -L else -(-L)) = -L := by simp
        have href1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have href0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have hcomm_ref : reflectAt false (y + !₂[0, -L]) = reflectAt false y + !₂[0, L] := by
          ext i; fin_cases i <;> simp [reflectAt, planeDir]; ring
        have hu : d.glued.stage.map.outward false y =
            m₂.stage.map.outward false (y + !₂[0, -L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
          have h0' : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : -((y + !₂[0, -L]) 1) = -(y 1) + L := by simp; ring
          rw [h0', h1', hd.2.2.2.2.2.2.1 _ _ h1]
        have hJ : d.glued.stage.path.J (-(y 1)) = m₂.stage.path.J (-(y 1) + L) :=
          (hd.2.2.2.2.1 (-(y 1)) (by linarith)).2
        refine ⟨heq_of_eq (by simpa only [hneg] using hu), heq_of_eq ?_⟩
        rw [hneg, hcomm_ref]
        have hsnd : glueY2Snd d A L η₂ (reflectAt false y) =
            η₂ (reflectAt false y + !₂[0, L]) (planeDir 1) := by
          unfold glueY2Snd; rw [if_pos (by linarith)]
        have hlift : x₃.raw.liftMap (reflectAt false y) =
            x₂.raw.liftMap (reflectAt false y + !₂[0, L]) := by
          change d.glued.stage.map.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1) =
            m₂.stage.map.u (((reflectAt false y + !₂[0, L]) 0 : FloerTime),
              (reflectAt false y + !₂[0, L]) 1)
          have h0' : (reflectAt false y + !₂[0, L]) 0 = y 0 := by simp [reflectAt, planeDir]
          have h1' : (reflectAt false y + !₂[0, L]) 1 = -(y 1) + L := by
            change (reflectAt false y) 1 + L = -(y 1) + L; rw [href1]
          rw [href0, href1, h0', h1', hd.2.2.2.2.2.2.1 _ _ h1]
        have hadd1 : (reflectAt false y + !₂[0, L]) 1 = -(y 1) + L := by
          change (reflectAt false y) 1 + L = -(y 1) + L; rw [href1]
        fin_cases dir
        · change glueY2Rep d A L η₂ (reflectAt false y) (planeDir 0) = η₂' (reflectAt false y + !₂[0, L]) (planeDir 0)
          simp only [glueY2Rep, η₂', antiForm_zero, jField, hsnd, href1, hadd1]
          change -((d.glued.stage.path.J (-(y 1))).endo (x₃.raw.liftMap (reflectAt false y)) (η₂ (reflectAt false y + !₂[0, L]) (planeDir 1))) =
            -((m₂.stage.path.J (-(y 1) + L)).endo (x₂.raw.liftMap (reflectAt false y + !₂[0, L])) (η₂ (reflectAt false y + !₂[0, L]) (planeDir 1)))
          rw [hlift, hJ]
        · change glueY2Rep d A L η₂ (reflectAt false y) (planeDir 1) = η₂' (reflectAt false y + !₂[0, L]) (planeDir 1)
          simp only [glueY2Rep, η₂', antiForm_neg_jField_one, hsnd]

private theorem glued_tgt_ae_eq
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) {v : d.glued.Y}
    {f g : FloerForms d.glued.stage.includeData.1.raw}
    (hf : d.glued.tgt.rel v f) (hg : d.glued.tgt.rel v g) : AEEqOnPlane f g := by
  have hsub := FloerOperatorBound.target_sub d.glued.tgt hf hg
  have h0 : d.glued.tgt.choice.targetNorm (f - g) = 0 := by
    rw [← d.glued.tgt.isRealization.norm_rep _ _ hsub, sub_self, norm_zero]
  have hcomp : ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord, (f - g) z (planeDir dir) = 0 := fun dir => by
    have hm := d.glued.tgt.isRealization.rep_mem _ _ hsub
    have hle : d.glued.tgt.choice.alongNorm (k - 1) δ (fun z => (f - g) z (planeDir dir)) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun d' : Fin 2 =>
        d.glued.tgt.choice.alongNorm (k - 1) δ (fun z => (f - g) z (planeDir d')))
        (fun _ _ => FloerModels.alongNorm_nonneg _) (Finset.mem_univ dir)).trans h0.le)
        (FloerModels.alongNorm_nonneg _)
    exact FloerOperatorBound.ae_zero_of_alongNorm d.glued.tgt.choice (k - 1)
      (hm.1.mono fun z hz => congrArg (fun M => M (planeDir dir)) hz)
      (hm.2.2 dir).1 (hm.2.2 dir).2 hle
  filter_upwards [hcomp 0, hcomp 1] with z h0z h1z
  ext w
  have hw : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by ext i; fin_cases i <;> simp [planeDir]
  have hfg : (f - g) z w = 0 := by
    conv_lhs => rw [hw]
    rw [map_add, _root_.map_smul, _root_.map_smul, h0z, h1z, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp hfg

private theorem mixed_tgt_ae_eq
    {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ}
    {b₀ : Bool} {A' : FloerTube (floerOrbitAt p' q' b₀)} {C : FloerCompactStabilization m}
    (P : MixedWeightPiece m b₀ A' C) {v : P.Y₀} {f g : FloerForms m.stage.includeData.1.raw}
    (hf : P.tgtRel v f) (hg : P.tgtRel v g) : AEEqOnPlane f g := by
  have hsub := P.tgtReal.rel_add v (-v) f (-g) hf (by
    simpa only [neg_one_smul] using P.tgtReal.rel_smul (-1 : ℝ) v g hg)
  have h0 : mixedTargetNorm P.choice b₀ (f + -g) = 0 := by
    rw [← P.tgtReal.norm_rep _ _ hsub, add_neg_cancel, norm_zero]
  have hcomp : ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord, (f + -g) z (planeDir dir) = 0 := fun dir => by
    have hm := P.tgtReal.rep_mem _ _ hsub
    have hnn : ∀ d' : Fin 2, 0 ≤ mixedAlongNorm P.choice (k - 1) δ b₀ (fun z => (f + -g) z (planeDir d')) :=
      fun _ => add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hle : mixedAlongNorm P.choice (k - 1) δ b₀ (fun z => (f + -g) z (planeDir dir)) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun d' : Fin 2 =>
        mixedAlongNorm P.choice (k - 1) δ b₀ (fun z => (f + -g) z (planeDir d')))
        (fun d' _ => hnn d') (Finset.mem_univ dir)).trans h0.le) (hnn dir)
    have hseq := mixedAlong_ae_tendsto_zero m.stage.includeData.1 P.choice (k - 1) b₀
      (fun _ z => (f + -g) z (planeDir dir))
      (fun _ => ⟨hm.1.mono fun z hz => congrArg (fun M => M (planeDir dir)) hz,
        (hm.2.2 dir).1, (hm.2.2 dir).2⟩)
      (fun _ => by change mixedAlongNorm P.choice (k - 1) δ b₀ _ ≤ _; rw [hle]; positivity)
    filter_upwards [hseq] with z hz
    have hnorm : ‖(f + -g) z (planeDir dir)‖ = 0 :=
      real_tendsto_unique tendsto_const_nhds (by simpa only [norm_zero] using hz.norm)
    exact norm_eq_zero.mp hnorm
  filter_upwards [hcomp 0, hcomp 1] with z h0z h1z
  ext w
  have hw : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by ext i; fin_cases i <;> simp [planeDir]
  have hfg : (f + -g) z w = 0 := by
    conv_lhs => rw [hw]
    rw [map_add, _root_.map_smul, _root_.map_smul, h0z, h1z, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp (by simpa only [Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ← sub_eq_add_neg] using hfg)

private lemma tendsto_smul_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] F) {f : ℕ → E}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c • L₁ (L₂ (f n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => L₂ (f n)) atTop (𝓝 0) := by
    simpa only [map_zero] using (L₂.continuous.tendsto 0).comp hf
  have h2 : Tendsto (fun n => L₁ (L₂ (f n))) atTop (𝓝 0) := by
    simpa only [map_zero] using (L₁.continuous.tendsto 0).comp h1
  simpa only [smul_zero] using h2.const_smul c

private theorem tubeTransport_tendsto_zero {q : FloerEnd T} (A : FloerTube q)
    (u_src u_dst : PlaneCoord → T.M) (ψ : ℝ → ℝ) (c₀ : ℝ)
    {ξ : ℕ → PlaneCoord → T.E} {z : PlaneCoord}
    (hξ : Tendsto (fun n => ξ n (z + !₂[0, c₀])) atTop (𝓝 0)) :
    Tendsto (fun n => tubeTransport A u_src u_dst ψ c₀ (ξ n) z) atTop (𝓝 0) := by
  letI := T.σ.manifold
  let L₁ : (Fin A.n → ℝ) →L[ℝ] T.E :=
    mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime)) (A.log (z 0 : FloerTime) (u_dst z))
  let L₂ : T.E →L[ℝ] (Fin A.n → ℝ) :=
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (u_src (z + !₂[0, c₀]))
  exact tendsto_smul_clm_comp (ψ (z 1)) L₁ L₂ hξ

private theorem exists_clm_of_rep_map
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x₁ x₂ : FloerOperatorDatum}
    (relX : X → FloerForms x₁.raw → Prop)
    (relY : Y → FloerForms x₂.raw → Prop)
    (hexX : ∀ x, ∃ η, relX x η)
    (hexY : ∀ y, ∃ ζ, relY y ζ)
    (haddX : ∀ x₁ x₂ η₁ η₂, relX x₁ η₁ → relX x₂ η₂ → relX (x₁ + x₂) (η₁ + η₂))
    (hsmulX : ∀ (r : ℝ) x η, relX x η → relX (r • x) (r • η))
    (haddY : ∀ y₁ y₂ ζ₁ ζ₂, relY y₁ ζ₁ → relY y₂ ζ₂ → relY (y₁ + y₂) (ζ₁ + ζ₂))
    (hsmulY : ∀ (r : ℝ) y ζ, relY y ζ → relY (r • y) (r • ζ))
    (hsubY : ∀ y₁ y₂ ζ₁ ζ₂, relY y₁ ζ₁ → relY y₂ ζ₂ → relY (y₁ - y₂) (ζ₁ - ζ₂))
    (huniqY : ∀ y₁ y₂ ζ, relY y₁ ζ → relY y₂ ζ → y₁ = y₂)
    (hX_lim : ∀ (a : ℕ → X) (η : ℕ → FloerForms x₁.raw),
      (∀ n, relX (a n) (η n)) → (∀ n, ‖a n‖ ≤ (1 / 2) ^ n) →
      ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord,
        Tendsto (fun n => η n z (planeDir dir)) atTop (𝓝 0))
    (hY_lim : ∀ (b : ℕ → Y) (ζ : ℕ → FloerForms x₂.raw),
      (∀ n, relY (b n) (ζ n)) → (∀ n, ‖b n‖ ≤ (1 / 2) ^ n) →
      ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord,
        Tendsto (fun n => ζ n z (planeDir dir)) atTop (𝓝 0))
    (hY_zero : ∀ y ζ, relY y ζ → (∀ dir : Fin 2, ∀ᵐ z : PlaneCoord, ζ z (planeDir dir) = 0) → y = 0)
    (F : FloerForms x₁.raw → FloerForms x₂.raw)
    (hF_add : ∀ η θ, F (η + θ) = F η + F θ)
    (hF_smul : ∀ (r : ℝ) η, F (r • η) = r • F η)
    (hex : ∀ x : X, ∃ y : Y, ∀ η, relX x η → relY y (F η))
    (hF_lim : ∀ (η : ℕ → FloerForms x₁.raw),
      (∀ dir : Fin 2, ∀ᵐ z : PlaneCoord, Tendsto (fun n => η n z (planeDir dir)) atTop (𝓝 0)) →
      ∀ dir : Fin 2, ∀ᵐ z : PlaneCoord, Tendsto (fun n => F (η n) z (planeDir dir)) atTop (𝓝 0)) :
    ∃ T : X →L[ℝ] Y, ∀ x η, relX x η → relY (T x) (F η) := by
  choose fn hrep using hex
  let lin : X →ₗ[ℝ] Y :=
    { toFun := fn
      map_add' := fun x z => by
        obtain ⟨η, hη⟩ := hexX x
        obtain ⟨θ, hθ⟩ := hexX z
        have h1 := hrep (x + z) (η + θ) (haddX x z η θ hη hθ)
        rw [hF_add] at h1
        exact huniqY _ _ _ h1 (haddY _ _ _ _ (hrep x η hη) (hrep z θ hθ))
      map_smul' := fun r x => by
        obtain ⟨η, hη⟩ := hexX x
        have h1 := hrep (r • x) (r • η) (hsmulX r x η hη)
        rw [hF_smul] at h1
        exact huniqY _ _ _ h1 (hsmulY r _ _ (hrep x η hη)) }
  have hcont : Continuous lin :=
    continuous_of_ae_pointwise lin relX relY hexX hexY hsubY hX_lim hY_lim hY_zero F hrep hF_lim
  exact ⟨⟨lin, hcont⟩, hrep⟩

set_option maxHeartbeats 800000 in
private theorem exists_cutY1_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁)
    (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ CutY₁ : d.glued.Y →L[ℝ] P₁.Y₀,
      ∀ y η, d.glued.tgt.rel y η → P₁.tgtRel (CutY₁ y) (cutY1Rep d A L η) := by
  let x₁ := m₁.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)).quasiMeasurePreserving
  have hcut1_ae : ∀ {η θ : FloerForms x₃.raw}, AEEqOnPlane η θ →
      AEEqOnPlane (cutY1Rep d A L η) (cutY1Rep d A L θ) := by
    intro η θ h
    filter_upwards [hshift_vol.ae h] with z hz
    have hsnd : cutY1Snd d A L η z = cutY1Snd d A L θ z := by
      unfold cutY1Snd tubeTransport; split_ifs
      · rw [hz]
      · rfl
      · dsimp only; rw [hz]
    ext v; unfold cutY1Rep antiForm jField; dsimp only; rw [hsnd]
  have hcut1_mem : ∀ η ∈ d.glued.tgt.choice.targetCarrier,
      cutY1Rep d A L η ∈ mixedTargetCarrier P₁.choice false :=
    fun _ hη => cutY1Rep_mem m₁ m₂ A C₁ P₁ L d hd hL4 hIn1 hIn3 hη
  have hex : ∀ y : d.glued.Y, ∃ u : P₁.Y₀, ∀ η, d.glued.tgt.rel y η →
      P₁.tgtRel u (cutY1Rep d A L η) := fun y => by
    obtain ⟨η₀, hη₀⟩ := d.glued.tgt.isRealization.exists_rep y
    obtain ⟨u, hu⟩ := P₁.tgtReal.surj (cutY1Rep d A L η₀)
      (hcut1_mem η₀ (d.glued.tgt.isRealization.rep_mem y η₀ hη₀))
    exact ⟨u, fun η hη => P₁.tgtAE u _ _ hu (hcut1_ae (glued_tgt_ae_eq d hη₀ hη))
      (hcut1_mem η (d.glued.tgt.isRealization.rep_mem y η hη))⟩
  have hsub_P1 : ∀ (u v : P₁.Y₀) (η ζ : FloerForms x₁.raw),
      P₁.tgtRel u η → P₁.tgtRel v ζ → P₁.tgtRel (u - v) (η - ζ) := fun u v η ζ hu hv => by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      P₁.tgtReal.rel_add u (-v) η (-ζ) hu (by simpa only [neg_one_smul] using P₁.tgtReal.rel_smul (-1 : ℝ) v ζ hv)
  exact exists_clm_of_rep_map (x₁ := x₃) (x₂ := x₁) d.glued.tgt.rel P₁.tgtRel
    d.glued.tgt.isRealization.exists_rep P₁.tgtReal.exists_rep
    d.glued.tgt.isRealization.rel_add d.glued.tgt.isRealization.rel_smul
    P₁.tgtReal.rel_add P₁.tgtReal.rel_smul hsub_P1 P₁.tgtReal.unique
    (target_ae_tendsto_zero d.glued.tgt) (mixedTarget_ae_tendsto_zero false P₁.tgtReal)
    (mixedTarget_zero_of_ae_zero false P₁.tgtReal) (cutY1Rep d A L)
    (cutY1Rep_add d A L) (cutY1Rep_smul d A L) hex
    (fun η hη => antiForm_tendsto_zero x₁ (fun n => cutY1Snd d A L (η n)) (by
      filter_upwards [hshift_vol.ae (hη 1)] with z hz
      by_cases h1 : 1 ≤ z 1 + L
      · simpa only [cutY1Snd, if_pos h1] using hz
      · by_cases h2 : z 1 + L ≤ -1
        · simpa only [cutY1Snd, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => cutY1Snd d A L (η n) z) =
              fun n => tubeTransport A x₃.raw.liftMap x₁.raw.liftMap
                (fun s => floerStep (s + L)) L (fun w => η n w (planeDir 1)) z := by
            funext n; simp only [cutY1Snd, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero A x₃.raw.liftMap x₁.raw.liftMap
            (fun s => floerStep (s + L)) L hz))

set_option maxHeartbeats 800000 in
private theorem exists_cutY2_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂)
    (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ CutY₂ : d.glued.Y →L[ℝ] P₂.Y₀,
      ∀ y η, d.glued.tgt.rel y η → P₂.tgtRel (CutY₂ y) (cutY2Rep d A L η) := by
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, -L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord)).quasiMeasurePreserving
  have hcut2_ae : ∀ {η θ : FloerForms x₃.raw}, AEEqOnPlane η θ →
      AEEqOnPlane (cutY2Rep d A L η) (cutY2Rep d A L θ) := by
    intro η θ h
    filter_upwards [hshift_vol.ae h] with z hz
    have hz' : η (z - !₂[0, L]) = θ (z - !₂[0, L]) := by
      have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rwa [this]
    have hsnd : cutY2Snd d A L η z = cutY2Snd d A L θ z := by
      unfold cutY2Snd tubeTransport; split_ifs
      · rw [hz']
      · rfl
      · dsimp only; rw [hz]
    ext v; unfold cutY2Rep antiForm jField; dsimp only; rw [hsnd]
  have hcut2_mem : ∀ η ∈ d.glued.tgt.choice.targetCarrier,
      cutY2Rep d A L η ∈ mixedTargetCarrier P₂.choice true :=
    fun _ hη => cutY2Rep_mem m₁ m₂ A C₂ P₂ L d hd hL4 hIn2 hIn3 hη
  have hex : ∀ y : d.glued.Y, ∃ u : P₂.Y₀, ∀ η, d.glued.tgt.rel y η →
      P₂.tgtRel u (cutY2Rep d A L η) := fun y => by
    obtain ⟨η₀, hη₀⟩ := d.glued.tgt.isRealization.exists_rep y
    obtain ⟨u, hu⟩ := P₂.tgtReal.surj (cutY2Rep d A L η₀)
      (hcut2_mem η₀ (d.glued.tgt.isRealization.rep_mem y η₀ hη₀))
    exact ⟨u, fun η hη => P₂.tgtAE u _ _ hu (hcut2_ae (glued_tgt_ae_eq d hη₀ hη))
      (hcut2_mem η (d.glued.tgt.isRealization.rep_mem y η hη))⟩
  have hsub_P2 : ∀ (u v : P₂.Y₀) (η ζ : FloerForms x₂.raw),
      P₂.tgtRel u η → P₂.tgtRel v ζ → P₂.tgtRel (u - v) (η - ζ) := fun u v η ζ hu hv => by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      P₂.tgtReal.rel_add u (-v) η (-ζ) hu (by simpa only [neg_one_smul] using P₂.tgtReal.rel_smul (-1 : ℝ) v ζ hv)
  exact exists_clm_of_rep_map (x₁ := x₃) (x₂ := x₂) d.glued.tgt.rel P₂.tgtRel
    d.glued.tgt.isRealization.exists_rep P₂.tgtReal.exists_rep
    d.glued.tgt.isRealization.rel_add d.glued.tgt.isRealization.rel_smul
    P₂.tgtReal.rel_add P₂.tgtReal.rel_smul hsub_P2 P₂.tgtReal.unique
    (target_ae_tendsto_zero d.glued.tgt) (mixedTarget_ae_tendsto_zero true P₂.tgtReal)
    (mixedTarget_zero_of_ae_zero true P₂.tgtReal) (cutY2Rep d A L)
    (cutY2Rep_add d A L) (cutY2Rep_smul d A L) hex
    (fun η hη => antiForm_tendsto_zero x₂ (fun n => cutY2Snd d A L (η n)) (by
      filter_upwards [hshift_vol.ae (hη 1)] with z hz
      have hz' : Tendsto (fun n => η n (z - !₂[0, L]) (planeDir 1)) atTop (𝓝 0) := by
        have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        rwa [this]
      by_cases h1 : z 1 - L ≤ -1
      · simpa only [cutY2Snd, if_pos h1] using hz'
      · by_cases h2 : 1 ≤ z 1 - L
        · simpa only [cutY2Snd, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => cutY2Snd d A L (η n) z) =
              fun n => tubeTransport A x₃.raw.liftMap x₂.raw.liftMap
                (fun s => 1 - floerStep (s - L)) (-L) (fun w => η n w (planeDir 1)) z := by
            funext n; simp only [cutY2Snd, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero A x₃.raw.liftMap x₂.raw.liftMap
            (fun s => 1 - floerStep (s - L)) (-L) hz))

set_option maxHeartbeats 800000 in
private theorem exists_glueY1_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁)
    (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ GlueY₁ : P₁.Y₀ →L[ℝ] d.glued.Y,
      ∀ y η, P₁.tgtRel y η → d.glued.tgt.rel (GlueY₁ y) (glueY1Rep d A L η) := by
  let x₁ := m₁.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, -L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord)).quasiMeasurePreserving
  have hglue1_ae : ∀ {η θ : FloerForms x₁.raw}, AEEqOnPlane η θ →
      AEEqOnPlane (glueY1Rep d A L η) (glueY1Rep d A L θ) := by
    intro η θ h
    filter_upwards [hshift_vol.ae h] with z hz
    have hz' : η (z - !₂[0, L]) = θ (z - !₂[0, L]) := by
      have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rwa [this]
    have hsnd : glueY1Snd d A L η z = glueY1Snd d A L θ z := by
      unfold glueY1Snd tubeTransport; split_ifs
      · rw [hz']
      · rfl
      · dsimp only; rw [hz]
    ext v; unfold glueY1Rep antiForm jField; dsimp only; rw [hsnd]
  have hglue1_mem : ∀ η₁ ∈ mixedTargetCarrier P₁.choice false,
      glueY1Rep d A L η₁ ∈ d.glued.tgt.choice.targetCarrier :=
    fun _ hη₁ => glueY1Rep_mem m₁ m₂ A C₁ P₁ L d hd hL4 hIn1 hIn3 hη₁
  have hex : ∀ y : P₁.Y₀, ∃ u : d.glued.Y, ∀ η, P₁.tgtRel y η →
      d.glued.tgt.rel u (glueY1Rep d A L η) := fun y => by
    obtain ⟨η₀, hη₀⟩ := P₁.tgtReal.exists_rep y
    obtain ⟨u, hu⟩ := d.glued.tgt.isRealization.surj (glueY1Rep d A L η₀)
      (hglue1_mem η₀ (P₁.tgtReal.rep_mem y η₀ hη₀))
    exact ⟨u, fun η hη => d.glued.tgt.ae_rep u _ _ hu (hglue1_ae (mixed_tgt_ae_eq P₁ hη₀ hη))
      (hglue1_mem η (P₁.tgtReal.rep_mem y η hη))⟩
  exact exists_clm_of_rep_map (x₁ := x₁) (x₂ := x₃) P₁.tgtRel d.glued.tgt.rel
    P₁.tgtReal.exists_rep d.glued.tgt.isRealization.exists_rep
    P₁.tgtReal.rel_add P₁.tgtReal.rel_smul
    d.glued.tgt.isRealization.rel_add d.glued.tgt.isRealization.rel_smul
    (fun _ _ _ _ hu hv => FloerOperatorBound.target_sub d.glued.tgt hu hv)
    d.glued.tgt.isRealization.unique
    (mixedTarget_ae_tendsto_zero false P₁.tgtReal) (target_ae_tendsto_zero d.glued.tgt)
    (target_zero_of_ae_zero d.glued.tgt) (glueY1Rep d A L)
    (glueY1Rep_add d A L) (glueY1Rep_smul d A L) hex
    (fun η hη => antiForm_tendsto_zero x₃ (fun n => glueY1Snd d A L (η n)) (by
      filter_upwards [hshift_vol.ae (hη 1)] with z hz
      have hz' : Tendsto (fun n => η n (z - !₂[0, L]) (planeDir 1)) atTop (𝓝 0) := by
        have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        rwa [this]
      by_cases h1 : 1 ≤ z 1
      · simpa only [glueY1Snd, if_pos h1] using hz'
      · by_cases h2 : z 1 ≤ -2
        · simpa only [glueY1Snd, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => glueY1Snd d A L (η n) z) =
              fun n => tubeTransport A x₁.raw.liftMap x₃.raw.liftMap
                (fun s => (s + 2).smoothTransition) (-L) (fun w => η n w (planeDir 1)) z := by
            funext n; simp only [glueY1Snd, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero A x₁.raw.liftMap x₃.raw.liftMap
            (fun s => (s + 2).smoothTransition) (-L) hz))

set_option maxHeartbeats 800000 in
private theorem exists_glueY2_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂)
    (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL4 : 4 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ GlueY₂ : P₂.Y₀ →L[ℝ] d.glued.Y,
      ∀ y η, P₂.tgtRel y η → d.glued.tgt.rel (GlueY₂ y) (glueY2Rep d A L η) := by
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)).quasiMeasurePreserving
  have hglue2_ae : ∀ {η θ : FloerForms x₂.raw}, AEEqOnPlane η θ →
      AEEqOnPlane (glueY2Rep d A L η) (glueY2Rep d A L θ) := by
    intro η θ h
    filter_upwards [hshift_vol.ae h] with z hz
    have hsnd : glueY2Snd d A L η z = glueY2Snd d A L θ z := by
      unfold glueY2Snd tubeTransport; split_ifs
      · rw [hz]
      · rfl
      · dsimp only; rw [hz]
    ext v; unfold glueY2Rep antiForm jField; dsimp only; rw [hsnd]
  have hglue2_mem : ∀ η₂ ∈ mixedTargetCarrier P₂.choice true,
      glueY2Rep d A L η₂ ∈ d.glued.tgt.choice.targetCarrier :=
    fun _ hη₂ => glueY2Rep_mem m₁ m₂ A C₂ P₂ L d hd hL4 hIn2 hIn3 hη₂
  have hex : ∀ y : P₂.Y₀, ∃ u : d.glued.Y, ∀ η, P₂.tgtRel y η →
      d.glued.tgt.rel u (glueY2Rep d A L η) := fun y => by
    obtain ⟨η₀, hη₀⟩ := P₂.tgtReal.exists_rep y
    obtain ⟨u, hu⟩ := d.glued.tgt.isRealization.surj (glueY2Rep d A L η₀)
      (hglue2_mem η₀ (P₂.tgtReal.rep_mem y η₀ hη₀))
    exact ⟨u, fun η hη => d.glued.tgt.ae_rep u _ _ hu (hglue2_ae (mixed_tgt_ae_eq P₂ hη₀ hη))
      (hglue2_mem η (P₂.tgtReal.rep_mem y η hη))⟩
  exact exists_clm_of_rep_map (x₁ := x₂) (x₂ := x₃) P₂.tgtRel d.glued.tgt.rel
    P₂.tgtReal.exists_rep d.glued.tgt.isRealization.exists_rep
    P₂.tgtReal.rel_add P₂.tgtReal.rel_smul
    d.glued.tgt.isRealization.rel_add d.glued.tgt.isRealization.rel_smul
    (fun _ _ _ _ hu hv => FloerOperatorBound.target_sub d.glued.tgt hu hv)
    d.glued.tgt.isRealization.unique
    (mixedTarget_ae_tendsto_zero true P₂.tgtReal) (target_ae_tendsto_zero d.glued.tgt)
    (target_zero_of_ae_zero d.glued.tgt) (glueY2Rep d A L)
    (glueY2Rep_add d A L) (glueY2Rep_smul d A L) hex
    (fun η hη => antiForm_tendsto_zero x₃ (fun n => glueY2Snd d A L (η n)) (by
      filter_upwards [hshift_vol.ae (hη 1)] with z hz
      by_cases h1 : z 1 ≤ -1
      · simpa only [glueY2Snd, if_pos h1] using hz
      · by_cases h2 : 2 ≤ z 1
        · simpa only [glueY2Snd, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => glueY2Snd d A L (η n) z) =
              fun n => tubeTransport A x₂.raw.liftMap x₃.raw.liftMap
                (fun s => (2 - s).smoothTransition) L (fun w => η n w (planeDir 1)) z := by
            funext n; simp only [glueY2Snd, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero A x₂.raw.liftMap x₃.raw.liftMap
            (fun s => (2 - s).smoothTransition) L hz))

private theorem glue_cut_ae
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (L : ℝ) (d : FloerGluingDiagram m₁ m₂)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ 4 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {y : d.glued.Y} {η : FloerForms d.glued.stage.includeData.1.raw}
    (hη : d.glued.tgt.rel y η) :
    AEEqOnPlane (glueY1Rep d A L (cutY1Rep d A L η) +
      glueY2Rep d A L (cutY2Rep d A L η)) η := by
  let x₁ := m₁.stage.includeData.1
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  filter_upwards [(d.glued.tgt.isRealization.rep_mem y η hη).2.1] with z hz
  have hsnd_sum : glueY1Snd d A L (cutY1Rep d A L η) z +
      glueY2Snd d A L (cutY2Rep d A L η) z = η z (planeDir 1) := by
    by_cases hge1 : 1 ≤ z 1
    · have hg1 : glueY1Snd d A L (cutY1Rep d A L η) z = η z (planeDir 1) := by
        unfold glueY1Snd; rw [if_pos hge1, cutY1Rep, antiForm_neg_jField_one]
        unfold cutY1Snd
        have hz1 : 1 ≤ (z - !₂[0, L]) 1 + L := by
          change 1 ≤ (z 1 - L) + L; linarith
        rw [if_pos hz1, sub_add_cancel]
      have hg2 : glueY2Snd d A L (cutY2Rep d A L η) z = 0 := by
        unfold glueY2Snd
        rw [if_neg (by linarith)]
        by_cases hge2 : 2 ≤ z 1
        · rw [if_pos hge2]
        · rw [if_neg hge2]
          unfold tubeTransport; dsimp only
          rw [cutY2Rep, antiForm_neg_jField_one]
          have hz2 : cutY2Snd d A L η (z + !₂[0, L]) = 0 := by
            unfold cutY2Snd
            have h1' : 1 ≤ (z + !₂[0, L]) 1 - L := by
              change 1 ≤ (z 1 + L) - L; linarith
            rw [if_neg (by linarith), if_pos h1']
          rw [hz2, map_zero, map_zero, smul_zero]
      rw [hg1, hg2, add_zero]
    · by_cases hle1 : z 1 ≤ -1
      · have hg1 : glueY1Snd d A L (cutY1Rep d A L η) z = 0 := by
          unfold glueY1Snd; rw [if_neg hge1]
          by_cases hle2 : z 1 ≤ -2
          · rw [if_pos hle2]
          · rw [if_neg hle2]
            unfold tubeTransport; dsimp only
            rw [cutY1Rep, antiForm_neg_jField_one]
            have hz1 : cutY1Snd d A L η (z + !₂[0, -L]) = 0 := by
              unfold cutY1Snd
              have h1' : (z + !₂[0, -L]) 1 + L ≤ -1 := by
                change (z 1 + -L) + L ≤ -1; linarith
              rw [if_neg (by linarith), if_pos h1']
            rw [hz1, map_zero, map_zero, smul_zero]
        have hg2 : glueY2Snd d A L (cutY2Rep d A L η) z = η z (planeDir 1) := by
          unfold glueY2Snd; rw [if_pos hle1, cutY2Rep, antiForm_neg_jField_one]
          unfold cutY2Snd
          have hz2 : (z + !₂[0, L]) 1 - L ≤ -1 := by
            change (z 1 + L) - L ≤ -1; linarith
          rw [if_pos hz2, add_sub_cancel_right]
        rw [hg1, hg2, zero_add]
      · have habs : |z 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hst1 : Real.smoothTransition (z 1 + 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have hst2 : Real.smoothTransition (2 - z 1) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have h0_m : ((z + !₂[0, -L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        have h0_p : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
        have h1_m : (z + !₂[0, -L]) 1 = z 1 - L := by simp [sub_eq_add_neg]
        have h1_p : (z + !₂[0, L]) 1 = z 1 + L := rfl
        have hin1 : x₁.raw.liftMap (z + !₂[0, -L]) ∈ A.image (z 0 : FloerTime) := by
          change m₁.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) ∈ _
          rw [h0_m, h1_m]; exact hIn1 _ _ (by linarith)
        have hin2 : x₂.raw.liftMap (z + !₂[0, L]) ∈ A.image (z 0 : FloerTime) := by
          change m₂.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) ∈ _
          rw [h0_p, h1_p]; exact hIn2 _ _ (by linarith)
        have hin3 : x₃.raw.liftMap z ∈ A.image (z 0 : FloerTime) := by
          change d.glued.stage.map.u ((z 0 : FloerTime), z 1) ∈ _
          exact hIn3 _ _ (by linarith [habs])
        have hg1 : glueY1Snd d A L (cutY1Rep d A L η) z =
            (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
              (A.log (z 0 : FloerTime) (x₃.raw.liftMap z)))
              (floerStep (z 1) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
                (x₃.raw.liftMap z) (η z (planeDir 1)))) := by
          unfold glueY1Snd; rw [if_neg hge1, if_neg (by linarith)]
          unfold tubeTransport; dsimp only; rw [hst1, one_smul, cutY1Rep, antiForm_neg_jField_one]
          unfold cutY1Snd
          rw [if_neg (by rw [h1_m]; linarith), if_neg (by rw [h1_m]; linarith)]
          unfold tubeTransport; dsimp only
          have hadd_cancel : z + !₂[0, -L] + !₂[0, L] = z := by ext i; fin_cases i <;> simp
          rw [h0_m, h1_m, sub_add_cancel, hadd_cancel, _root_.map_smul]
          exact congrArg _ (congrArg (floerStep (z 1) • ·) (mfderiv_tube_log_exp A _ hin1 _))
        have hg2 : glueY2Snd d A L (cutY2Rep d A L η) z =
            (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
              (A.log (z 0 : FloerTime) (x₃.raw.liftMap z)))
              ((1 - floerStep (z 1)) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
                (x₃.raw.liftMap z) (η z (planeDir 1)))) := by
          unfold glueY2Snd; rw [if_neg hle1, if_neg (by linarith)]
          unfold tubeTransport; dsimp only; rw [hst2, one_smul, cutY2Rep, antiForm_neg_jField_one]
          unfold cutY2Snd
          rw [if_neg (by rw [h1_p]; linarith), if_neg (by rw [h1_p]; linarith)]
          unfold tubeTransport; dsimp only
          have hadd_cancel : z + !₂[0, L] + !₂[0, -L] = z := by ext i; fin_cases i <;> simp
          rw [h0_p, h1_p, add_sub_cancel_right, hadd_cancel, _root_.map_smul]
          exact congrArg _ (congrArg ((1 - floerStep (z 1)) • ·) (mfderiv_tube_log_exp A _ hin2 _))
        rw [hg1, hg2]
        have hlin := (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
          (A.log (z 0 : FloerTime) (x₃.raw.liftMap z))).map_add
          (floerStep (z 1) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
            (x₃.raw.liftMap z) (η z (planeDir 1))))
          ((1 - floerStep (z 1)) • (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
            (x₃.raw.liftMap z) (η z (planeDir 1))))
        rw [← hlin, ← add_smul, add_sub_cancel, one_smul, mfderiv_tube_exp_log A _ hin3]
  rw [glueY1Rep, glueY2Rep, ← antiForm_neg_jField_add]
  have h1 : (fun w => glueY1Snd d A L (cutY1Rep d A L η) w +
      glueY2Snd d A L (cutY2Rep d A L η) w) z = η z (planeDir 1) := hsnd_sum
  have heq_z : antiForm x₃ (fun w => -(jField x₃.raw
      (fun u => glueY1Snd d A L (cutY1Rep d A L η) u +
        glueY2Snd d A L (cutY2Rep d A L η) u) w)) z =
      antiForm x₃ (fun w => -(jField x₃.raw (fun u => η u (planeDir 1)) w)) z := by
    unfold antiForm jField; simp [h1]
  rw [heq_z]
  exact antiForm_neg_jField_eq_of_antilinear x₃ hz

private theorem cutY_isNeckCutRep
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    {y : d.glued.Y} {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    {y₁ : P₁.Y₀} {y₂ : P₂.Y₀}
    (hη : d.glued.tgt.rel y η)
    (hy₁ : P₁.tgtRel y₁ (cutY1Rep d A L η))
    (hy₂ : P₂.tgtRel y₂ (cutY2Rep d A L η)) :
    IsNeckCutRep d A L P₁ P₂ η y₁ y₂ := by
  let x₁ := m₁.stage.includeData.1
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hshift_vol : ∀ c₀ : ℝ,
      Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, c₀]) volume volume :=
    fun c₀ => (measurePreserving_add_right volume (!₂[0, c₀] : PlaneCoord)).quasiMeasurePreserving
  refine ⟨cutY1Rep d A L η, cutY2Rep d A L η, hy₁, hy₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun z hz => by
      have hs0 : cutY1Snd d A L η z = 0 := by unfold cutY1Snd; rw [if_neg (by linarith), if_pos hz]
      unfold cutY1Rep antiForm jField; ext v; simp [hs0]
  · have hsh := (hshift_vol L).ae (d.glued.tgt.isRealization.rep_mem y η hη).2.1
    filter_upwards [hsh] with z hz hge
    have hs1 : cutY1Snd d A L η z = η (z + !₂[0, L]) (planeDir 1) := by
      unfold cutY1Snd; rw [if_pos hge]; rfl
    have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
    have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
    have hlift : x₁.raw.liftMap z = x₃.raw.liftMap (z + !₂[0, L]) := by
      change m₁.stage.map.u ((z 0 : FloerTime), z 1) =
        d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
      rw [h0, h1, hd.2.2.2.2.2.1 _ _ hge, add_sub_cancel_right]
    have hJ : x₁.raw.path.J (z 1) = x₃.raw.path.J ((z + !₂[0, L]) 1) := by
      rw [h1]; have := (hd.2.2.2.1 (z 1 + L) (by linarith)).2
      rw [add_sub_cancel_right] at this; exact this.symm
    have heq_z : cutY1Rep d A L η z =
        antiForm x₃ (fun w => -(jField x₃.raw (fun u => η u (planeDir 1)) w)) (z + !₂[0, L]) := by
      change antiForm x₁ (fun w => -(jField x₁.raw (cutY1Snd d A L η) w)) z = _
      unfold antiForm jField; simp only [hs1, hJ, hlift, h1]; rw [hlift]; rfl
    rw [heq_z]; exact antiForm_neg_jField_eq_of_antilinear x₃ hz
  · exact Eventually.of_forall fun z hz => by
      rw [cutY1Rep, antiForm_neg_jField_one]
      have habs := abs_le.mp hz
      have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
      have hin1 : floerPoint m₁.stage.map z ∈ A.image (z 0 : FloerTime) :=
        hIn1 _ _ (by linarith)
      unfold cutY1Snd
      by_cases h1 : 1 ≤ z 1 + L
      · rw [if_pos h1]
        have hst : floerStep (z 1 + L) = 1 := by
          unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hst, one_smul]
        unfold gluingNeckTubeExpr
        have hu : floerPoint m₁.stage.map z = floerPoint d.glued.stage.map (z + !₂[0, L]) := by
          unfold floerPoint
          have hy1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
          rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1, add_sub_cancel_right]
        rw [h0, hu]; rfl
      · by_cases h2 : z 1 + L ≤ -1
        · rw [if_neg h1, if_pos h2, map_zero]
          have hst : floerStep (z 1 + L) = 0 := by
            unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hst, zero_smul]
        · rw [if_neg h1, if_neg h2]
          unfold tubeTransport gluingNeckTubeExpr; dsimp only
          rw [_root_.map_smul]
          change floerStep (z 1 + L) •
            (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₁.stage.map z))
              ((mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
                  (A.log (z 0 : FloerTime) (floerPoint m₁.stage.map z)))
                ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
                    (floerPoint d.glued.stage.map (z + !₂[0, L])))
                  (η (z + !₂[0, L]) (planeDir 1)))) = _
          rw [mfderiv_tube_log_exp A _ hin1, h0]
  · exact Eventually.of_forall fun z hz => by
      have hs0 : cutY2Snd d A L η z = 0 := by unfold cutY2Snd; rw [if_neg (by linarith), if_pos hz]
      unfold cutY2Rep antiForm jField; ext v; simp [hs0]
  · have hsh := (hshift_vol (-L)).ae (d.glued.tgt.isRealization.rep_mem y η hη).2.1
    filter_upwards [hsh] with z hz hle
    have hsub : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have hz' : ∀ v, η (z - !₂[0, L]) (planeRot v) =
        -((x₃.raw.path.J ((z - !₂[0, L]) 1)).endo (x₃.raw.liftMap (z - !₂[0, L])))
          (η (z - !₂[0, L]) v) := by rwa [hsub]
    have hs1 : cutY2Snd d A L η z = η (z - !₂[0, L]) (planeDir 1) := by
      unfold cutY2Snd; rw [if_pos hle]; rfl
    have h0 : (z - !₂[0, L]) 0 = z 0 := by simp
    have h1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
    have hlift : x₂.raw.liftMap z = x₃.raw.liftMap (z - !₂[0, L]) := by
      change m₂.stage.map.u ((z 0 : FloerTime), z 1) =
        d.glued.stage.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1)
      rw [h0, h1, hd.2.2.2.2.2.2.1 _ _ hle, sub_add_cancel]
    have hJ : x₂.raw.path.J (z 1) = x₃.raw.path.J ((z - !₂[0, L]) 1) := by
      rw [h1]; have := (hd.2.2.2.2.1 (z 1 - L) (by linarith)).2
      rw [sub_add_cancel] at this; exact this.symm
    have heq_z : cutY2Rep d A L η z =
        antiForm x₃ (fun w => -(jField x₃.raw (fun u => η u (planeDir 1)) w)) (z - !₂[0, L]) := by
      change antiForm x₂ (fun w => -(jField x₂.raw (cutY2Snd d A L η) w)) z = _
      unfold antiForm jField; simp only [hs1, hJ, hlift, h1]; rw [hlift]; rfl
    rw [heq_z]; exact antiForm_neg_jField_eq_of_antilinear x₃ hz'
  · exact Eventually.of_forall fun z hz => by
      rw [cutY2Rep, antiForm_neg_jField_one]
      have habs := abs_le.mp hz
      have h0 : ((z - !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by congr 1; simp
      have hsub : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have hin2 : floerPoint m₂.stage.map z ∈ A.image (z 0 : FloerTime) :=
        hIn2 _ _ (by linarith)
      unfold cutY2Snd
      by_cases h1 : z 1 - L ≤ -1
      · rw [if_pos h1]
        have hst : 1 - floerStep (z 1 - L) = 1 := by
          rw [show floerStep (z 1 - L) = 0 from by
            unfold floerStep; exact Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
        rw [hst, one_smul]
        unfold gluingNeckTubeExpr
        have hu : floerPoint m₂.stage.map z = floerPoint d.glued.stage.map (z - !₂[0, L]) := by
          unfold floerPoint
          have hy1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
          rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1, sub_add_cancel]
        rw [h0, hu]; rfl
      · by_cases h2 : 1 ≤ z 1 - L
        · rw [if_neg h1, if_pos h2, map_zero]
          have hst : 1 - floerStep (z 1 - L) = 0 := by
            rw [show floerStep (z 1 - L) = 1 from by
              unfold floerStep; exact Real.smoothTransition.one_of_one_le (by linarith), sub_self]
          rw [hst, zero_smul]
        · rw [if_neg h1, if_neg h2]
          unfold tubeTransport gluingNeckTubeExpr; dsimp only
          rw [_root_.map_smul]
          change (1 - floerStep (z 1 - L)) •
            (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₂.stage.map z))
              ((mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
                  (A.log (z 0 : FloerTime) (floerPoint m₂.stage.map z)))
                ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
                    (floerPoint d.glued.stage.map (z + !₂[0, -L])))
                  (η (z + !₂[0, -L]) (planeDir 1)))) = _
          rw [mfderiv_tube_log_exp A _ hin2, h0, hsub]

/-- Existence of `GluingCutData` for sufficiently large neck length `L`. -/
theorem exists_gluingCutData
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L₀ ≤ L →
      Nonempty (GluingCutData d A L P₁ P₂) := by
  obtain ⟨L_tube, hL_tube4, hTube⟩ := exists_neck_inTube m₁ m₂ A
  refine ⟨max L_tube (max (P₁.choice.cut + 4) (P₂.choice.cut + 4)),
    le_trans hL_tube4 (le_max_left _ _), fun L d hd hL => ?_⟩
  have hL_tube : L_tube ≤ L := le_trans (le_max_left _ _) hL
  have hL4 : 4 ≤ L := le_trans hL_tube4 hL_tube
  obtain ⟨hIn1, hIn2, hIn3⟩ := hTube L d hd hL_tube
  obtain ⟨CutY₁, hCutY₁_rep⟩ := exists_cutY1_clm m₁ m₂ A C₁ P₁ L d hd hL4 hIn1 hIn3
  obtain ⟨CutY₂, hCutY₂_rep⟩ := exists_cutY2_clm m₁ m₂ A C₂ P₂ L d hd hL4 hIn2 hIn3
  obtain ⟨GlueY₁, hGlueY₁_rep⟩ := exists_glueY1_clm m₁ m₂ A C₁ P₁ L d hd hL4 hIn1 hIn3
  obtain ⟨GlueY₂, hGlueY₂_rep⟩ := exists_glueY2_clm m₁ m₂ A C₂ P₂ L d hd hL4 hIn2 hIn3
  let CutY : d.glued.Y →L[ℝ] P₁.Y₀ × P₂.Y₀ := CutY₁.prod CutY₂
  let GlueY : P₁.Y₀ × P₂.Y₀ →L[ℝ] d.glued.Y :=
    GlueY₁.comp (ContinuousLinearMap.fst ℝ P₁.Y₀ P₂.Y₀) +
      GlueY₂.comp (ContinuousLinearMap.snd ℝ P₁.Y₀ P₂.Y₀)
  refine ⟨⟨CutY, GlueY, fun y => ?_, fun y η hη =>
    cutY_isNeckCutRep m₁ m₂ A C₁ C₂ P₁ P₂ L d hd hIn1 hIn2 hη
      (hCutY₁_rep y η hη) (hCutY₂_rep y η hη)⟩⟩
  obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
  have h1 := hGlueY₁_rep _ _ (hCutY₁_rep y η hη)
  have h2 := hGlueY₂_rep _ _ (hCutY₂_rep y η hη)
  have hsum := d.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
  exact d.glued.tgt.isRealization.unique _ _ η
    (d.glued.tgt.ae_rep _ _ η hsum (glue_cut_ae m₁ m₂ A L d hIn1 hIn2 hIn3 hη)
      (d.glued.tgt.isRealization.rep_mem y η hη)) hη

/-- Adapted Banach target space `Y_ad := LinearMap.range CutY.toLinearMap` with continuous linear
equivalence `eY : d.glued.Y ≃L[ℝ] Y_ad` satisfying `‖eY y‖ ≤ ‖CutY y‖`. -/
def adaptedTarget
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    (G : GluingCutData d A L P₁ P₂) :
    Submodule ℝ (P₁.Y₀ × P₂.Y₀) :=
  LinearMap.range G.CutY.toLinearMap

theorem adaptedTarget_isClosed
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    (G : GluingCutData d A L P₁ P₂) :
    IsClosed (adaptedTarget G : Set (P₁.Y₀ × P₂.Y₀)) := by
  have heq : (adaptedTarget G : Set (P₁.Y₀ × P₂.Y₀)) =
      (fun z => ‖(G.CutY.comp G.GlueY - ContinuousLinearMap.id ℝ (P₁.Y₀ × P₂.Y₀)) z‖) ⁻¹' {0} := by
    ext z; simp only [SetLike.mem_coe, adaptedTarget, LinearMap.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff, norm_eq_zero, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩; exact congrArg G.CutY (G.glue_cut y)
    · intro h; exact ⟨G.GlueY z, h⟩
  rw [heq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.continuous _).norm

instance adaptedTarget_completeSpace
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    (G : GluingCutData d A L P₁ P₂) :
    CompleteSpace (adaptedTarget G) :=
  (adaptedTarget_isClosed G).completeSpace_coe

def adaptedTargetEquiv
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    (G : GluingCutData d A L P₁ P₂) :
    d.glued.Y ≃L[ℝ] adaptedTarget G where
  toFun y := ⟨G.CutY y, ⟨y, rfl⟩⟩
  invFun z := G.GlueY z.1
  map_add' y₁ y₂ := Subtype.ext (G.CutY.map_add y₁ y₂)
  map_smul' r y := Subtype.ext (G.CutY.map_smul r y)
  left_inv y := G.glue_cut y
  right_inv z := Subtype.ext (by rcases z with ⟨_, ⟨y, rfl⟩⟩; exact congrArg G.CutY (G.glue_cut y))
  continuous_toFun := G.CutY.continuous.subtype_mk _
  continuous_invFun := G.GlueY.continuous.comp continuous_subtype_val

theorem adaptedTargetEquiv_norm_le
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    (G : GluingCutData d A L P₁ P₂) (y : d.glued.Y) :
    ‖adaptedTargetEquiv G y‖ ≤ ‖G.CutY y‖ :=
  le_rfl

end BuildCutGlue

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
