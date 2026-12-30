import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedSpace
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Linearized Floer operator, inclusions, density, and right inverse on mixed-weight models

Constructs for any `x : FloerOperatorDatum`, `b₀ : Bool`, and `FloerNormChoice` `c` with
`2 ≤ c.cut`:
1. The zeroth-order commutator operator `B_half : W_c →L[ℝ] Y_c` representing `halfCommForm x b₀`
   (bounded by the closed graph theorem).
2. The mixed-weight linearized Floer operator `D := eTgt.symm ∘ (D_c + B_half) ∘ eSrc : W₀ →L[ℝ] Y₀`
   satisfying the exact weak Floer equation and `D_compat`.
3. Continuous inclusions `ιW : m.W →L[ℝ] W₀`, `ιY : m.Y →L[ℝ] Y₀` with `D (ιW w) = ιY (m.op w)`
   and `Dense (Set.range ιY)`.
4. Assembly of `MixedWeightPiece m b₀ A C` from `fredholmCondition D`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. The zeroth-order commutator form `halfCommForm` -/

/-- The scalar profile `-(x.raw.δ / 2) * deriv (halfSmooth b₀) (y 1)`. -/
def halfCommScalar (x : FloerOperatorDatum) (b₀ : Bool) (s : ℝ) : ℝ :=
  -(x.raw.δ / 2) * deriv (halfSmooth b₀) s

/-- The zeroth-order `(0, 1)`-form commutator arising from conjugating the linearized Floer
operator by `halfExpWeight b₀ (-x.raw.δ)`. -/
def halfCommForm (x : FloerOperatorDatum) (b₀ : Bool) (ξ : FloerAlong x.raw) :
    FloerForms x.raw :=
  fun y => halfCommScalar x b₀ (y 1) • antiForm x (jField x.raw ξ) y

theorem contDiff_deriv_halfSmooth (b₀ : Bool) : ContDiff ℝ ∞ (deriv (halfSmooth b₀)) := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ (halfSmooth b₀) s (1 : ℝ)) :=
    ((contDiff_halfSmooth b₀).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply
      contDiff_const
  have heq : deriv (halfSmooth b₀) = fun s : ℝ => fderiv ℝ (halfSmooth b₀) s (1 : ℝ) := by
    funext s
    have hd : HasDerivAt (halfSmooth b₀) (deriv (halfSmooth b₀) s) s :=
      ((contDiff_halfSmooth b₀).differentiable (by simp) s).hasDerivAt
    have h2 := congrArg (fun L => L (1 : ℝ)) hd.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
    exact h2.symm
  rwa [heq]

theorem contDiff_halfCommScalar (x : FloerOperatorDatum) (b₀ : Bool) :
    ContDiff ℝ ∞ (halfCommScalar x b₀) :=
  contDiff_const.mul (contDiff_deriv_halfSmooth b₀)

theorem deriv_halfSmooth_const_outside (b₀ : Bool) :
    (∀ s : ℝ, 2 < s → deriv (halfSmooth b₀) s = if b₀ then 1 else 0) ∧
    (∀ s : ℝ, s < -2 → deriv (halfSmooth b₀) s = if b₀ then 0 else -1) := by
  cases b₀ with
  | true =>
    constructor
    · intro s hs
      have hev : halfSmooth true =ᶠ[𝓝 s] id := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        exact halfSmooth_true_of_two_le (le_of_lt ht)
      rw [hev.deriv_eq]
      simp [deriv_id'']
    · intro s hs
      have hev : halfSmooth true =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
        exact halfSmooth_true_of_le_one (le_of_lt (lt_trans ht (by norm_num)))
      rw [hev.deriv_eq, deriv_const]
      rfl
  | false =>
    constructor
    · intro s hs
      have hev : halfSmooth false =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        exact halfSmooth_false_of_neg_one_le (le_of_lt (lt_trans (by norm_num) ht))
      rw [hev.deriv_eq, deriv_const]
      rfl
    · intro s hs
      have hev : halfSmooth false =ᶠ[𝓝 s] fun t => -t := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
        exact halfSmooth_false_of_le_neg_two (le_of_lt ht)
      rw [hev.deriv_eq, deriv_neg'']
      rfl

theorem exists_halfCommScalar_deriv_bound (x : FloerOperatorDatum) (b₀ : Bool) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (halfCommScalar x b₀) s| ≤ B := by
  have hsm := contDiff_halfCommScalar x b₀
  have hbd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |iteratedDeriv r (halfCommScalar x b₀) s| ≤ C := by
    intro r
    have hcont : Continuous (iteratedDeriv r (halfCommScalar x b₀)) := by
      have : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n (halfCommScalar x b₀)) := by
        intro n
        induction n with
        | zero => simpa only [iteratedDeriv_zero] using hsm
        | succ n ih =>
          rw [iteratedDeriv_succ, contDiff_infty]
          intro k
          have h1 : ContDiff ℝ ((k : ℕ∞) + 1) (iteratedDeriv n (halfCommScalar x b₀)) := by
            simpa only [Nat.cast_succ] using contDiff_infty.mp ih (k + 1)
          exact (contDiff_succ_iff_deriv.mp h1).2.2
      exact (this r).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max (max C 0) (|x.raw.δ / 2| + 1), by positivity, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (-2 : ℝ) 2
    · have h := hC s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left C 0).trans (le_max_left _ _))
    · have hor : s < -2 ∨ 2 < s := by
        by_contra h; push_neg at h; exact hs h
      have hconst_pos : ∀ t, 2 < t → halfCommScalar x b₀ t =
          -(x.raw.δ / 2) * (if b₀ then 1 else 0) := fun t ht => by
        simp only [halfCommScalar, (deriv_halfSmooth_const_outside b₀).1 t ht]
      have hconst_neg : ∀ t, t < -2 → halfCommScalar x b₀ t =
          -(x.raw.δ / 2) * (if b₀ then 0 else -1) := fun t ht => by
        simp only [halfCommScalar, (deriv_halfSmooth_const_outside b₀).2 t ht]
      cases r with
      | zero =>
        rw [iteratedDeriv_zero]
        rcases hor with hlt | hgt
        · rw [hconst_neg s hlt]
          cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero, mul_neg,
            mul_one, neg_neg]
          · exact le_trans (by linarith [abs_nonneg (x.raw.δ / 2)]) (le_max_right _ _)
          · positivity
        · rw [hconst_pos s hgt]
          cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero, mul_one,
            abs_neg]
          · positivity
          · exact le_trans (by linarith [abs_nonneg (x.raw.δ / 2)]) (le_max_right _ _)
      | succ r =>
        have hzero : iteratedDeriv (r + 1) (halfCommScalar x b₀) s = 0 := by
          rcases hor with hlt | hgt
          · have hev : halfCommScalar x b₀ =ᶠ[𝓝 s]
                fun _ => -(x.raw.δ / 2) * (if b₀ then 0 else -1) := by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
              exact hconst_neg t ht
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => -(x.raw.δ / 2) * (if b₀ then (0 : ℝ) else -1)) =
                fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hlt hs hC hcont C hconst_pos hconst_neg
            induction r generalizing s with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
          · have hev : halfCommScalar x b₀ =ᶠ[𝓝 s]
                fun _ => -(x.raw.δ / 2) * (if b₀ then 1 else 0) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
              exact hconst_pos t ht
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => -(x.raw.δ / 2) * (if b₀ then (1 : ℝ) else 0)) =
                fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hgt hs hC hcont C hconst_pos hconst_neg
            induction r generalizing s with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
        rw [hzero, abs_zero]
        positivity
  choose Cr hCr0 hCr using hbd
  exact ⟨∑ r ∈ Finset.range (m + 1), Cr r, Finset.sum_nonneg fun r _ => hCr0 r, fun r hr s =>
    (hCr r s).trans (Finset.single_le_sum (fun j _ => hCr0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))⟩

theorem halfCommForm_add (x : FloerOperatorDatum) (b₀ : Bool) (ξ₁ ξ₂ : FloerAlong x.raw) :
    halfCommForm x b₀ (ξ₁ + ξ₂) = halfCommForm x b₀ ξ₁ + halfCommForm x b₀ ξ₂ := by
  funext y
  ext v
  simp only [halfCommForm, Pi.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, antiForm_apply, jField, map_add, smul_add]
  abel

theorem halfCommForm_smul (x : FloerOperatorDatum) (b₀ : Bool) (r : ℝ) (ξ : FloerAlong x.raw) :
    halfCommForm x b₀ (r • ξ) = r • halfCommForm x b₀ ξ := by
  funext y
  ext v
  simp only [halfCommForm, Pi.smul_apply, ContinuousLinearMap.smul_apply, antiForm_apply,
    jField, _root_.map_smul, smul_add]
  module

/-- Construct a `FloerNormChoice` with `c'.cut` large enough that `J` is constant on both ends
and `map.outward b y ∈ (c'.tube b).image` for `c'.cut - 1/2 ≤ y 1`. -/
private theorem exists_large_normChoice (x : FloerOperatorDatum) (c0 : FloerNormChoice x.raw) :
    ∃ c' : FloerNormChoice x.raw,
      (∀ s, c'.cut ≤ s → x.raw.path.J s = x.raw.path.plus) ∧
      (∀ s, s ≤ -c'.cut → x.raw.path.J s = x.raw.path.minus) ∧
      (∀ (b : Bool) (y : PlaneCoord), c'.cut - 1 / 2 ≤ y 1 →
        x.raw.map.outward b y ∈ (c'.tube b).image (y 0 : FloerTime)) := by
  obtain ⟨sP, hsP⟩ := eventually_atTop.mp x.raw.path.atPlus
  obtain ⟨sM, hsM⟩ := eventually_atBot.mp x.raw.path.atMinus
  let M : ℝ := max (max c0.cut 2) (max sP (-sM)) + 1
  have hM0 : 0 ≤ M := by
    have : (2 : ℝ) ≤ max (max c0.cut 2) (max sP (-sM)) :=
      (le_max_right c0.cut 2).trans (le_max_left _ _)
    dsimp only [M]; linarith
  have hM_c0 : c0.cut ≤ M - 1 / 2 := by
    have : c0.cut ≤ max (max c0.cut 2) (max sP (-sM)) :=
      (le_max_left c0.cut 2).trans (le_max_left _ _)
    dsimp only [M]; linarith
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let g : ℝ × ℝ → PlaneCoord := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
    have hg_cont : Continuous g :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hKeq : K = g '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, ?_⟩
        ext i; fin_cases i <;> simp [g, planeDir]
      · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
        have h0 : g z 0 = z.1 := by simp [g, planeDir]
        have h1 : g z 1 = z.2 := by simp [g, planeDir]
        exact ⟨by rw [h0]; exact hz0.1, by rw [h0]; exact hz0.2, by rw [h1]; exact abs_le.mpr hz1⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image hg_cont
  letI := x.raw.target.σ.manifold
  letI := x.raw.target.σ.finite
  let dimE : ℕ := (c0.tube true).n
  let frE : x.raw.target.E ≃L[ℝ] (Fin dimE → ℝ) := ((c0.tube true).frame (0 : FloerTime)).symm
  have hcov : ∀ y₀ ∈ K, ∃ r : ℝ, 0 < r ∧
      x.raw.map.inPatch (x.raw.map.outward true y₀) (ball y₀ r) := by
    intro y₀ _
    let base : x.raw.target.M := x.raw.map.outward true y₀
    have hopen : IsOpen ((x.raw.map.outward true) ⁻¹' (extChartAt x.raw.target.I base).source) :=
      (isOpen_extChartAt_source base).preimage (Tube.outward_cont x.raw.map true)
    have hmem : y₀ ∈ (x.raw.map.outward true) ⁻¹' (extChartAt x.raw.target.I base).source :=
      mem_extChartAt_source base
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
    refine ⟨r₁ / 2, half_pos hr₁, fun y hy => ?_⟩
    have hdist : dist y y₀ ≤ r₁ / 2 := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    exact hball (mem_ball.mpr (by linarith))
  choose rad hrad_pos hrad_in using hcov
  have hKcov : K ⊆ ⋃ (y₀ : K), ball y₀.1 (rad y₀.1 y₀.2) := fun y₀ hy₀ =>
    Set.mem_iUnion.mpr ⟨⟨y₀, hy₀⟩, mem_ball_self (hrad_pos y₀ hy₀)⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun y₀ : K => ball y₀.1 (rad y₀.1 y₀.2))
    (fun _ => isOpen_ball) hKcov
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let patches : Fin s.card → FloerPatch x.raw := fun j =>
    let y₀ := (eFin j).1
    { base := x.raw.map.outward true y₀.1
      dim := dimE
      frame := frE
      region := ball y₀.1 (rad y₀.1 y₀.2)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall y₀.1 (rad y₀.1 y₀.2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      inPatch := hrad_in y₀.1 y₀.2 }
  let c' : FloerNormChoice x.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := c0.tube
      inTube := fun b y hy => c0.inTube b y (le_trans (le_trans hM_c0 (by linarith)) hy)
      m := s.card
      patch := patches
      covers := fun y hy => by
        obtain ⟨y₀, hy₀s, hyb⟩ := Set.mem_iUnion₂.mp (hs hy)
        exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨y₀, hy₀s⟩, by simpa [patches] using hyb⟩ }
  refine ⟨c', fun t ht => (hsP t ?_).2, fun t ht => (hsM t ?_).2, fun b y hy => c0.inTube b y (by linarith [hM_c0])⟩
  · have : sP ≤ max (max c0.cut 2) (max sP (-sM)) := (le_max_left sP (-sM)).trans (le_max_right _ _)
    dsimp only [c', M] at ht; linarith
  · have : -sM ≤ max (max c0.cut 2) (max sP (-sM)) := (le_max_right sP (-sM)).trans (le_max_right _ _)
    dsimp only [c', M] at ht; linarith

/-- Fold a `PlaneCoord` into `[0, 1) × ℝ` by subtracting `⌊y 0⌋ • planeDir 0`. -/
private def foldCoord (y : PlaneCoord) : PlaneCoord :=
  y - (⌊y 0⌋ : ℝ) • planeDir 0

private theorem foldCoord_add_period (y : PlaneCoord) :
    foldCoord (y + planeDir 0) = foldCoord y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hfl : (⌊(y + planeDir 0) 0⌋ : ℝ) = (⌊y 0⌋ : ℝ) + 1 := by
    rw [h0, Int.floor_add_one]; push_cast; rfl
  unfold foldCoord
  rw [hfl, add_smul, one_smul]
  abel

private theorem ae_eq_foldCoord {α : Type*} {f : PlaneCoord → α}
    (hf : ∀ᵐ y : PlaneCoord, f (y + planeDir 0) = f y) :
    ∀ᵐ y : PlaneCoord, f (foldCoord y) = f y := by
  have hper_int : ∀ n : ℤ, ∀ᵐ y : PlaneCoord, f (y + (n : ℝ) • planeDir 0) = f y := by
    intro n
    have hshift : ∀ k : ℤ, ∀ᵐ y : PlaneCoord,
        f (y + ((k : ℝ) + 1) • planeDir 0) = f (y + (k : ℝ) • planeDir 0) := fun k => by
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + (k : ℝ) • planeDir 0) volume volume :=
        measurePreserving_add_right volume ((k : ℝ) • planeDir 0)
      filter_upwards [hmp.quasiMeasurePreserving.ae hf] with y hy
      have heq : y + (k : ℝ) • planeDir 0 + planeDir 0 = y + ((k : ℝ) + 1) • planeDir 0 := by
        rw [add_smul, one_smul, add_assoc]
      rwa [heq] at hy
    induction n using Int.induction_on with
    | hz => exact Eventually.of_forall fun y => by simp
    | hp k ih =>
      filter_upwards [ih, hshift k] with y hy1 hy2
      push_cast at hy1 hy2 ⊢
      rw [hy2, hy1]
    | hn k ih =>
      filter_upwards [ih, hshift (-(k : ℤ) - 1)] with y hy1 hy2
      push_cast at hy1 hy2 ⊢
      have h1 : (-(k : ℝ) - 1) + 1 = -(k : ℝ) := by ring
      rw [h1] at hy2
      exact hy2.symm.trans hy1
  filter_upwards [ae_all_iff.mpr hper_int] with y hy
  have h := hy (-⌊y 0⌋)
  have heq : y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 = foldCoord y := by
    unfold foldCoord; push_cast; rw [neg_smul, sub_eq_add_neg]
  rwa [heq] at h

private theorem alongSet_mono_order_op {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {ξ : FloerAlong x.raw} (hξ : ξ ∈ alongSet x c m₂) :
    ξ ∈ alongSet x c m₁ := by
  have hsub : chartMultiIndices m₁ ⊆ chartMultiIndices m₂ := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  refine ⟨hξ.1, fun P i => ?_, fun b => ?_⟩
  · obtain ⟨G, hG⟩ := hξ.2.1 P i
    exact ⟨G, fun ab hab => hG ab (hsub hab)⟩
  · obtain ⟨G, hG, hlt⟩ := hξ.2.2 b
    refine ⟨G, fun i ab hab => hG i ab (hsub hab), lt_of_le_of_lt ?_ hlt⟩
    unfold floerTailJetPow
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hsub

private theorem targetCarrier_of_ae_eq_op {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {η η' : FloerForms x.raw} (hη : η ∈ c.targetCarrier) (hae : AEEqOnPlane η η') :
    η' ∈ c.targetCarrier := by
  rw [mem_targetCarrier_iff] at hη ⊢
  have hae_shift : ∀ᵐ y : PlaneCoord, η (y + planeDir 0) = η' (y + planeDir 0) :=
    (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1, hae, hae_shift] with y h1 h2 h3
    rw [← h3, h1, h2]
  · filter_upwards [hη.2.1, hae] with y h1 h2 v
    rw [← h2, h1 v]
  · exact (alongSet_congr (hη.2.2 d) (hae.mono fun y hy => (congrArg (fun L => L (planeDir d)) hy).symm)).1

/-- Multiplication of a `FloerAlong` in `alongSet x c m` by a smooth axis function with bounded
derivatives up to order `m` stays in `alongSet x c m`. -/
private theorem mul_axis_mem_alongSet {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    {m : ℕ} (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r a s| ≤ B)
    {ξ : FloerAlong x.raw} (hξ : ξ ∈ alongSet x c m) :
    (fun y => a (y 1) • ξ y) ∈ alongSet x c m := by
  obtain ⟨B, hB0, hB⟩ := hB
  refine ⟨?_, ?_, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [h1, hy]
  · intro P
    have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
      ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have heq : P.expr (fun y => a (y 1) • ξ y) = fun y => a (y 1) • P.expr ξ y := by
      funext y; simp [FloerPatch.expr, _root_.map_smul]
    rw [heq]
    exact HoferGluing.Preglue.isChartSobolevVec_smul_smooth P.isOpen_region P.isCompact_closure hsm (hξ.2.1 P)
  · obtain ⟨G, hG, hlt⟩ := hξ.2.2 b
    let ab : ℝ → ℝ := fun s => a (if b then s else -s)
    have hab_sm : ContDiff ℝ ∞ ab := by
      cases b with
      | true => exact ha
      | false => exact ha.comp contDiff_neg
    have hab_bd : ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r ab s| ≤ B := fun r hr s => by
      cases b with
      | true => exact hB r hr s
      | false =>
        change |iteratedDeriv r (fun t => a (-t)) s| ≤ B
        rw [_root_.iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hB r hr (-s)
    have hax := axisMulJet_tail (δ := x.raw.δ) (N := c.cut) hB0 hab_sm
      (fun r hr s _ => hab_bd r hr s) hG
    have htail_mul : IsFloerTail m x.raw.δ c.cut
        (fun y => ab (y 1) • x.raw.tubeExpr b (c.tube b) ξ y) :=
      ⟨_, hax.1, lt_of_le_of_lt hax.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)⟩
    have hteq : x.raw.tubeExpr b (c.tube b) (fun y => a (y 1) • ξ y) =
        fun y => ab (y 1) • x.raw.tubeExpr b (c.tube b) ξ y := by
      funext y
      have href : (reflectAt b y) 1 = if b then y 1 else -(y 1) := by
        cases b
        · simp [reflectAt, planeDir]; ring
        · simp [reflectAt, planeDir]
      simp [FloerCylinderInput.tubeExpr, ab, href, _root_.map_smul]
    rwa [hteq]

/-- `halfCommForm x b₀` maps `c.sourceCarrier` into `c.targetCarrier`. -/
theorem halfCommForm_mem_targetCarrier {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    (b₀ : Bool) {ξ : FloerAlong x.raw} (hξ : ξ ∈ c.sourceCarrier) :
    halfCommForm x b₀ ξ ∈ c.targetCarrier := by
  have h4 : 4 ≤ x.raw.k - 1 := four_le_pred_order x
  have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  obtain ⟨c', hJp, hJm, hin⟩ := exists_large_normChoice x c
  let ξ_per : FloerAlong x.raw := fun y => ξ (foldCoord y)
  have hper_eq : AEEqOnPlane ξ_per ξ := ae_eq_foldCoord hξ.1
  have hξ_per_per : Function.Periodic ξ_per (planeDir 0) := fun y => by
    simp only [ξ_per, foldCoord_add_period]
  have hξ_per_mem : ξ_per ∈ alongSet x c x.raw.k :=
    (alongSet_congr hξ hper_eq).1
  have hξ_per_c' : ξ_per ∈ alongSet x c' (x.raw.k - 1) := by
    have h1 : ξ_per ∈ alongSet x c (x.raw.k - 1) :=
      alongSet_mono_order_op hmk hξ_per_mem
    exact alongSet_change c c' (x.raw.k - 1) h4 hmk h1
  have hj_mem : jField x.raw ξ_per ∈ alongSet x c' (x.raw.k - 1) :=
    ⟨Eventually.of_forall fun y => jField_periodic x.raw hξ_per_per y,
     jField_local x h4 hmk ξ_per hξ_per_c'.2.1,
     fun b => jField_tail x c' h4 hmk hJp hJm hin ξ_per hξ_per_per hξ_per_c'.2.1 b
       (hξ_per_c'.2.2 b)⟩
  have hjj_eq : jField x.raw (jField x.raw ξ_per) = fun y => -(ξ_per y) := by
    funext y
    simp only [jField]
    exact (x.raw.path.J (y 1)).sq (x.raw.liftMap y) (ξ_per y)
  have hjj_mem : jField x.raw (jField x.raw ξ_per) ∈ alongSet x c' (x.raw.k - 1) := by
    rw [hjj_eq]
    have hneg := ((Seminorm.alongSeminorm x c' (x.raw.k - 1)).2.2.1 (-1 : ℝ) _ hξ_per_c').1
    convert hneg using 1
    funext y; simp
  have hanti_mem : antiForm x (jField x.raw ξ_per) ∈ c'.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun y =>
        antiForm_periodic (jField_periodic x.raw hξ_per_per) y,
      antiForm_antilinear _, fun d => ?_⟩
    fin_cases d
    · have e : component x 0 (antiForm x (jField x.raw ξ_per)) = jField x.raw ξ_per :=
        funext fun y => antiForm_zero _ y
      show component x 0 (antiForm x (jField x.raw ξ_per)) ∈ _
      rw [e]; exact hj_mem
    · have e : component x 1 (antiForm x (jField x.raw ξ_per)) =
          jField x.raw (jField x.raw ξ_per) :=
        funext fun y => antiForm_one _ y
      show component x 1 (antiForm x (jField x.raw ξ_per)) ∈ _
      rw [e]; exact hjj_mem
  have hcomm_per_c' : halfCommForm x b₀ ξ_per ∈ c'.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [(mem_targetCarrier_iff.1 hanti_mem).1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      simp only [halfCommForm, h1, hy]
    · filter_upwards [(mem_targetCarrier_iff.1 hanti_mem).2.1] with y hy v
      simp only [halfCommForm, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
    · have hcomp : component x d (halfCommForm x b₀ ξ_per) =
          fun y => halfCommScalar x b₀ (y 1) • component x d (antiForm x (jField x.raw ξ_per)) y :=
        rfl
      rw [hcomp]
      exact mul_axis_mem_alongSet (halfCommScalar x b₀) (contDiff_halfCommScalar x b₀)
        (exists_halfCommScalar_deriv_bound x b₀ (x.raw.k - 1))
        ((mem_targetCarrier_iff.1 hanti_mem).2.2 d)
  have hcomm_per_c : halfCommForm x b₀ ξ_per ∈ c.targetCarrier := by
    have hsub : halfCommForm x b₀ ξ_per ∈ (targetSpace c).sub := by
      rw [targetSpace_sub c c']; exact hcomm_per_c'
    exact hsub
  have hae_comm : AEEqOnPlane (halfCommForm x b₀ ξ_per) (halfCommForm x b₀ ξ) := by
    filter_upwards [hper_eq] with y hy
    ext v
    simp only [halfCommForm, ContinuousLinearMap.smul_apply, antiForm_apply, jField, hy]
  exact targetCarrier_of_ae_eq_op c hcomm_per_c hae_comm

/-! ### 2. Boundedness of `B_half : W_c →L[ℝ] Y_c` via closed graph theorem -/

/-- The bounded linear commutator operator `B_half : W_c →L[ℝ] Y_c` realizing `halfCommForm x b₀`. -/
theorem exists_halfCommOp {x : FloerOperatorDatum} {W_c Y_c : Type}
    [NormedAddCommGroup W_c] [NormedSpace ℝ W_c] [CompleteSpace W_c]
    [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c] [CompleteSpace Y_c]
    (ms : FloerSourceModel x W_c) (mt : FloerTargetModel x Y_c) (b₀ : Bool) :
    ∃ B : W_c →L[ℝ] Y_c, ∀ w ξ, ms.rel w ξ → mt.rel (B w) (halfCommForm x b₀ ξ) := by
  have key : ∀ w : W_c, ∃ y : Y_c, ∀ ξ, ms.rel w ξ → mt.rel y (halfCommForm x b₀ ξ) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := ms.isRealization.exists_rep w
    have hmem₀ : halfCommForm x b₀ ξ₀ ∈ mt.choice.targetCarrier := by
      have h1 : halfCommForm x b₀ ξ₀ ∈ ms.choice.targetCarrier :=
        halfCommForm_mem_targetCarrier ms.choice b₀ (ms.isRealization.rep_mem _ _ hξ₀)
      have h2 : halfCommForm x b₀ ξ₀ ∈ (targetSpace mt.choice).sub := by
        rw [targetSpace_sub mt.choice ms.choice]; exact h1
      exact h2
    obtain ⟨y, hy⟩ := mt.isRealization.surj _ hmem₀
    refine ⟨y, fun ξ hξ => ?_⟩
    have hae : AEEqOnPlane (halfCommForm x b₀ ξ₀) (halfCommForm x b₀ ξ) := by
      filter_upwards [FloerOperatorBound.source_rep_ae ms hξ₀ hξ] with z hz
      ext v
      simp only [halfCommForm, ContinuousLinearMap.smul_apply, antiForm_apply, jField, hz]
    have hmem : halfCommForm x b₀ ξ ∈ mt.choice.targetCarrier :=
      targetCarrier_of_ae_eq_op mt.choice hmem₀ hae
    exact mt.ae_rep y _ _ hy hae hmem
  choose f hf using key
  let L : W_c →ₗ[ℝ] Y_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
        obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
        have h1 := hf (u + v) (ξ + ζ) (ms.isRealization.rel_add _ _ _ _ hξ hζ)
        rw [halfCommForm_add] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_add _ _ _ _ (hf u ξ hξ) (hf v ζ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
        have h1 := hf (r • u) (r • ξ) (ms.isRealization.rel_smul r _ _ hξ)
        rw [halfCommForm_smul] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_smul r _ _ (hf u ξ hξ)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub_const w
    set z : Y_c := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      have hsub : (fun n => L (u n - w)) = fun n => (L ∘ u) n - L w := by
        funext n; exact map_sub L (u n) w
      rw [hsub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => ms.isRealization.exists_rep (u (φ n) - w)
    obtain ⟨c, hc⟩ := mt.isRealization.exists_rep z
    have ha0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => a n y') atTop (𝓝 0) :=
      (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2 a
        (fun n => ms.isRealization.rep_mem _ _ (ha n))
        (fun n => by
          change ms.choice.sourceNorm (a n) ≤ (1 / 2) ^ n
          rw [← ms.isRealization.norm_rep _ _ (ha n)]
          exact (hφ n).1)
    have hcomp0 : ∀ d : Fin 2, ∀ᵐ y' : PlaneCoord, component x d c y' = 0 := by
      intro d
      have hc0 : ∀ᵐ y' : PlaneCoord,
          Tendsto (fun n => component x d (halfCommForm x b₀ (a n) - c) y') atTop (𝓝 0) :=
        (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
          (fun n => component x d (halfCommForm x b₀ (a n) - c))
          (fun n => (mem_targetCarrier_iff (x := x).1
            (mt.isRealization.rep_mem _ _
              (FloerOperatorBound.target_sub mt (hf _ _ (ha n)) hc))).2.2 d)
          (fun n => (targetNorm_component (x := x) mt.choice _ d).trans (by
            rw [← mt.isRealization.norm_rep _ _
              (FloerOperatorBound.target_sub mt (hf _ _ (ha n)) hc)]
            exact (hφ n).2))
      filter_upwards [ha0, hc0] with y' hy1 hy2
      have hcontJ : Continuous ((x.raw.path.J (y' 1)).endo (x.raw.liftMap y') :
          x.raw.target.E →L[ℝ] x.raw.target.E) :=
        ContinuousLinearMap.continuous _
      have h1 : Tendsto (fun n => component x d (halfCommForm x b₀ (a n)) y') atTop (𝓝 0) := by
        fin_cases d <;> dsimp only
        · have heq : (fun n => component x 0 (halfCommForm x b₀ (a n)) y') =
              fun n => halfCommScalar x b₀ (y' 1) •
                ((x.raw.path.J (y' 1)).endo (x.raw.liftMap y') (a n y')) := by
            funext n
            simp [component, halfCommForm, antiForm_zero, jField]
          change Tendsto (fun n => component x 0 (halfCommForm x b₀ (a n)) y') atTop (𝓝 0)
          rw [heq]
          have hJ0 : (x.raw.path.J (y' 1)).endo (x.raw.liftMap y') 0 = 0 := map_zero _
          have h10 : Tendsto (fun n => (x.raw.path.J (y' 1)).endo (x.raw.liftMap y') (a n y'))
              atTop (𝓝 0) := by
            rw [← hJ0]
            exact (hcontJ.tendsto 0).comp hy1
          have h11 := h10.const_smul (halfCommScalar x b₀ (y' 1))
          rw [smul_zero] at h11
          exact h11
        · have heq : (fun n => component x 1 (halfCommForm x b₀ (a n)) y') =
              fun n => -(halfCommScalar x b₀ (y' 1)) • (a n y') := by
            funext n
            change (halfCommScalar x b₀ (y' 1) • antiForm x (jField x.raw (a n)) y') (planeDir 1) =
              -(halfCommScalar x b₀ (y' 1)) • a n y'
            rw [ContinuousLinearMap.smul_apply, antiForm_one]
            simp only [jField, (x.raw.path.J (y' 1)).sq, smul_neg, neg_smul]
          change Tendsto (fun n => component x 1 (halfCommForm x b₀ (a n)) y') atTop (𝓝 0)
          rw [heq]
          have h11 := hy1.const_smul (-(halfCommScalar x b₀ (y' 1)))
          rw [smul_zero] at h11
          exact h11
      have h2 : Tendsto (fun n => component x d (halfCommForm x b₀ (a n)) y' - component x d c y')
          atTop (𝓝 (0 - component x d c y')) := h1.sub_const (component x d c y')
      have h3 : ‖0 - component x d c y'‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖0 - component x d c y'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h2.norm (‖0 - component x d c y'‖ / 2) (by linarith)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy2.norm (‖0 - component x d c y'‖ / 2) (by linarith)
        have h1' := hN₁ (max N₁ N₂) (le_max_left _ _)
        have h2' := hN₂ (max N₁ N₂) (le_max_right _ _)
        rw [Real.dist_eq] at h1' h2'
        rw [norm_zero, sub_zero] at h2'
        have hsub : component x d (halfCommForm x b₀ (a (max N₁ N₂)) - c) y' =
            component x d (halfCommForm x b₀ (a (max N₁ N₂))) y' - component x d c y' := by
          simp [component]
        rw [hsub] at h2'
        have := abs_lt.mp h1'
        have := abs_lt.mp h2'
        linarith
      rw [zero_sub, norm_neg] at h3
      exact norm_eq_zero.1 h3
    have h0 : mt.choice.targetNorm c = 0 := by
      show ∑ d : Fin 2, mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (component x d c) = 0
      exact Finset.sum_eq_zero fun d _ => alongNorm_eq_zero (x := x) (hcomp0 d)
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, mt.isRealization.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L, hcont⟩, hf⟩

/-! ### 3. Weak-equation conjugation identity for `halfExpWeight` -/

private theorem projDs_toCoords_general {x : FloerOperatorDatum}
    (P : FloerPatch x.raw) {y : PlaneCoord} (hyP : y ∈ P.region) (ξ : FloerAlong x.raw)
    (v : PlaneCoord) :
    x.raw.toCoords P.base (x.raw.liftMap y)
        ((-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v) =
      cylinderProject (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.vCoord ξ y)) (floerTS v) := by
  letI := x.raw.target.σ.manifold
  have hm : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
    P.inPatch (subset_closure hyP)
  have h1 : (x.raw.localChart P.base).symm (x.raw.localMap P.base (floerTS y)) = x.raw.liftMap y :=
    (extChartAt x.raw.target.I P.base).left_inv hm
  have hfc : x.raw.fromCoords P.base (x.raw.localMap P.base (floerTS y)) (P.vCoord ξ y) = ξ y :=
    Connection.fromCoords_toCoords x.raw P.base hm.1 (ξ y)
  have hcx : x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y))
      (P.vCoord ξ y) =
      x.raw.toCoords P.base (x.raw.liftMap y) (jField x.raw ξ y) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1]
    exact congrArg (x.raw.toCoords P.base (x.raw.liftMap y)) (congrArg _ hfc)
  have hanti : (-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v =
      (1 / 2 : ℝ) • (v 1 • ξ y - v 0 • jField x.raw ξ y) := by
    rw [antiForm_apply]
    have hjj : jField x.raw (jField x.raw ξ) y = -(ξ y) :=
      (x.raw.path.J (y 1)).sq (x.raw.liftMap y) (ξ y)
    rw [hjj, smul_neg, ← sub_eq_add_neg, neg_smul, ← smul_neg, neg_sub]
  rw [hanti, _root_.map_smul, map_sub, _root_.map_smul, _root_.map_smul]
  unfold cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    cylinderRotation, floerTS]
  dsimp only [floerTS] at hcx
  rw [neg_smul, map_neg, _root_.map_smul, hcx, sub_eq_add_neg]
  rfl

private theorem principalValue_smul_add_op {x : FloerOperatorDatum}
    (C : FloerConnectionData x.raw) (a : x.raw.target.M) (z : ℝ × ℝ) (c : ℝ)
    (ξ : x.raw.target.E) (D dD L : (ℝ × ℝ) →L[ℝ] x.raw.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (x.raw.complexAt z.2 a (x.raw.localMap a z)) L v := by
  have h0 : c • ξ = c • ξ + 0 := (add_zero _).symm
  rw [h0, FloerOperatorBound.principalValue_add, FloerOperatorBound.principalValue_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  congr 1
  unfold floerPrincipalValue
  dsimp only
  have hpt : floerPrincipalTensor C .trajectory a z (x.raw.localMap a z) 0 D L = L := by
    apply ContinuousLinearMap.ext
    intro w
    rw [floerPrincipalTensor_apply]
    simp
  rw [hpt]

/-- Exact weak-equation product rule for multiplication by `halfExpWeight b₀ (-x.raw.δ)`:
if `ξ₀` solves `D ξ₀ = η₀` and `ξ = mulAlongHalf b₀ (-δ) ξ₀` solves `D ξ = η`, then
`mulFormsHalf b₀ (-δ) η₀ =ᵐ η + halfCommForm x b₀ ξ`. -/
theorem weakEquation_halfConj {x : FloerOperatorDatum}
    (C : FloerConnectionData x.raw) (b₀ : Bool)
    {ξ₀ : FloerAlong x.raw} {η₀ η : FloerForms x.raw}
    (h0 : FloerWeakEquation C .trajectory ξ₀ η₀)
    (h1 : FloerWeakEquation C .trajectory (mulAlongHalf b₀ (-x.raw.δ) ξ₀) η) :
    ∀ᵐ y : PlaneCoord,
      mulFormsHalf b₀ (-x.raw.δ) η₀ y =
        η y + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ₀) y := by
  let δ := x.raw.δ
  let ξ := mulAlongHalf b₀ (-δ) ξ₀
  have key : ∀ P : FloerPatch x.raw, ∀ᵐ y : PlaneCoord, y ∈ P.region →
      mulFormsHalf b₀ (-δ) η₀ y = η y + halfCommForm x b₀ ξ y := by
    intro P
    obtain ⟨U, V, hj0⟩ := (h0 P).1
    have hVmul : P.IsFirstJet ξ U
        (fun d y => halfExpWeight b₀ (-δ) y • V d y +
          (if d = 1 then (-δ * deriv (halfSmooth b₀) (y 1) * halfExpWeight b₀ (-δ) y) •
            P.vCoord ξ₀ y else 0)) := by
      refine ⟨hj0.1, fun d i => ?_⟩
      have hd := weakDeriv_mul_smooth' P.isOpen_region (contDiff_halfExpWeight b₀ (-δ)) (hj0.2 d i)
      refine weakDeriv_congr_both' P.isOpen_region
        (Eventually.of_forall fun y => by
          simp [FloerPatch.vCoord, ξ, mulAlongHalf, _root_.map_smul])
        (Eventually.of_forall fun y => ?_) hd
      have hfd : fderiv ℝ (halfExpWeight b₀ (-δ)) y (planeDir d) =
          if d = 1 then -δ * deriv (halfSmooth b₀) (y 1) * halfExpWeight b₀ (-δ) y else 0 := by
        rw [(hasFDerivAt_halfExpWeight b₀ (-δ) y).fderiv]
        fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [hfd]
      split_ifs with hd1 <;> simp [hd1, map_add, _root_.map_smul]
    have hf0 := (h0 P).2 U V hj0
    have hf1 := (h1 P).2 U _ hVmul
    refine (ae_restrict_iff' P.isOpen_region.measurableSet).1 ?_
    filter_upwards [hf0, hf1, ae_restrict_mem P.isOpen_region.measurableSet] with y hy0 hy1 hyP
    have hm : x.raw.liftMap y ∈ (chartAt x.raw.target.B P.base).source := by
      have h' : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
        P.inPatch (subset_closure hyP)
      rwa [extChartAt_source] at h'
    have inj := Connection.fromCoords_toCoords x.raw P.base hm
    refine ContinuousLinearMap.ext fun v => ?_
    let S0 : (ℝ × ℝ) →L[ℝ] x.raw.target.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.vCoord ξ y)
    have hVeq :
        FloerColumns.atPoint (F := x.raw)
          (fun d z => halfExpWeight b₀ (-δ) z • V d z +
            (if d = 1 then (-δ * deriv (halfSmooth b₀) (z 1) * halfExpWeight b₀ (-δ) z) •
              P.vCoord ξ₀ z else 0)) y =
        halfExpWeight b₀ (-δ) y • FloerColumns.atPoint (F := x.raw) V y +
          (-δ * deriv (halfSmooth b₀) (y 1)) • S0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      have hvc : P.vCoord ξ y = halfExpWeight b₀ (-δ) y • P.vCoord ξ₀ y := by
        simp [FloerPatch.vCoord, ξ, mulAlongHalf, _root_.map_smul]
      simp only [FloerColumns.atPoint, S0, hvc, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero]
      module
    have hvc : P.vCoord ξ y = halfExpWeight b₀ (-δ) y • P.vCoord ξ₀ y := by
      simp [FloerPatch.vCoord, ξ, mulAlongHalf, _root_.map_smul]
    have hη1 : x.raw.toCoords P.base (x.raw.liftMap y) (η y v) =
        x.raw.toCoords P.base (x.raw.liftMap y) (mulFormsHalf b₀ (-δ) η₀ y v) +
        (-δ * deriv (halfSmooth b₀) (y 1)) •
          cylinderProject (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
            S0 (floerTS v) := by
      rw [hy1 v, hvc, hVeq, principalValue_smul_add_op, ← hy0 v]
      have hmul : x.raw.toCoords P.base (x.raw.liftMap y) (mulFormsHalf b₀ (-δ) η₀ y v) =
          halfExpWeight b₀ (-δ) y • x.raw.toCoords P.base (x.raw.liftMap y) (η₀ y v) := by
        simp [mulFormsHalf, _root_.map_smul]
      rw [hmul]
      congr 1
      unfold cylinderProject
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
      module
    have hcomm : x.raw.toCoords P.base (x.raw.liftMap y) (halfCommForm x b₀ ξ y v) =
        (δ * deriv (halfSmooth b₀) (y 1)) •
          cylinderProject (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
            S0 (floerTS v) := by
      have heq : halfCommForm x b₀ ξ y v =
          (δ * deriv (halfSmooth b₀) (y 1)) • ((-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v) := by
        simp only [halfCommForm, halfCommScalar, ContinuousLinearMap.smul_apply, smul_smul]
        congr 1; ring
      rw [heq, _root_.map_smul, projDs_toCoords_general P hyP ξ v]
    have hto : x.raw.toCoords P.base (x.raw.liftMap y) (mulFormsHalf b₀ (-δ) η₀ y v) =
        x.raw.toCoords P.base (x.raw.liftMap y) ((η y + halfCommForm x b₀ ξ y) v) := by
      simp only [ContinuousLinearMap.add_apply, map_add]
      rw [hη1, hcomm, neg_mul, neg_smul, add_assoc, neg_add_cancel, add_zero]
    have e2 := congrArg (x.raw.fromCoords P.base (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) hto
    exact (inj _).symm.trans (e2.trans (inj _))
  choose Q hQ _ using FloerBridge.exists_patch x.raw
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have h2' : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region →
      mulFormsHalf b₀ (-δ) η₀ z = η z + halfCommForm x b₀ ξ z :=
    (ae_ball_iff ht).2 fun y _ => key (Q y)
  filter_upwards [h2'] with z hz
  have hm : z ∈ ⋃ y ∈ t, (Q y).region := by
    rw [htu]; exact mem_iUnion.2 ⟨z, hQ z⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
  exact hz y hy hzy

/-! ### 4. The mixed-weight linearized Floer operator `D : W₀ →L[ℝ] Y₀` -/

/-- Reverse conjugation of `D_c + B_half` gives the mixed-weight linearized Floer operator
`D : W₀ →L[ℝ] Y₀` satisfying `D_compat` with any standard-weight realization `A : W →L[ℝ] Y`. -/
theorem mixedOp_compat {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (b₀ : Bool)
    {W₀ Y₀ W_c Y_c W Y : Type}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup W_c] [NormedSpace ℝ W_c]
    [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {srcRel : W₀ → FloerAlong x.raw → Prop}
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (tgtAE : ∀ y η η', tgtRel y η → AEEqOnPlane η η' → η' ∈ mixedTargetCarrier c b₀ → tgtRel y η')
    (ms_c : FloerSourceModel x W_c) (mt_c : FloerTargetModel x Y_c)
    (D_c : W_c →L[ℝ] Y_c) (hD_c : RealizesFloerDerivativeOn ms_c mt_c D_c)
    (B_half : W_c →L[ℝ] Y_c)
    (hB : ∀ w ξ, ms_c.rel w ξ → mt_c.rel (B_half w) (halfCommForm x b₀ ξ))
    (eSrc : W₀ ≃L[ℝ] W_c)
    (heSrc : ∀ w₀ ξ, srcRel w₀ ξ → ms_c.rel (eSrc w₀) (mulAlongHalf b₀ (-x.raw.δ) ξ))
    (eTgt : Y₀ ≃L[ℝ] Y_c)
    (heTgt_inv : ∀ y η, mt_c.rel y η → tgtRel (eTgt.symm y) (mulFormsHalf b₀ x.raw.δ η))
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (A : W →L[ℝ] Y) (hA : RealizesFloerDerivativeOn ms mt A) :
    let D : W₀ →L[ℝ] Y₀ := eTgt.symm.toContinuousLinearMap.comp
      ((D_c + B_half).comp eSrc.toContinuousLinearMap)
    ∀ (w : W) (w₀ : W₀) (ξ : FloerAlong x.raw) (η : FloerForms x.raw),
      ms.rel w ξ → srcRel w₀ ξ → mt.rel (A w) η → tgtRel (D w₀) η := by
  intro D w w₀ ξ η hw hw₀ hη
  obtain ⟨C⟩ := hA.1
  have hweq0 : FloerWeakEquation C .trajectory ξ η :=
    (hA.2 C w ξ hw η (mt.isRealization.rep_mem _ _ hη)).1 hη
  have hw_c : ms_c.rel (eSrc w₀) (mulAlongHalf b₀ (-x.raw.δ) ξ) := heSrc w₀ ξ hw₀
  obtain ⟨η_c, hη_c⟩ := mt_c.isRealization.exists_rep (D_c (eSrc w₀))
  have hweq1 : FloerWeakEquation C .trajectory (mulAlongHalf b₀ (-x.raw.δ) ξ) η_c :=
    (hD_c.2 C _ _ hw_c η_c (mt_c.isRealization.rep_mem _ _ hη_c)).1 hη_c
  have hsum_rel : mt_c.rel ((D_c + B_half) (eSrc w₀))
      (η_c + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ)) :=
    mt_c.isRealization.rel_add _ _ _ _ hη_c (hB _ _ hw_c)
  have hD_rel : tgtRel (D w₀)
      (mulFormsHalf b₀ x.raw.δ (η_c + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ))) :=
    heTgt_inv _ _ hsum_rel
  have hae : AEEqOnPlane
      (mulFormsHalf b₀ x.raw.δ (η_c + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ))) η := by
    filter_upwards [weakEquation_halfConj C b₀ hweq0 hweq1] with y hy
    change halfExpWeight b₀ x.raw.δ y •
      (η_c y + halfCommForm x b₀ (mulAlongHalf b₀ (-x.raw.δ) ξ) y) = η y
    rw [← hy]
    change halfExpWeight b₀ x.raw.δ y • (halfExpWeight b₀ (-x.raw.δ) y • η y) = η y
    rw [smul_smul, halfExpWeight_mul_neg, one_smul]
  have hη_mem_c : η ∈ c.targetCarrier := by
    have h1 : η ∈ (targetSpace c).sub := by
      rw [targetSpace_sub c mt.choice]; exact mt.isRealization.rep_mem _ _ hη
    exact h1
  have hη_mem_mix : η ∈ mixedTargetCarrier c b₀ := by
    refine ⟨hη_mem_c.1, hη_mem_c.2.1, fun d => ⟨(hη_mem_c.2.2 d).1, fun b => ?_⟩⟩
    have htl := (hη_mem_c.2.2 d).2 b
    by_cases hb : b = b₀
    · simp only [mixedEndWeight, hb, ↓reduceIte]
      exact (isFloerTail_iff_bound _ _ _ _).mpr (by
        obtain ⟨G, hG, hlt⟩ := (isFloerTail_iff_bound _ _ _ _).mp htl
        refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
        refine setLIntegral_mono' (by
          exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
            ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
              (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
          fun y hy => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by linarith [x.raw.small.2.1]) (c.zero_le_cut.trans hy.2.2))) (sq_nonneg _)))
    · simp only [mixedEndWeight, hb, ↓reduceIte]; exact htl
  exact tgtAE (D w₀) _ η hD_rel hae hη_mem_mix

/-! ### 5. Continuous inclusions `ιW`, `ιY`, and density of `Set.range ιY` in `Y₀` -/

private theorem isFloerTail_zero_of_pos {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (h : IsFloerTail m δ N f) : IsFloerTail m 0 N f := by
  obtain ⟨G, hG, hlt⟩ := (isFloerTail_iff_bound _ _ _ _).mp h
  refine (isFloerTail_iff_bound _ _ _ _).mpr ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono' (by
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
      ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
    fun y hy => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2)))
      (sq_nonneg _))

private theorem measurableSet_endPeriod_op (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet)

private theorem floerTailNorm_zero_le_pos {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (h : IsFloerTail m δ N f) :
    floerTailNorm m 0 N f ≤ floerTailNorm m δ N f := by
  unfold floerTailNorm
  obtain ⟨G₀, hG₀, hlt₀⟩ := h
  have hle_inf :
      (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
        floerTailJetPow m 0 N G) ≤
      (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
        floerTailJetPow m δ N G) := by
    refine iInf_mono fun G => iInf_mono fun _ => ?_
    unfold floerTailJetPow
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
    refine setLIntegral_mono' (measurableSet_endPeriod_op N) fun y hy => ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2)))
      (sq_nonneg _))
  have hfin : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
      floerTailJetPow m δ N G) < ⊤ :=
    lt_of_le_of_lt (iInf₂_le G₀ hG₀) hlt₀
  refine ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne ?_
  exact ENNReal.rpow_le_rpow hle_inf (by norm_num)

theorem mem_mixedSourceCarrier_of_sourceCarrier {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} {b₀ : Bool} {ξ : FloerAlong x.raw}
    (hξ : ξ ∈ c.sourceCarrier) : ξ ∈ mixedSourceCarrier c b₀ := by
  refine ⟨hξ.1, hξ.2.1, fun b => ?_⟩
  by_cases hb : b = b₀
  · simp only [mixedEndWeight, hb, ↓reduceIte]
    exact isFloerTail_zero_of_pos x.raw.small.2.1.le c.zero_le_cut (hξ.2.2 b)
  · simp only [mixedEndWeight, hb, ↓reduceIte]; exact hξ.2.2 b

theorem mixedSourceNorm_le_sourceNorm {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} {b₀ : Bool} {ξ : FloerAlong x.raw}
    (hξ : ξ ∈ c.sourceCarrier) : mixedSourceNorm c b₀ ξ ≤ c.sourceNorm ξ := by
  unfold mixedSourceNorm mixedAlongNorm FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  refine add_le_add_left (Finset.sum_le_sum fun b _ => ?_) _
  by_cases hb : b = b₀
  · simp only [mixedEndWeight, hb, ↓reduceIte]
    exact floerTailNorm_zero_le_pos x.raw.small.2.1.le c.zero_le_cut (hξ.2.2 b)
  · simp only [mixedEndWeight, hb, ↓reduceIte, le_refl]

theorem mem_mixedTargetCarrier_of_targetCarrier {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} {b₀ : Bool} {η : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) : η ∈ mixedTargetCarrier c b₀ := by
  refine ⟨hη.1, hη.2.1, fun d => ⟨(hη.2.2 d).1, fun b => ?_⟩⟩
  by_cases hb : b = b₀
  · simp only [mixedEndWeight, hb, ↓reduceIte]
    exact isFloerTail_zero_of_pos x.raw.small.2.1.le c.zero_le_cut ((hη.2.2 d).2 b)
  · simp only [mixedEndWeight, hb, ↓reduceIte]; exact (hη.2.2 d).2 b

theorem mixedTargetNorm_le_targetNorm {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} {b₀ : Bool} {η : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) : mixedTargetNorm c b₀ η ≤ c.targetNorm η := by
  unfold mixedTargetNorm FloerNormChoice.targetNorm
  refine Finset.sum_le_sum fun d _ => ?_
  unfold mixedAlongNorm FloerNormChoice.alongNorm
  refine add_le_add_left (Finset.sum_le_sum fun b _ => ?_) _
  by_cases hb : b = b₀
  · simp only [mixedEndWeight, hb, ↓reduceIte]
    exact floerTailNorm_zero_le_pos x.raw.small.2.1.le c.zero_le_cut ((hη.2.2 d).2 b)
  · simp only [mixedEndWeight, hb, ↓reduceIte, le_refl]

/-- Continuous linear inclusion `ιW_c : W_c →L[ℝ] W₀` when `ms_c.choice = c`. -/
theorem exists_mixedSourceInclusion_of_choice {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (b₀ : Bool)
    {W_c W₀ : Type} [NormedAddCommGroup W_c] [NormedSpace ℝ W_c]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    (ms_c : FloerSourceModel x W_c) (hms : ms_c.choice = c)
    {srcRel : W₀ → FloerAlong x.raw → Prop}
    (r₀ : IsClassRealization W₀ srcRel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀)) :
    ∃ ιW : W_c →L[ℝ] W₀, ∀ w ξ, ms_c.rel w ξ → srcRel (ιW w) ξ := by
  have fwd : ∀ w : W_c, ∃ v : W₀, ∀ ξ, ms_c.rel w ξ → srcRel v ξ := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := ms_c.isRealization.exists_rep w
    have hm₀ : ξ₀ ∈ c.sourceCarrier := hms ▸ ms_c.isRealization.rep_mem _ _ hξ₀
    obtain ⟨v, hv⟩ := r₀.surj _ (mem_mixedSourceCarrier_of_sourceCarrier hm₀)
    refine ⟨v, fun ξ hξ => ?_⟩
    have hsub := ms_c.isRealization.rel_add _ _ _ _ hξ₀ (ms_c.isRealization.rel_smul (-1) _ _ hξ)
    have h0 : c.sourceNorm (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      have := ms_c.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hms] at this
      exact this.symm
    obtain ⟨v', hv'⟩ := r₀.surj _ (mem_mixedSourceCarrier_of_sourceCarrier (hms ▸ ms_c.isRealization.rep_mem _ _ hξ))
    have hvsub := r₀.rel_add _ _ _ _ hv (r₀.rel_smul (-1) _ _ hv')
    have h0' : mixedSourceNorm c b₀ (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      have hle := mixedSourceNorm_le_sourceNorm (b₀ := b₀) (hms ▸ ms_c.isRealization.rep_mem _ _ hsub)
      rw [h0] at hle
      exact le_antisymm hle (r₀.norm_rep _ _ hvsub ▸ norm_nonneg _)
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, r₀.norm_rep _ _ hvsub]
      exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  choose f hf using fwd
  let L : W_c →ₗ[ℝ] W₀ :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        obtain ⟨ζ, hζ⟩ := ms_c.isRealization.exists_rep v
        exact r₀.unique _ _ _ (hf _ _ (ms_c.isRealization.rel_add _ _ _ _ hξ hζ))
          (r₀.rel_add _ _ _ _ (hf _ _ hξ) (hf _ _ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        exact r₀.unique _ _ _ (hf _ _ (ms_c.isRealization.rel_smul r _ _ hξ))
          (r₀.rel_smul r _ _ (hf _ _ hξ)) }
  refine ⟨L.mkContinuous 1 fun u => ?_, hf⟩
  obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
  change ‖f u‖ ≤ 1 * ‖u‖
  rw [one_mul, ms_c.isRealization.norm_rep _ _ hξ, r₀.norm_rep _ _ (hf _ _ hξ), hms]
  exact mixedSourceNorm_le_sourceNorm (hms ▸ ms_c.isRealization.rep_mem _ _ hξ)

/-- Continuous linear inclusion `ιY_c : Y_c →L[ℝ] Y₀` when `mt_c.choice = c`. -/
theorem exists_mixedTargetInclusion_of_choice {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (b₀ : Bool)
    {Y_c Y₀ : Type} [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (mt_c : FloerTargetModel x Y_c) (hmt : mt_c.choice = c)
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (r₀ : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀)) :
    ∃ ιY : Y_c →L[ℝ] Y₀, ∀ y η, mt_c.rel y η → tgtRel (ιY y) η := by
  have fwd : ∀ y : Y_c, ∃ v : Y₀, ∀ η, mt_c.rel y η → tgtRel v η := by
    intro y
    obtain ⟨η₀, hη₀⟩ := mt_c.isRealization.exists_rep y
    have hm₀ : η₀ ∈ c.targetCarrier := hmt ▸ mt_c.isRealization.rep_mem _ _ hη₀
    obtain ⟨v, hv⟩ := r₀.surj _ (mem_mixedTargetCarrier_of_targetCarrier hm₀)
    refine ⟨v, fun η hη => ?_⟩
    have hsub := mt_c.isRealization.rel_add _ _ _ _ hη₀ (mt_c.isRealization.rel_smul (-1) _ _ hη)
    have h0 : c.targetNorm (η₀ + (-1 : ℝ) • η) = 0 := by
      have := mt_c.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hmt] at this
      exact this.symm
    obtain ⟨v', hv'⟩ := r₀.surj _ (mem_mixedTargetCarrier_of_targetCarrier (hmt ▸ mt_c.isRealization.rep_mem _ _ hη))
    have hvsub := r₀.rel_add _ _ _ _ hv (r₀.rel_smul (-1) _ _ hv')
    have h0' : mixedTargetNorm c b₀ (η₀ + (-1 : ℝ) • η) = 0 := by
      have hle := mixedTargetNorm_le_targetNorm (b₀ := b₀) (hmt ▸ mt_c.isRealization.rep_mem _ _ hsub)
      rw [h0] at hle
      exact le_antisymm hle (r₀.norm_rep _ _ hvsub ▸ norm_nonneg _)
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, r₀.norm_rep _ _ hvsub]
      exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  choose f hf using fwd
  let L : Y_c →ₗ[ℝ] Y₀ :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
        obtain ⟨θ, hθ⟩ := mt_c.isRealization.exists_rep v
        exact r₀.unique _ _ _ (hf _ _ (mt_c.isRealization.rel_add _ _ _ _ hη hθ))
          (r₀.rel_add _ _ _ _ (hf _ _ hη) (hf _ _ hθ))
      map_smul' := fun r u => by
        obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
        exact r₀.unique _ _ _ (hf _ _ (mt_c.isRealization.rel_smul r _ _ hη))
          (r₀.rel_smul r _ _ (hf _ _ hη)) }
  refine ⟨L.mkContinuous 1 fun u => ?_, hf⟩
  obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
  change ‖f u‖ ≤ 1 * ‖u‖
  rw [one_mul, mt_c.isRealization.norm_rep _ _ hη, r₀.norm_rep _ _ (hf _ _ hη), hmt]
  exact mixedTargetNorm_le_targetNorm (hmt ▸ mt_c.isRealization.rep_mem _ _ hη)

/-- Smooth cutoff equal to `1` on the compact core and outer end `!b₀`, and `0` beyond `R + 1`
on the gluing end `b₀`. -/
private def endCutoff (b₀ : Bool) (R s : ℝ) : ℝ :=
  if b₀ then stepDown R s else stepDown R (-s)

private theorem contDiff_endCutoff (b₀ : Bool) (R : ℝ) : ContDiff ℝ ∞ (endCutoff b₀ R) := by
  cases b₀
  · exact (contDiff_stepDown R).comp contDiff_neg
  · exact contDiff_stepDown R

private theorem endCutoff_reflectAt_same (b₀ : Bool) (R : ℝ) (y : PlaneCoord) :
    endCutoff b₀ R ((reflectAt b₀ y) 1) = stepDown R (y 1) := by
  cases b₀
  · simp only [endCutoff, Bool.false_eq_true, ↓reduceIte, reflectAt]
    have h1 : (y - (2 * y 1) • planeDir 1) 1 = -y 1 := by
      change y 1 - (2 * y 1) * (planeDir 1 : PlaneCoord) 1 = -y 1
      simp [planeDir]; ring
    rw [h1, neg_neg]
  · rfl

private theorem endCutoff_reflectAt_other (b₀ : Bool) (R : ℝ) (hR : 0 ≤ R) (y : PlaneCoord)
    (hy : 0 ≤ y 1) :
    endCutoff b₀ R ((reflectAt (!b₀) y) 1) = 1 := by
  cases b₀
  · simp only [endCutoff, Bool.false_eq_true, ↓reduceIte, Bool.not_false, reflectAt]
    exact stepDown_one_of_le (by linarith)
  · simp only [endCutoff, ↓reduceIte, Bool.not_true, reflectAt, Bool.false_eq_true]
    have h1 : (y - (2 * y 1) • planeDir 1) 1 = -y 1 := by
      change y 1 - (2 * y 1) * (planeDir 1 : PlaneCoord) 1 = -y 1
      simp [planeDir]; ring
    rw [h1]
    exact stepDown_one_of_le (by linarith)

private theorem endCutoff_eq_one_of_abs_le (b₀ : Bool) {R s : ℝ} (hs : |s| ≤ R) :
    endCutoff b₀ R s = 1 := by
  have h1 := abs_le.mp hs
  cases b₀
  · simp only [endCutoff, Bool.false_eq_true, ↓reduceIte]
    exact stepDown_one_of_le (by linarith)
  · simp only [endCutoff, ↓reduceIte]
    exact stepDown_one_of_le h1.2

private theorem exists_patch_axial_bound {x : FloerOperatorDatum} (c : FloerNormChoice x.raw) :
    ∃ R₀ : ℝ, max (c.cut + 2) 2 ≤ R₀ ∧
      ∀ (j : Fin c.m) (y : PlaneCoord), y ∈ (c.patch j).region → |y 1| ≤ R₀ := by
  have hm_pos : 0 < c.m := by
    by_contra hm
    push_neg at hm
    have hm0 : c.m = 0 := Nat.eq_zero_of_le_zero hm
    have h0 : (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c.cut} := by
      refine ⟨le_refl 0, zero_le_one, ?_⟩
      simpa using c.zero_le_cut
    have hcov := c.covers h0
    rw [Set.mem_iUnion] at hcov
    obtain ⟨j, _⟩ := hcov
    rw [hm0] at j
    exact Fin.elim0 j
  have hbd : ∀ j : Fin c.m, ∃ M : ℝ, ∀ y ∈ (c.patch j).region, |y 1| ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (c.patch j).isCompact_closure.exists_bound_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn)
    refine ⟨M, fun y hy => ?_⟩
    have h := hM y (subset_closure hy)
    simpa only [Real.norm_eq_abs] using h
  choose M hM using hbd
  refine ⟨max (max (c.cut + 2) 2) (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ M),
    le_max_left _ _, fun j y hy => ?_⟩
  exact (hM j y hy).trans
    ((Finset.le_sup' M (Finset.mem_univ j)).trans (le_max_right _ _))

private theorem word_congr_left_op {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨k, hk, hd⟩ => ⟨k, word_congr_left_op hf w k hk, hd⟩

private theorem chartSobolevNormVec_zero_op {ι : Type*} [Fintype ι]
    (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) :
    chartSobolevNormVec U m 2 (fun _ : PlaneCoord => (0 : ι → ℝ)) = 0 := by
  have hp : IsSobolevExponent 2 := by constructor <;> norm_num
  exact Finset.sum_eq_zero fun _ _ =>
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_zero U hU m 2 hp

/-- Density of `Set.range ιY` in the mixed-weight target space `Y₀`. -/
theorem dense_range_mixedTargetInclusion {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (b₀ : Bool)
    {Y_c Y₀ : Type} [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (mt_c : FloerTargetModel x Y_c) (hmt : mt_c.choice = c)
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (r₀ : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀))
    (ιY : Y_c →L[ℝ] Y₀) (hιY : ∀ y η, mt_c.rel y η → tgtRel (ιY y) η) :
    Dense (Set.range ιY) := by
  rw [Metric.dense_iff]
  intro y₀ ε hε
  obtain ⟨η₀, hη₀⟩ := r₀.exists_rep y₀
  have hη₀_mem : η₀ ∈ mixedTargetCarrier c b₀ := r₀.rep_mem _ _ hη₀
  obtain ⟨R₀, hR₀_ge, hR₀_patch⟩ := exists_patch_axial_bound c
  have hR₀_cut : c.cut ≤ R₀ := by linarith [le_max_left (c.cut + 2) 2]
  have hR₀_nn : 0 ≤ R₀ := by linarith [c.zero_le_cut]
  obtain ⟨B, hB_nn, hB_step⟩ := exists_stepUp_deriv_bound (x.raw.k - 1)
  have hB_down : ∀ R : ℝ, ∀ r ≤ x.raw.k - 1, ∀ s : ℝ,
      |iteratedDeriv r (stepDown R) s| ≤ B + 1 := by
    intro R r hr s
    cases r with
    | zero =>
      rw [iteratedDeriv_zero, abs_of_nonneg (stepDown_nonneg R s)]
      exact (stepDown_le_one R s).trans (by linarith)
    | succ r =>
      have heq : iteratedDeriv (r + 1) (stepDown R) s = -iteratedDeriv (r + 1) (stepUp R) s := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd : deriv (stepDown R) = fun t => -deriv (stepUp R) t := funext (deriv_stepDown_eq R)
        rw [hd, iteratedDeriv_neg]
      rw [heq, abs_neg]
      exact (hB_step R (r + 1) hr s).trans (by linarith)
  have htail_ex : ∀ d : Fin 2, ∃ G : Fin (c.tube b₀).n → ℕ × ℕ → PlaneCoord → ℝ,
      FloerTailJet (x.raw.k - 1) c.cut (x.raw.tubeExpr b₀ (c.tube b₀) (fun y => η₀ y (planeDir d))) G ∧
      floerTailJetPow (x.raw.k - 1) 0 c.cut G < ⊤ := by
    intro d
    have htl := (hη₀_mem.2.2 d).2 b₀
    simp only [mixedEndWeight, ↓reduceIte] at htl
    exact htl
  choose G hG_jet hG_fin using htail_ex
  set K_step : ℝ := ((↑(x.raw.k - 1) + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ (x.raw.k - 1) * B) ^ 2 with hK_step
  have hK_nn : 0 ≤ K_step := by positivity
  have htend : ∀ d : Fin 2, Tendsto (fun u : ℝ => (floerTailJetPow (x.raw.k - 1) 0 u (G d)).toReal)
      atTop (𝓝 0) := fun d =>
    tendsto_floerTailJetPow_toReal_atTop (fun i ab hab => (hG_jet d i ab hab).2.2) (hG_fin d)
  have htend_sum : Tendsto (fun u : ℝ => ∑ d : Fin 2,
      Real.sqrt (K_step * (floerTailJetPow (x.raw.k - 1) 0 u (G d)).toReal)) atTop (𝓝 0) := by
    have h1 : ∀ d : Fin 2, Tendsto (fun u : ℝ =>
        Real.sqrt (K_step * (floerTailJetPow (x.raw.k - 1) 0 u (G d)).toReal)) atTop (𝓝 0) := by
      intro d
      have hmul : Tendsto (fun u : ℝ => K_step * (floerTailJetPow (x.raw.k - 1) 0 u (G d)).toReal)
          atTop (𝓝 (K_step * 0)) := tendsto_const_nhds.mul (htend d)
      rw [mul_zero] at hmul
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun d _ => h1 d
  have hev_lt : ∀ᶠ u in atTop,
      ∑ d : Fin 2, Real.sqrt (K_step * (floerTailJetPow (x.raw.k - 1) 0 u (G d)).toReal) < ε :=
    htend_sum.eventually (gt_mem_nhds hε)
  obtain ⟨R, hR_ge⟩ := eventually_atTop.mp (hev_lt.and (eventually_ge_atTop R₀))
  -- Pick `R` itself (from `∀ u ≥ R`, apply at `u = R`)
  have hR_ge' : R₀ ≤ R := (hR_ge R le_rfl).2
  have hR_lt' : ∑ d : Fin 2, Real.sqrt (K_step * (floerTailJetPow (x.raw.k - 1) 0 R (G d)).toReal) < ε :=
    (hR_ge R le_rfl).1
  have hR_cut : c.cut ≤ R := hR₀_cut.trans hR_ge'
  have hR_nn : 0 ≤ R := hR₀_nn.trans hR_ge'
  -- Define truncated form `η_R y = endCutoff b₀ R (y 1) • η₀ y`
  let η_R : FloerForms x.raw := fun y => endCutoff b₀ R (y 1) • η₀ y
  have hη_R_mem : η_R ∈ c.targetCarrier := by
    refine ⟨?_, ?_, fun d => ⟨?_, fun b => ?_⟩⟩
    · filter_upwards [hη₀_mem.1] with y hy
      change endCutoff b₀ R ((y + planeDir 0) 1) • η₀ (y + planeDir 0) = endCutoff b₀ R (y 1) • η₀ y
      have h1 : (y + planeDir 0) 1 = y 1 := by
        change y 1 + (planeDir 0 : PlaneCoord) 1 = y 1; simp [planeDir]
      rw [h1, hy]
    · filter_upwards [hη₀_mem.2.1] with y hy v
      change endCutoff b₀ R (y 1) • η₀ y (planeRot v) =
        -((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (endCutoff b₀ R (y 1) • η₀ y v))
      rw [hy v, _root_.map_smul, smul_neg]
    · -- Local Sobolev: smooth scalar `endCutoff b₀ R (y 1)` times `η₀ y (planeDir d)`
      intro P
      have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => endCutoff b₀ R (y 1)) :=
        (contDiff_endCutoff b₀ R).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have heq : P.expr (fun y => η_R y (planeDir d)) =
          fun y => endCutoff b₀ R (y 1) • P.expr (fun y => η₀ y (planeDir d)) y := by
        funext y
        simp only [FloerPatch.expr, η_R, ContinuousLinearMap.smul_apply, _root_.map_smul]
      rw [heq]
      exact HoferGluing.Preglue.isChartSobolevVec_smul_smooth P.isOpen_region P.isCompact_closure hsm
        ((hη₀_mem.2.2 d).1 P)
    · -- Tail on end `b`
      by_cases hb : b = b₀
      · subst hb
        have htube : x.raw.tubeExpr b (c.tube b) (fun y => η_R y (planeDir d)) =
            fun y => stepDown R (y 1) • x.raw.tubeExpr b (c.tube b) (fun y => η₀ y (planeDir d)) y := by
          funext y
          simp only [FloerCylinderInput.tubeExpr, η_R, ContinuousLinearMap.smul_apply, _root_.map_smul,
            endCutoff_reflectAt_same]
        rw [htube]
        have hax := axisMulJet_tail (δ := 0) (N := c.cut) (B := B + 1) (by positivity)
          (contDiff_stepDown R) (fun r hr s _ => hB_down R r hr s) (hG_jet d)
        refine ⟨fun i => axisMulJet (stepDown R) (G d i), hax.1, ?_⟩
        -- Supported on `y 1 ≤ R + 1`, so `exp (2 * δ * y 1) ≤ exp (2 * δ * (R + 1))`
        have hfin0 : floerTailJetPow (x.raw.k - 1) 0 c.cut
            (fun i => axisMulJet (stepDown R) (G d i)) < ⊤ :=
          lt_of_le_of_lt hax.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG_fin d))
        have hdz : ∀ n : ℕ, iteratedDeriv n (0 : ℝ → ℝ) = 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [iteratedDeriv_succ, ih]; exact deriv_const' 0
        have hbound : floerTailJetPow (x.raw.k - 1) x.raw.δ c.cut
            (fun i => axisMulJet (stepDown R) (G d i)) ≤
            ENNReal.ofReal (Real.exp (2 * x.raw.δ * (R + 1))) *
              floerTailJetPow (x.raw.k - 1) 0 c.cut
                (fun i => axisMulJet (stepDown R) (G d i)) := by
          unfold floerTailJetPow
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ab _ => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' (measurableSet_endPeriod_op c.cut) fun y _ => ?_
          by_cases hyR : y 1 ≤ R + 1
          · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
            rw [mul_comm]
            have h2δ : 0 ≤ 2 * x.raw.δ := by linarith [x.raw.small.2.1]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyR h2δ))
              (sq_nonneg _)
          · push_neg at hyR
            have h0 : axisMulJet (stepDown R) (G d i) ab y = 0 := by
              unfold axisMulJet
              refine Finset.sum_eq_zero fun j _ => ?_
              have hev : stepDown R =ᶠ[𝓝 (y 1)] 0 := by
                filter_upwards [isOpen_Ioi.mem_nhds hyR] with t ht
                exact stepDown_zero_of_le ht.le
              rw [hev.iteratedDeriv_eq (ab.2 - j), hdz (ab.2 - j), Pi.zero_apply, mul_zero, zero_mul]
            dsimp only
            rw [h0]; simp
        exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin0)
      · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> first | rfl | exact absurd rfl hb
        subst hbn
        have htl := (hη₀_mem.2.2 d).2 (!b₀)
        have hne : (!b₀) ≠ b₀ := by cases b₀ <;> decide
        simp only [mixedEndWeight, hne, ↓reduceIte] at htl
        have heq_end : EqOn (x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (fun y => η_R y (planeDir d)))
            (x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (fun y => η₀ y (planeDir d))) (endStrip c.cut) := by
          intro y hy
          simp only [FloerCylinderInput.tubeExpr, η_R, ContinuousLinearMap.smul_apply, _root_.map_smul,
            endCutoff_reflectAt_other b₀ R hR_nn y (c.zero_le_cut.trans hy.le), one_smul]
        obtain ⟨Gb, hGb_jet, hGb_fin⟩ := htl
        refine ⟨Gb, fun i ab hab => ?_, hGb_fin⟩
        refine ⟨?_, (hGb_jet i ab hab).2.1, (hGb_jet i ab hab).2.2⟩
        have hae : (fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (fun y => η_R y (planeDir d)) y i)
            =ᵐ[volume.restrict (endStrip c.cut)]
            (fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (fun y => η₀ y (planeDir d)) y i) := by
          filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet] with y hy
          exact congrFun (heq_end hy) i
        exact word_congr_left_op hae.symm _ _ (hGb_jet i ab hab).1
  obtain ⟨y_R, hy_R⟩ := mt_c.isRealization.surj η_R (hmt.symm ▸ hη_R_mem)
  refine ⟨ιY y_R, ?_, ⟨y_R, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, ← neg_one_smul ℝ y₀]
  have hdiff_rel := r₀.rel_add _ _ _ _ (hιY y_R η_R hy_R) (r₀.rel_smul (-1) _ _ hη₀)
  rw [r₀.norm_rep _ _ hdiff_rel]
  -- Bound `mixedTargetNorm c b₀ (η_R + (-1) • η₀)`
  have hnorm_le : mixedTargetNorm c b₀ (η_R + (-1 : ℝ) • η₀) ≤
      ∑ d : Fin 2, Real.sqrt (K_step * (floerTailJetPow (x.raw.k - 1) 0 R (G d)).toReal) := by
    unfold mixedTargetNorm
    refine Finset.sum_le_sum fun d _ => ?_
    unfold mixedAlongNorm
    have hpatch_zero : ∑ j, chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2
        ((c.patch j).expr (fun y => (η_R + (-1 : ℝ) • η₀) y (planeDir d))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : EqOn ((c.patch j).expr (fun y => (η_R + (-1 : ℝ) • η₀) y (planeDir d))) 0
          (c.patch j).region := by
        intro y hy
        simp only [FloerPatch.expr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, η_R,
          endCutoff_eq_one_of_abs_le b₀ ((hR₀_patch j y hy).trans hR_ge'),
          one_smul, neg_one_smul, add_neg_cancel, map_zero, Pi.zero_apply]
      have h0 := chartSobolevNormVec_eq_of_eq_on (c.patch j).isOpen_region (x.raw.k - 1) hz
      rw [h0]
      exact chartSobolevNormVec_zero_op (c.patch j).region (c.patch j).isOpen_region (x.raw.k - 1)
    rw [hpatch_zero, zero_add]
    have hsum_bool : ∀ f : Bool → ℝ, ∑ b : Bool, f b = f b₀ + f (!b₀) := by
      intro f; cases b₀ <;> simp [Fintype.sum_bool, add_comm]
    rw [hsum_bool]
    have hother_zero : floerTailNorm (x.raw.k - 1) (mixedEndWeight x.raw.δ b₀ (!b₀)) c.cut
        (x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (fun y => (η_R + (-1 : ℝ) • η₀) y (planeDir d))) = 0 := by
      refine (floerTailNorm_zero_of_eq_zero (fun y hy => ?_)).2
      simp only [FloerCylinderInput.tubeExpr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, η_R,
        endCutoff_reflectAt_other b₀ R hR_nn y (c.zero_le_cut.trans hy.le),
        one_smul, neg_one_smul, add_neg_cancel, map_zero]
    rw [hother_zero, add_zero]
    simp only [mixedEndWeight, ↓reduceIte]
    have htube_diff : x.raw.tubeExpr b₀ (c.tube b₀) (fun y => (η_R + (-1 : ℝ) • η₀) y (planeDir d)) =
        fun y => (-stepUp R (y 1)) •
          x.raw.tubeExpr b₀ (c.tube b₀) (fun y => η₀ y (planeDir d)) y := by
      funext y
      simp only [FloerCylinderInput.tubeExpr, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, η_R,
        endCutoff_reflectAt_same, map_add, _root_.map_smul, stepDown]
      rw [← add_smul]
      congr 1
      ring
    rw [htube_diff]
    have hB_neg : ∀ r ≤ x.raw.k - 1, ∀ s : ℝ, |iteratedDeriv r (fun t => -stepUp R t) s| ≤ B := by
      intro r hr s
      rw [iteratedDeriv_neg, abs_neg]
      exact hB_step R r hr s
    have htail_bd := (floerTailNorm_axisMul_supp_le hB_nn hR_cut (contDiff_stepUp R).neg
      (fun s hs => by rw [stepUp_zero_of_le hs.le, neg_zero]) hB_neg
      (hG_jet d) (hG_fin d)).2
    have hsq := Real.sqrt_le_sqrt htail_bd
    rwa [Real.sqrt_sq (floerTailNorm_nonneg' _)] at hsq
  exact hnorm_le.trans_lt hR_lt'

/-! ### 6. Assembly of `MixedWeightPiece` from Fredholmness of `D` -/

private theorem exists_bounded_right_inv_of_fredholm_surj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT_fred : fredholmCondition T) (hT_surj : Function.Surjective T) :
    ∃ R : F →L[ℝ] E, ∀ y : F, T (R y) = y := by
  haveI : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := hT_fred.2.1
  let K : Submodule ℝ E := LinearMap.ker T.toLinearMap
  let bK := Module.finBasis ℝ K
  have hφ : ∀ i : Fin (Module.finrank ℝ K),
      ∃ φ : E →L[ℝ] ℝ, ∀ v : K, φ v = bK.coord i v := fun i => by
    obtain ⟨φ, hφ_eq, _⟩ := exists_extension_norm_eq K (bK.coord i).toContinuousLinearMap
    exact ⟨φ, hφ_eq⟩
  choose φ hφ_eq using hφ
  let P : E →L[ℝ] E := ∑ i, (φ i).smulRight (bK i : E)
  have hP_id : ∀ v : K, P v = v := fun v => by
    simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, hφ_eq]
    have := bK.sum_repr v
    simpa [Basis.coord_apply] using congrArg (Subtype.val : K → E) this
  have hP_mem : ∀ z : E, P z ∈ K := fun z => by
    simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem K fun i _ => Submodule.smul_mem K _ (bK i).2
  let M : Submodule ℝ E := LinearMap.ker P.toLinearMap
  have hM_closed : IsClosed (M : Set E) := isClosed_eq P.continuous continuous_const
  haveI : CompleteSpace M := hM_closed.completeSpace_coe
  let TM : M →L[ℝ] F := T.comp M.subtypeL
  have hTM_bij : Function.Bijective TM := by
    constructor
    · intro x₁ x₂ hx
      apply Subtype.ext
      have hsub : (x₁ : E) - x₂ ∈ K := by
        show T (x₁.1 - x₂.1) = 0
        rw [map_sub]; exact sub_eq_zero.mpr hx
      have hP0 : P (x₁.1 - x₂.1) = 0 := by
        rw [map_sub, show P x₁.1 = 0 from x₁.2, show P x₂.1 = 0 from x₂.2, sub_self]
      have hPx := hP_id ⟨x₁.1 - x₂.1, hsub⟩
      exact sub_eq_zero.mp (hPx.symm.trans hP0)
    · intro y
      obtain ⟨z, hz⟩ := hT_surj y
      have hm : z - P z ∈ M := by
        show P (z - P z) = 0
        rw [map_sub, hP_id ⟨P z, hP_mem z⟩, sub_self]
      refine ⟨⟨z - P z, hm⟩, ?_⟩
      change T (z - P z) = y
      rw [map_sub, show T (P z) = 0 from hP_mem z, sub_zero, hz]
  let eTM : M ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective TM
    (LinearMap.ker_eq_bot.mpr hTM_bij.1) (LinearMap.range_eq_top.mpr hTM_bij.2)
  exact ⟨M.subtypeL.comp eTM.symm.toContinuousLinearMap, fun y => eTM.apply_symm_apply y⟩

/-- Given any mixed-weight realization `(W₀, Y₀)` with `choice.tube b₀ = A` and a Fredholm
operator `D : W₀ →L[ℝ] Y₀` compatible with `m.op`, construct a complete
`MixedWeightPiece m b₀ A C` including the bounded linear right inverse `R`. -/
theorem exists_mixedRightInv_of_fredholm {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (C : FloerCompactStabilization m)
    (c : FloerNormChoice m.stage.includeData.1.raw) (hc_tube : c.tube b₀ = A)
    {W₀ Y₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    {srcRel : W₀ → FloerAlong m.stage.includeData.1.raw → Prop}
    (srcReal : IsClassRealization W₀ srcRel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀))
    (srcAE : ∀ w ξ ξ', srcRel w ξ → AEEqOnPlane ξ ξ' →
      ξ' ∈ mixedSourceCarrier c b₀ → srcRel w ξ')
    {tgtRel : Y₀ → FloerForms m.stage.includeData.1.raw → Prop}
    (tgtReal : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀))
    (tgtAE : ∀ y η η', tgtRel y η → AEEqOnPlane η η' →
      η' ∈ mixedTargetCarrier c b₀ → tgtRel y η')
    (D : W₀ →L[ℝ] Y₀)
    (D_compat : ∀ (w : m.W) (w₀ : W₀) (ξ : FloerAlong m.stage.includeData.1.raw)
      (η : FloerForms m.stage.includeData.1.raw),
      m.src.rel w ξ → srcRel w₀ ξ → m.tgt.rel (m.op w) η → tgtRel (D w₀) η)
    (hD_fred : fredholmCondition D) :
    Nonempty (MixedWeightPiece m b₀ A C) := by
  let x := m.stage.includeData.1
  obtain ⟨W_c, _, _, _, ms_c, hms_c⟩ := FloerModels.proved.1 x c
  obtain ⟨Y_c, _, _, _, mt_c, hmt_c⟩ := FloerModels.proved.2.1 x c
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 x m.W W_c m.src ms_c
  obtain ⟨eY, heY, _⟩ := FloerModels.proved.2.2.2 x m.Y Y_c m.tgt mt_c
  obtain ⟨ιW_c, hιW_c⟩ := exists_mixedSourceInclusion_of_choice b₀ ms_c hms_c srcReal
  obtain ⟨ιY_c, hιY_c⟩ := exists_mixedTargetInclusion_of_choice b₀ mt_c hmt_c tgtReal
  let ιW : m.W →L[ℝ] W₀ := ιW_c.comp eW.toContinuousLinearMap
  let ιY : m.Y →L[ℝ] Y₀ := ιY_c.comp eY.toContinuousLinearMap
  have hιW : ∀ w ξ, m.src.rel w ξ → srcRel (ιW w) ξ := fun w ξ hw =>
    hιW_c (eW w) ξ (heW w ξ hw)
  have hιY : ∀ y η, m.tgt.rel y η → tgtRel (ιY y) η := fun y η hy =>
    hιY_c (eY y) η (heY y η hy)
  have hD_ι : ∀ w : m.W, D (ιW w) = ιY (m.op w) := fun w => by
    obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep w
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep (m.op w)
    exact tgtReal.unique _ _ _ (D_compat w (ιW w) ξ η hξ (hιW w ξ hξ) hη) (hιY (m.op w) η hη)
  have hdense_c : Dense (Set.range ιY_c) :=
    dense_range_mixedTargetInclusion b₀ mt_c hmt_c tgtReal ιY_c hιY_c
  have hdense : Dense (Set.range ιY) := by
    have hreq : Set.range ιY = Set.range ιY_c := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨eY y, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨eY.symm y, by simp [ιY]⟩
    rwa [hreq]
  let L : Aux C.n →ₗ[ℝ] Y₀ := ιY.toLinearMap.comp C.L
  have hL_compat : ∀ (a : Aux C.n) (η : FloerForms x.raw), m.tgt.rel (C.L a) η → tgtRel (L a) η :=
    fun a η hη => hιY (C.L a) η hη
  let T_aug : Aux C.n × W₀ →L[ℝ] Y₀ := FamilyDet.augmented D L
  let L_clm : Aux C.n →L[ℝ] Y₀ := T_aug.comp (ContinuousLinearMap.inl ℝ (Aux C.n) W₀)
  have hT_eq : T_aug = ((ContinuousLinearEquiv.refl ℝ Y₀ : Y₀ →L[ℝ] Y₀)).comp
      ((D.coprod L_clm).comp
        (ContinuousLinearEquiv.prodComm ℝ (Aux C.n) W₀ : Aux C.n × W₀ →L[ℝ] W₀ × Aux C.n)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, w⟩
    simp only [T_aug, L_clm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk, ContinuousLinearMap.inl_apply]
    change L a + D w = D w + (L a + D 0)
    rw [map_zero, add_zero, add_comm]
  have hT_fred : fredholmCondition T_aug := by
    rw [hT_eq]
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      (D.coprod L_clm)
      (CompactFredholm.Stability.extension_stable W₀ Y₀ (Aux C.n) D L_clm hD_fred).1
      (ContinuousLinearEquiv.prodComm ℝ (Aux C.n) W₀)
      (ContinuousLinearEquiv.refl ℝ Y₀)
  have hT_range_sub : Set.range ιY ⊆ Set.range T_aug := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨a, w⟩, hwa⟩ := C.surj y
    refine ⟨(a, ιW w), ?_⟩
    change L a + D (ιW w) = ιY y
    rw [hD_ι w]
    change ιY (C.L a) + ιY (m.op w) = ιY y
    rw [← map_add]
    exact congrArg ιY hwa
  have hT_surj : Function.Surjective T_aug := by
    rw [← Set.range_eq_univ]
    have hcl : closure (Set.range ιY) ⊆ Set.range T_aug :=
      closure_minimal hT_range_sub hT_fred.1
    rw [hdense.closure_eq] at hcl
    exact Set.univ_subset_iff.mp hcl
  obtain ⟨R, hR⟩ := exists_bounded_right_inv_of_fredholm_surj T_aug hT_fred hT_surj
  exact ⟨{
    W₀ := W₀
    Y₀ := Y₀
    instW₀ := inferInstance
    instSW₀ := inferInstance
    instY₀ := inferInstance
    instSY₀ := inferInstance
    completeW₀ := inferInstance
    completeY₀ := inferInstance
    choice := c
    tube_eq := hc_tube
    srcRel := srcRel
    srcReal := srcReal
    srcAE := srcAE
    tgtRel := tgtRel
    tgtReal := tgtReal
    tgtAE := tgtAE
    D := D
    D_compat := D_compat
    L := L
    L_compat := hL_compat
    R := R
    right_inv := fun y => by
      have h : L (R y).1 + D (R y).2 = y := hR y
      rwa [add_comm] at h
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
