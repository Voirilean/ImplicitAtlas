import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.NeckData
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Base primitives for the `SO(2)` rotation Banach equivalences ([FH93, Prop. 9])

Provides the smooth rotation profile `(rotC, rotS)` on `[-1, 1]`, pointwise `SO(2)` operators,
`mkNormChoice`, Sobolev/tail blending lemmas, and closed-graph constructors `mkSourceRotEquiv`
and `mkTargetRotEquiv`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### 1. Smooth `SO(2)` rotation angle on `[-1, 1]` -/

/-- Smooth angle function equal to `π / 2` on `s ≤ -1` and `0` on `s ≥ 1`. -/
def rotTheta (s : ℝ) : ℝ :=
  (Real.pi / 2) * (1 - Real.smoothTransition ((s + 1) / 2))

/-- Cosine coefficient `c(s) = cos (rotTheta s)`: `0` on `s ≤ -1`, `1` on `s ≥ 1`. -/
def rotC (s : ℝ) : ℝ := Real.cos (rotTheta s)

/-- Sine coefficient `sn(s) = sin (rotTheta s)`: `1` on `s ≤ -1`, `0` on `s ≥ 1`. -/
def rotS (s : ℝ) : ℝ := Real.sin (rotTheta s)

theorem contDiff_rotTheta : ContDiff ℝ ∞ rotTheta := by
  unfold rotTheta
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (s + 1) / 2) := (contDiff_id.add contDiff_const).div_const 2
  exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp h1))

theorem contDiff_rotC : ContDiff ℝ ∞ rotC :=
  Real.contDiff_cos.comp contDiff_rotTheta

theorem contDiff_rotS : ContDiff ℝ ∞ rotS :=
  Real.contDiff_sin.comp contDiff_rotTheta

theorem rotTheta_of_one_le {s : ℝ} (hs : 1 ≤ s) : rotTheta s = 0 := by
  unfold rotTheta
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem rotTheta_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : rotTheta s = Real.pi / 2 := by
  unfold rotTheta
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem rotC_of_one_le {s : ℝ} (hs : 1 ≤ s) : rotC s = 1 := by
  simp [rotC, rotTheta_of_one_le hs]

theorem rotS_of_one_le {s : ℝ} (hs : 1 ≤ s) : rotS s = 0 := by
  simp [rotS, rotTheta_of_one_le hs]

theorem rotC_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : rotC s = 0 := by
  simp [rotC, rotTheta_of_le_neg_one hs]

theorem rotS_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : rotS s = 1 := by
  simp [rotS, rotTheta_of_le_neg_one hs]

theorem rotC_sq_add_rotS_sq (s : ℝ) : rotC s ^ 2 + rotS s ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (rotTheta s)

theorem deriv_rotTheta_of_one_lt {s : ℝ} (hs : 1 < s) : deriv rotTheta s = 0 := by
  have hev : rotTheta =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact rotTheta_of_one_le (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_rotTheta_of_lt_neg_one {s : ℝ} (hs : s < -1) : deriv rotTheta s = 0 := by
  have hev : rotTheta =ᶠ[𝓝 s] fun _ => Real.pi / 2 := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact rotTheta_of_le_neg_one (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

private theorem tendsto_eq_of_norm {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {a b : E}
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : a = b := by
  by_contra hne
  have hpos : 0 < dist a b := dist_pos.2 hne
  have h1 := Metric.tendsto_atTop.1 ha (dist a b / 2) (half_pos hpos)
  have h2 := Metric.tendsto_atTop.1 hb (dist a b / 2) (half_pos hpos)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  have hle := dist_triangle_left a b (f (max N₁ N₂))
  have ha' := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hb' := hN₂ (max N₁ N₂) (le_max_right _ _)
  linarith

private theorem tendsto_of_sub_zero {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {a : E}
    (h : Tendsto (fun j => f j - a) atTop (𝓝 0)) : Tendsto f atTop (𝓝 a) := by
  have h' := h.add_const a
  have h1 : (fun j => f j - a + a) = f := funext fun j => sub_add_cancel (f j) a
  have h2 : (0 : E) + a = a := zero_add a
  rwa [h1, h2] at h'

theorem deriv_rotTheta_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : deriv rotTheta s = 0 := by
  have hcont : Continuous (deriv rotTheta) :=
    contDiff_rotTheta.continuous_deriv (by simp)
  rcases le_abs.mp hs with h | h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · have hseq : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at h
      have htend : Tendsto (fun n : ℕ => deriv rotTheta (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv rotTheta 1)) :=
        hcont.continuousAt.tendsto.comp hseq
      have htend0 : Tendsto (fun n : ℕ => deriv rotTheta (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n =>
          (deriv_rotTheta_of_one_lt (lt_add_of_pos_right 1 (by positivity))).symm
      exact tendsto_eq_of_norm htend htend0
    · exact deriv_rotTheta_of_one_lt hlt
  · have h' : s ≤ -1 := by linarith
    rcases eq_or_lt_of_le h' with rfl | hlt
    · have hseq : Tendsto (fun n : ℕ => (-1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
        have h := (tendsto_const_nhds (x := (-1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at h
      have htend : Tendsto (fun n : ℕ => deriv rotTheta (-1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv rotTheta (-1))) :=
        hcont.continuousAt.tendsto.comp hseq
      have htend0 : Tendsto (fun n : ℕ => deriv rotTheta (-1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n =>
          (deriv_rotTheta_of_lt_neg_one (sub_lt_self (-1) (by positivity))).symm
      exact tendsto_eq_of_norm htend htend0
    · exact deriv_rotTheta_of_lt_neg_one hlt

theorem hasDerivAt_rotC (s : ℝ) : HasDerivAt rotC (-(rotS s * deriv rotTheta s)) s := by
  have hθ : HasDerivAt rotTheta (deriv rotTheta s) s :=
    (contDiff_rotTheta.differentiable (by simp) s).hasDerivAt
  have h := (Real.hasDerivAt_cos (rotTheta s)).comp s hθ
  convert h using 1
  unfold rotS; ring

theorem hasDerivAt_rotS (s : ℝ) : HasDerivAt rotS (rotC s * deriv rotTheta s) s := by
  have hθ : HasDerivAt rotTheta (deriv rotTheta s) s :=
    (contDiff_rotTheta.differentiable (by simp) s).hasDerivAt
  exact (Real.hasDerivAt_sin (rotTheta s)).comp s hθ

/-! ### 2. Pointwise rotation operators on sections and forms -/

section PointwiseRot

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rotFwd₁ (f₁ f₂ : PlaneCoord → E) (y : PlaneCoord) : E :=
  rotC (y 1) • f₁ y + rotS (y 1) • f₂ y

def rotFwd₂ (f₁ f₂ : PlaneCoord → E) (y : PlaneCoord) : E :=
  (-(rotS (y 1))) • f₁ y + rotC (y 1) • f₂ y

def rotInv₁ (g₁ g₂ : PlaneCoord → E) (y : PlaneCoord) : E :=
  rotC (y 1) • g₁ y + (-(rotS (y 1))) • g₂ y

def rotInv₂ (g₁ g₂ : PlaneCoord → E) (y : PlaneCoord) : E :=
  rotS (y 1) • g₁ y + rotC (y 1) • g₂ y

theorem rotInv₁_rotFwd (f₁ f₂ : PlaneCoord → E) :
    rotInv₁ (rotFwd₁ f₁ f₂) (rotFwd₂ f₁ f₂) = f₁ := by
  funext y
  simp only [rotInv₁, rotFwd₁, rotFwd₂, smul_add, smul_smul]
  have hcs := rotC_sq_add_rotS_sq (y 1)
  have h1 : (rotC (y 1) * rotC (y 1) + -(rotS (y 1)) * -(rotS (y 1))) • f₁ y = f₁ y := by
    have : rotC (y 1) * rotC (y 1) + -(rotS (y 1)) * -(rotS (y 1)) = 1 := by nlinarith
    rw [this, one_smul]
  have h2 : (rotC (y 1) * rotS (y 1) + -(rotS (y 1)) * rotC (y 1)) • f₂ y = 0 := by
    have : rotC (y 1) * rotS (y 1) + -(rotS (y 1)) * rotC (y 1) = 0 := by ring
    rw [this, zero_smul]
  calc (rotC (y 1) * rotC (y 1)) • f₁ y + (rotC (y 1) * rotS (y 1)) • f₂ y +
        ((-(rotS (y 1)) * -(rotS (y 1))) • f₁ y + (-(rotS (y 1)) * rotC (y 1)) • f₂ y)
      = (rotC (y 1) * rotC (y 1) + -(rotS (y 1)) * -(rotS (y 1))) • f₁ y +
        (rotC (y 1) * rotS (y 1) + -(rotS (y 1)) * rotC (y 1)) • f₂ y := by
          rw [add_smul, add_smul]; abel
    _ = f₁ y := by rw [h1, h2, add_zero]

theorem rotInv₂_rotFwd (f₁ f₂ : PlaneCoord → E) :
    rotInv₂ (rotFwd₁ f₁ f₂) (rotFwd₂ f₁ f₂) = f₂ := by
  funext y
  simp only [rotInv₂, rotFwd₁, rotFwd₂, smul_add, smul_smul]
  have hcs := rotC_sq_add_rotS_sq (y 1)
  have h1 : (rotS (y 1) * rotC (y 1) + rotC (y 1) * -(rotS (y 1))) • f₁ y = 0 := by
    have : rotS (y 1) * rotC (y 1) + rotC (y 1) * -(rotS (y 1)) = 0 := by ring
    rw [this, zero_smul]
  have h2 : (rotS (y 1) * rotS (y 1) + rotC (y 1) * rotC (y 1)) • f₂ y = f₂ y := by
    have : rotS (y 1) * rotS (y 1) + rotC (y 1) * rotC (y 1) = 1 := by nlinarith
    rw [this, one_smul]
  calc (rotS (y 1) * rotC (y 1)) • f₁ y + (rotS (y 1) * rotS (y 1)) • f₂ y +
        ((rotC (y 1) * -(rotS (y 1))) • f₁ y + (rotC (y 1) * rotC (y 1)) • f₂ y)
      = (rotS (y 1) * rotC (y 1) + rotC (y 1) * -(rotS (y 1))) • f₁ y +
        (rotS (y 1) * rotS (y 1) + rotC (y 1) * rotC (y 1)) • f₂ y := by
          rw [add_smul, add_smul]; abel
    _ = f₂ y := by rw [h1, h2, zero_add]

theorem rotFwd₁_rotInv (g₁ g₂ : PlaneCoord → E) :
    rotFwd₁ (rotInv₁ g₁ g₂) (rotInv₂ g₁ g₂) = g₁ := by
  funext y
  simp only [rotFwd₁, rotInv₁, rotInv₂, smul_add, smul_smul]
  have hcs := rotC_sq_add_rotS_sq (y 1)
  have h1 : (rotC (y 1) * rotC (y 1) + rotS (y 1) * rotS (y 1)) • g₁ y = g₁ y := by
    have : rotC (y 1) * rotC (y 1) + rotS (y 1) * rotS (y 1) = 1 := by nlinarith
    rw [this, one_smul]
  have h2 : (rotC (y 1) * -(rotS (y 1)) + rotS (y 1) * rotC (y 1)) • g₂ y = 0 := by
    have : rotC (y 1) * -(rotS (y 1)) + rotS (y 1) * rotC (y 1) = 0 := by ring
    rw [this, zero_smul]
  calc (rotC (y 1) * rotC (y 1)) • g₁ y + (rotC (y 1) * -(rotS (y 1))) • g₂ y +
        ((rotS (y 1) * rotS (y 1)) • g₁ y + (rotS (y 1) * rotC (y 1)) • g₂ y)
      = (rotC (y 1) * rotC (y 1) + rotS (y 1) * rotS (y 1)) • g₁ y +
        (rotC (y 1) * -(rotS (y 1)) + rotS (y 1) * rotC (y 1)) • g₂ y := by
          rw [add_smul, add_smul]; abel
    _ = g₁ y := by rw [h1, h2, add_zero]

theorem rotFwd₂_rotInv (g₁ g₂ : PlaneCoord → E) :
    rotFwd₂ (rotInv₁ g₁ g₂) (rotInv₂ g₁ g₂) = g₂ := by
  funext y
  simp only [rotFwd₂, rotInv₁, rotInv₂, smul_add, smul_smul]
  have hcs := rotC_sq_add_rotS_sq (y 1)
  have h1 : (-(rotS (y 1)) * rotC (y 1) + rotC (y 1) * rotS (y 1)) • g₁ y = 0 := by
    have : -(rotS (y 1)) * rotC (y 1) + rotC (y 1) * rotS (y 1) = 0 := by ring
    rw [this, zero_smul]
  have h2 : (-(rotS (y 1)) * -(rotS (y 1)) + rotC (y 1) * rotC (y 1)) • g₂ y = g₂ y := by
    have : -(rotS (y 1)) * -(rotS (y 1)) + rotC (y 1) * rotC (y 1) = 1 := by nlinarith
    rw [this, one_smul]
  calc (-(rotS (y 1)) * rotC (y 1)) • g₁ y + (-(rotS (y 1)) * -(rotS (y 1))) • g₂ y +
        ((rotC (y 1) * rotS (y 1)) • g₁ y + (rotC (y 1) * rotC (y 1)) • g₂ y)
      = (-(rotS (y 1)) * rotC (y 1) + rotC (y 1) * rotS (y 1)) • g₁ y +
        (-(rotS (y 1)) * -(rotS (y 1)) + rotC (y 1) * rotC (y 1)) • g₂ y := by
          rw [add_smul, add_smul]; abel
    _ = g₂ y := by rw [h1, h2, zero_add]

end PointwiseRot

/-! ### 3. Norm choices with prescribed cutoff and tubes -/

/-- Build a `FloerNormChoice X` with a prescribed cutoff `N ≥ 0` and prescribed endpoint tubes `A`
satisfying `X.map.inTube b (A b) N`. -/
def mkNormChoice (X : FloerCylinderInput) (N : ℝ) (hN : 0 ≤ N)
    (A : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b))
    (hin : ∀ b : Bool, X.map.inTube b (A b) N) : FloerNormChoice X := by
  classical
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (Norm.continuous_liftMap X)).mem_nhds (mem_extChartAt_source (I := X.target.I) _))
  let r : PlaneCoord → ℝ := fun y => Classical.choose (hr y)
  have hr0 : ∀ y, 0 < r y := fun y => (Classical.choose_spec (hr y)).1
  have hrs : ∀ y, Metric.closedBall y (r y) ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source :=
    fun y => (Classical.choose_spec (hr y)).2
  have hcov := (Norm.isCompact_core N hN).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  let t : Finset PlaneCoord := Classical.choose hcov
  have ht : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ N} ⊆
      ⋃ y ∈ t, Metric.ball y (r y) := (Classical.choose_spec hcov).2
  let c0 : FloerNormChoice X := Classical.choice (Norm.floerNormChoice_nonempty X)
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
  exact
    { cut := N
      zero_le_cut := hN
      tube := A
      inTube := hin
      m := t.card
      patch := fun j => P (t.equivFin.symm j).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
        refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
        change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
          (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
        rw [Equiv.symm_apply_apply]
        exact hyz }

/-! ### 4. Generic blending lemmas for `IsLocalSobolev` and tails -/

private theorem isChartSobolev_mul_smooth_scalar {U : Set PlaneCoord} (hU : IsOpen U)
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

private theorem isChartSobolev_add_scalar {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) (hg : IsChartSobolev U m 2 g) :
    IsChartSobolev U m 2 (fun y => f y + g y) := by
  obtain ⟨Gf, hGf⟩ := hf
  obtain ⟨Gg, hGg⟩ := hg
  refine ⟨fun ab y => Gf ab y + Gg ab y, fun ab hab => ?_⟩
  refine ⟨?_, (hGf ab hab).2.add (hGg ab hab).2⟩
  exact Seminorm.word_add hU (chartDirectionWord ab) (hGf ab hab).1 (hGg ab hab).1

/-- Local Sobolev regularity of a smooth `y 1`-blending `a(y 1) • f_pos y + b(y 1) • f_neg y`
across a matching neck `[-2, 2]`. -/
theorem isLocalSobolev_blend {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p_d q_d p_p q_p p_n q_n : FloerEnd T}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_p : FloerCylinderPath T p_p q_p} {hP_p : P_p.admissible k δ} {u_p : FloerCylinderMap T p_p q_p}
    {P_n : FloerCylinderPath T p_n q_n} {hP_n : P_n.admissible k δ} {u_n : FloerCylinderMap T p_n q_n}
    {m : ℕ} {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha_neg : ∀ s : ℝ, s ≤ -1 → a s = 0)
    (hb_pos : ∀ s : ℝ, 1 ≤ s → b s = 0)
    (hu_pos : ∀ y : PlaneCoord, -2 ≤ y 1 → u_d.outward true y = u_p.outward true y)
    (hu_neg : ∀ y : PlaneCoord, y 1 ≤ 2 → u_d.outward true y = u_n.outward true y)
    {f_pos f_neg : PlaneCoord → T.E}
    (hfp : (⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩ : FloerCylinderInput).IsLocalSobolev m f_pos)
    (hfn : (⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩ : FloerCylinderInput).IsLocalSobolev m f_neg) :
    (⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩ : FloerCylinderInput).IsLocalSobolev m
      (fun y => a (y 1) • f_pos y + b (y 1) • f_neg y) := by
  let X_dst : FloerCylinderInput := ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
  let X_pos : FloerCylinderInput := ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩
  let X_neg : FloerCylinderInput := ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩
  intro P j
  refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
  have huc := Norm.continuous_liftMap X_dst
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let hS_src : Set PlaneCoord := {y | u_d.outward true y ∈ (extChartAt T.I P.base).source}
  have hS_open : IsOpen hS_src := (isOpen_extChartAt_source (I := T.I) P.base).preimage huc
  have hz_src : z ∈ hS_src := P.inPatch hz
  have ball_sobolev : ∀ {p_s q_s : FloerEnd T} {P_s : FloerCylinderPath T p_s q_s}
      {hP_s : P_s.admissible k δ} {u_s : FloerCylinderMap T p_s q_s}
      (f_src : PlaneCoord → T.E)
      (_ : (⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩ : FloerCylinderInput).IsLocalSobolev m f_src)
      (r : ℝ) (_ : 0 < r)
      (_ : ∀ w ∈ closedBall z r, w ∈ hS_src ∧ u_d.outward true w = u_s.outward true w),
      IsChartSobolev (ball z r) m 2 (fun y => P.expr f_src y j) := by
    intro p_s q_s P_s hP_s u_s f_src hf_src r hr hbr
    let P' : FloerPatch ⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩ :=
      { base := P.base
        dim := P.dim
        frame := P.frame
        region := ball z r
        isOpen_region := isOpen_ball
        isCompact_closure :=
          (isCompact_closedBall z r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        inPatch := fun w hw => by
          have hw' := hbr w (closure_ball_subset_closedBall hw)
          change u_s.outward true w ∈ (extChartAt T.I P.base).source
          rw [← hw'.2]
          exact hw'.1 }
    have hsob : IsChartSobolev (ball z r) m 2 (fun y => P'.expr f_src y j) := hf_src P' j
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z r) isOpen_ball m 2
      ⟨by norm_num, by norm_num⟩ (fun y => P'.expr f_src y j)
      (fun y => P.expr f_src y j) ?_ hsob).1
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hy' := (hbr y (ball_subset_closedBall hy)).2
    simp only [FloerPatch.expr, P', FloerCylinderInput.liftMap]
    rw [hy']
  by_cases hgt : 1 < z 1
  · have hO : IsOpen (hS_src ∩ {y : PlaneCoord | 1 < y 1}) :=
      hS_open.inter (isOpen_lt continuous_const h1c)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hgt⟩
    have hbr : ∀ w ∈ closedBall z (r / 2), w ∈ hS_src ∧ u_d.outward true w = u_p.outward true w := by
      intro w hw
      have h1 := hsub (closedBall_subset_ball (by linarith) hw)
      have hw1 : 1 < w 1 := h1.2
      exact ⟨h1.1, hu_pos w (by linarith)⟩
    have hpos_sob := ball_sobolev f_pos hfp (r / 2) (half_pos hr) hbr
    have hmul := isChartSobolev_mul_smooth_scalar isOpen_ball
      ((isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      ha hpos_sob
    refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2)) isOpen_ball m 2
      ⟨by norm_num, by norm_num⟩ _ _ ?_ hmul).1
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hy1 : 1 < y 1 := (hsub (closedBall_subset_ball (by linarith) (ball_subset_closedBall hy))).2
    simp only [FloerPatch.expr, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hb_pos (y 1) (le_of_lt hy1), zero_mul, add_zero]
  · by_cases hlt : z 1 < -1
    · have hO : IsOpen (hS_src ∩ {y : PlaneCoord | y 1 < -1}) :=
        hS_open.inter (isOpen_lt h1c continuous_const)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hlt⟩
      have hbr : ∀ w ∈ closedBall z (r / 2), w ∈ hS_src ∧ u_d.outward true w = u_n.outward true w := by
        intro w hw
        have h1 := hsub (closedBall_subset_ball (by linarith) hw)
        have hw1 : w 1 < -1 := h1.2
        exact ⟨h1.1, hu_neg w (by linarith)⟩
      have hneg_sob := ball_sobolev f_neg hfn (r / 2) (half_pos hr) hbr
      have hmul := isChartSobolev_mul_smooth_scalar isOpen_ball
        ((isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
        hb hneg_sob
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2)) isOpen_ball m 2
        ⟨by norm_num, by norm_num⟩ _ _ ?_ hmul).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy1 : y 1 < -1 := (hsub (closedBall_subset_ball (by linarith) (ball_subset_closedBall hy))).2
      simp only [FloerPatch.expr, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ha_neg (y 1) (le_of_lt hy1), zero_mul, zero_add]
    · have hz_mid : -2 < z 1 ∧ z 1 < 2 := ⟨by linarith, by linarith⟩
      have hO : IsOpen (hS_src ∩ ({y : PlaneCoord | -2 < y 1} ∩ {y : PlaneCoord | y 1 < 2})) :=
        hS_open.inter ((isOpen_lt continuous_const h1c).inter (isOpen_lt h1c continuous_const))
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hz_mid⟩
      have hbr_pos : ∀ w ∈ closedBall z (r / 2), w ∈ hS_src ∧ u_d.outward true w = u_p.outward true w := by
        intro w hw
        have h1 := hsub (closedBall_subset_ball (by linarith) hw)
        exact ⟨h1.1, hu_pos w (le_of_lt h1.2.1)⟩
      have hbr_neg : ∀ w ∈ closedBall z (r / 2), w ∈ hS_src ∧ u_d.outward true w = u_n.outward true w := by
        intro w hw
        have h1 := hsub (closedBall_subset_ball (by linarith) hw)
        exact ⟨h1.1, hu_neg w (le_of_lt h1.2.2)⟩
      have hpos_sob := ball_sobolev f_pos hfp (r / 2) (half_pos hr) hbr_pos
      have hneg_sob := ball_sobolev f_neg hfn (r / 2) (half_pos hr) hbr_neg
      have hcomp := (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
      have hsum := isChartSobolev_add_scalar isOpen_ball
        (isChartSobolev_mul_smooth_scalar isOpen_ball hcomp ha hpos_sob)
        (isChartSobolev_mul_smooth_scalar isOpen_ball hcomp hb hneg_sob)
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2)) isOpen_ball m 2
        ⟨by norm_num, by norm_num⟩ _ _ ?_ hsum).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y _
      simp only [FloerPatch.expr, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Scalar multiplication preserves `IsFloerTail`. -/
theorem isFloerTail_const_smul {n m : ℕ} {δ N : ℝ} (c : ℝ)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ N (fun y => c • f y) := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨fun i ab y => c * G i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨Seminorm.word_smul (chartDirectionWord ab) c (hG i ab hab).1,
      fun y => by simp [(hG i ab hab).2.1 y], (hG i ab hab).2.2.const_mul c⟩
  · have hbound : floerTailJetPow m δ N (fun i ab y => c * G i ab y) =
        ENNReal.ofReal (c ^ 2) * floerTailJetPow m δ N G := by
      unfold floerTailJetPow
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1; ring
    rw [hbound]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Congruence of `IsFloerTail` across two cylinder inputs sharing the same orbit and tube at
end `b`, whenever the maps and sections agree on `endStrip N`. -/
theorem isFloerTail_congr_end {T : FloerTarget}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ N : ℝ} {m : ℕ}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (b : Bool) (B : FloerTube (floerOrbitAt p₁ q₁ b))
    (hEnd : floerOrbitAt p₁ q₁ b = floerOrbitAt p₂ q₂ b)
    (g₁ g₂ : PlaneCoord → T.E)
    (hmap : ∀ y ∈ endStrip N, u₁.outward b y = u₂.outward b y)
    (hg : ∀ y ∈ endStrip N, g₁ (reflectAt b y) = g₂ (reflectAt b y))
    (ht : IsFloerTail m δ N
      ((⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩ : FloerCylinderInput).tubeExpr b B g₁)) :
    IsFloerTail m δ N
      ((⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩ : FloerCylinderInput).tubeExpr b (hEnd ▸ B) g₂) := by
  letI := T.σ.manifold
  have hcast : ∀ (e₁ e₂ : FloerEnd T) (B₁ : FloerTube e₁) (B₂ : FloerTube e₂) (he : e₁ = e₂),
      he ▸ B₁ = B₂ →
      IsFloerTail m δ N (fun y => mfderiv T.I 𝓘(ℝ, Fin B₁.n → ℝ) (B₁.log (y 0 : FloerTime))
        (u₁.outward b y) (g₁ (reflectAt b y))) →
      IsFloerTail m δ N (fun y => mfderiv T.I 𝓘(ℝ, Fin B₂.n → ℝ) (B₂.log (y 0 : FloerTime))
        (u₂.outward b y) (g₂ (reflectAt b y))) := by
    intro e₁ e₂ B₁ B₂ he hB ht₁
    subst he
    subst hB
    obtain ⟨G, hG, hfin⟩ := ht₁
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
    have hae : (fun y => (mfderiv T.I 𝓘(ℝ, Fin B₁.n → ℝ) (B₁.log (y 0 : FloerTime))
        (u₁.outward b y) (g₁ (reflectAt b y)) : Fin B₁.n → ℝ) i) =ᵐ[volume.restrict (endStrip N)]
        (fun y => (mfderiv T.I 𝓘(ℝ, Fin B₁.n → ℝ) (B₁.log (y 0 : FloerTime))
        (u₂.outward b y) (g₂ (reflectAt b y)) : Fin B₁.n → ℝ) i) := by
      filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' N).measurableSet] with y hy
      rw [hmap y hy, hg y hy]
    exact FloerEndMap.Tube.word_congr_left hae _ _ (hG i ab hab).1
  exact hcast (floerOrbitAt p₁ q₁ b) (floerOrbitAt p₂ q₂ b) B (hEnd ▸ B) hEnd rfl ht

/-! ### 5. Closed-graph continuity and equivalence constructors -/

/-- Closed-graph continuity for a linear map `L : W₁ × W₂ →ₗ[ℝ] W₃ × Wq` acting by pointwise
smooth scalar combinations on representatives. -/
theorem source_blend_continuous
    {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ p₃ q₃ pq qq : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ}
    {u₁ : FloerCylinderMap T p₁ q₁} {hu₁ : u₁.weighted k δ}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ}
    {u₂ : FloerCylinderMap T p₂ q₂} {hu₂ : u₂.weighted k δ}
    {P₃ : FloerCylinderPath T p₃ q₃} {hP₃ : P₃.admissible k δ}
    {u₃ : FloerCylinderMap T p₃ q₃} {hu₃ : u₃.weighted k δ}
    {Pq : FloerCylinderPath T pq qq} {hPq : Pq.admissible k δ}
    {uq : FloerCylinderMap T pq qq} {huq : uq.weighted k δ}
    {W₁ W₂ W₃ Wq : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [CompleteSpace W₃]
    [NormedAddCommGroup Wq] [NormedSpace ℝ Wq] [CompleteSpace Wq]
    (ms₁ : FloerSourceModel ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩ W₁)
    (ms₂ : FloerSourceModel ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩ W₂)
    (ms₃ : FloerSourceModel ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩ W₃)
    (msq : FloerSourceModel ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩ Wq)
    (a₁ b₁ a₂ b₂ : ℝ → ℝ)
    (L : (W₁ × W₂) →ₗ[ℝ] (W₃ × Wq))
    (hL : ∀ w₁ w₂ (ξ₁ ξ₂ : PlaneCoord → T.E), ms₁.rel w₁ ξ₁ → ms₂.rel w₂ ξ₂ →
      ms₃.rel (L (w₁, w₂)).1 (fun y => a₁ (y 1) • ξ₁ y + b₁ (y 1) • ξ₂ y) ∧
      msq.rel (L (w₁, w₂)).2 (fun y => a₂ (y 1) • ξ₁ y + b₂ (y 1) • ξ₂ y)) :
    Continuous L := by
  let x₁ : FloerOperatorDatum := ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩
  let x₂ : FloerOperatorDatum := ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩
  let x₃ : FloerOperatorDatum := ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩
  let xq : FloerOperatorDatum := ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩
  refine L.continuous_of_seq_closed_graph fun u v w hu hw => ?_
  choose ξ₁s hξ₁s using fun n => ms₁.isRealization.exists_rep (u n).1
  choose ξ₂s hξ₂s using fun n => ms₂.isRealization.exists_rep (u n).2
  obtain ⟨ξ₁, hξ₁⟩ := ms₁.isRealization.exists_rep v.1
  obtain ⟨ξ₂, hξ₂⟩ := ms₂.isRealization.exists_rep v.2
  obtain ⟨ζ₃, hζ₃⟩ := ms₃.isRealization.exists_rep w.1
  obtain ⟨ζq, hζq⟩ := msq.isRealization.exists_rep w.2
  have hu1 : Tendsto (fun n => ms₁.choice.sourceNorm (ξ₁s n - ξ₁)) atTop (𝓝 0) := by
    have e : (fun n => ms₁.choice.sourceNorm (ξ₁s n - ξ₁)) = fun n => ‖(u n).1 - v.1‖ := by
      funext n
      exact (ms₁.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub ms₁ (hξ₁s n) hξ₁)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_fst.continuousAt.tendsto.comp hu)
  have hu2 : Tendsto (fun n => ms₂.choice.sourceNorm (ξ₂s n - ξ₂)) atTop (𝓝 0) := by
    have e : (fun n => ms₂.choice.sourceNorm (ξ₂s n - ξ₂)) = fun n => ‖(u n).2 - v.2‖ := by
      funext n
      exact (ms₂.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub ms₂ (hξ₂s n) hξ₂)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.continuousAt.tendsto.comp hu)
  let F₁ : ℕ → FloerAlong x₃.raw := fun n y => a₁ (y 1) • ξ₁s n y + b₁ (y 1) • ξ₂s n y
  let F₂ : ℕ → FloerAlong xq.raw := fun n y => a₂ (y 1) • ξ₁s n y + b₂ (y 1) • ξ₂s n y
  have hw1 : Tendsto (fun n => ms₃.choice.sourceNorm (F₁ n - ζ₃)) atTop (𝓝 0) := by
    have e : (fun n => ms₃.choice.sourceNorm (F₁ n - ζ₃)) = fun n => ‖(L (u n)).1 - w.1‖ := by
      funext n
      exact (ms₃.isRealization.norm_rep _ _
        (FloerOperatorBound.source_sub ms₃ (hL _ _ _ _ (hξ₁s n) (hξ₂s n)).1 hζ₃)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_fst.continuousAt.tendsto.comp hw)
  have hw2 : Tendsto (fun n => msq.choice.sourceNorm (F₂ n - ζq)) atTop (𝓝 0) := by
    have e : (fun n => msq.choice.sourceNorm (F₂ n - ζq)) = fun n => ‖(L (u n)).2 - w.2‖ := by
      funext n
      exact (msq.isRealization.norm_rep _ _
        (FloerOperatorBound.source_sub msq (hL _ _ _ _ (hξ₁s n) (hξ₂s n)).2 hζq)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.continuousAt.tendsto.comp hw)
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      ms₁.choice.sourceNorm (ξ₁s n - ξ₁) ≤ (1 / 2 : ℝ) ^ j ∧
      ms₂.choice.sourceNorm (ξ₂s n - ξ₂) ≤ (1 / 2 : ℝ) ^ j ∧
      ms₃.choice.sourceNorm (F₁ n - ζ₃) ≤ (1 / 2 : ℝ) ^ j ∧
      msq.choice.sourceNorm (F₂ n - ζq) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    filter_upwards [hu1.eventually (Iic_mem_nhds hpos), hu2.eventually (Iic_mem_nhds hpos),
      hw1.eventually (Iic_mem_nhds hpos), hw2.eventually (Iic_mem_nhds hpos)] with n a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have ha1 := (Seminorm.alongSeminorm x₁ ms₁.choice x₁.raw.k).2.2.2 (fun j => ξ₁s (φ j) - ξ₁)
    (fun j => ms₁.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms₁ (hξ₁s (φ j)) hξ₁))
    (fun j => (hφ j).1)
  have ha2 := (Seminorm.alongSeminorm x₂ ms₂.choice x₂.raw.k).2.2.2 (fun j => ξ₂s (φ j) - ξ₂)
    (fun j => ms₂.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms₂ (hξ₂s (φ j)) hξ₂))
    (fun j => (hφ j).2.1)
  have hb1 := (Seminorm.alongSeminorm x₃ ms₃.choice x₃.raw.k).2.2.2 (fun j => F₁ (φ j) - ζ₃)
    (fun j => ms₃.isRealization.rep_mem _ _
      (FloerOperatorBound.source_sub ms₃ (hL _ _ _ _ (hξ₁s (φ j)) (hξ₂s (φ j))).1 hζ₃))
    (fun j => (hφ j).2.2.1)
  have hb2 := (Seminorm.alongSeminorm xq msq.choice xq.raw.k).2.2.2 (fun j => F₂ (φ j) - ζq)
    (fun j => msq.isRealization.rep_mem _ _
      (FloerOperatorBound.source_sub msq (hL _ _ _ _ (hξ₁s (φ j)) (hξ₂s (φ j))).2 hζq))
    (fun j => (hφ j).2.2.2)
  have hae1 : AEEqOnPlane (fun y => a₁ (y 1) • ξ₁ y + b₁ (y 1) • ξ₂ y) ζ₃ := by
    filter_upwards [ha1, ha2, hb1] with y h1 h2 h3
    have ht1 : Tendsto (fun j => ξ₁s (φ j) y) atTop (𝓝 (ξ₁ y)) := tendsto_of_sub_zero h1
    have ht2 : Tendsto (fun j => ξ₂s (φ j) y) atTop (𝓝 (ξ₂ y)) := tendsto_of_sub_zero h2
    have ht3 : Tendsto (fun j => F₁ (φ j) y) atTop (𝓝 (ζ₃ y)) := tendsto_of_sub_zero h3
    have hlim : Tendsto (fun j => F₁ (φ j) y) atTop (𝓝 (a₁ (y 1) • ξ₁ y + b₁ (y 1) • ξ₂ y)) :=
      (ht1.const_smul (a₁ (y 1))).add (ht2.const_smul (b₁ (y 1)))
    exact tendsto_eq_of_norm hlim ht3
  have hae2 : AEEqOnPlane (fun y => a₂ (y 1) • ξ₁ y + b₂ (y 1) • ξ₂ y) ζq := by
    filter_upwards [ha1, ha2, hb2] with y h1 h2 h3
    have ht1 : Tendsto (fun j => ξ₁s (φ j) y) atTop (𝓝 (ξ₁ y)) := tendsto_of_sub_zero h1
    have ht2 : Tendsto (fun j => ξ₂s (φ j) y) atTop (𝓝 (ξ₂ y)) := tendsto_of_sub_zero h2
    have ht3 : Tendsto (fun j => F₂ (φ j) y) atTop (𝓝 (ζq y)) := tendsto_of_sub_zero h3
    have hlim : Tendsto (fun j => F₂ (φ j) y) atTop (𝓝 (a₂ (y 1) • ξ₁ y + b₂ (y 1) • ξ₂ y)) :=
      (ht1.const_smul (a₂ (y 1))).add (ht2.const_smul (b₂ (y 1)))
    exact tendsto_eq_of_norm hlim ht3
  have hLv := hL v.1 v.2 ξ₁ ξ₂ hξ₁ hξ₂
  refine Prod.ext ?_ ?_
  · exact ms₃.isRealization.unique _ _ _ hζ₃
      (ms₃.ae_rep _ _ _ hLv.1 hae1 (ms₃.isRealization.rep_mem _ _ hζ₃))
  · exact msq.isRealization.unique _ _ _ hζq
      (msq.ae_rep _ _ _ hLv.2 hae2 (msq.isRealization.rep_mem _ _ hζq))

/-- Closed-graph continuity for a linear map `L : Y₁ × Y₂ →ₗ[ℝ] Y₃ × Yq` acting by pointwise
smooth scalar combinations on target forms. -/
theorem target_blend_continuous
    {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ p₃ q₃ pq qq : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ}
    {u₁ : FloerCylinderMap T p₁ q₁} {hu₁ : u₁.weighted k δ}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ}
    {u₂ : FloerCylinderMap T p₂ q₂} {hu₂ : u₂.weighted k δ}
    {P₃ : FloerCylinderPath T p₃ q₃} {hP₃ : P₃.admissible k δ}
    {u₃ : FloerCylinderMap T p₃ q₃} {hu₃ : u₃.weighted k δ}
    {Pq : FloerCylinderPath T pq qq} {hPq : Pq.admissible k δ}
    {uq : FloerCylinderMap T pq qq} {huq : uq.weighted k δ}
    {Y₁ Y₂ Y₃ Yq : Type}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [CompleteSpace Y₃]
    [NormedAddCommGroup Yq] [NormedSpace ℝ Yq] [CompleteSpace Yq]
    (mt₁ : FloerTargetModel ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩ Y₁)
    (mt₂ : FloerTargetModel ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩ Y₂)
    (mt₃ : FloerTargetModel ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩ Y₃)
    (mtq : FloerTargetModel ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩ Yq)
    (a₁ b₁ a₂ b₂ : ℝ → ℝ)
    (L : (Y₁ × Y₂) →ₗ[ℝ] (Y₃ × Yq))
    (hL : ∀ y₁ y₂ (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), mt₁.rel y₁ η₁ → mt₂.rel y₂ η₂ →
      mt₃.rel (L (y₁, y₂)).1 (fun y => a₁ (y 1) • η₁ y + b₁ (y 1) • η₂ y) ∧
      mtq.rel (L (y₁, y₂)).2 (fun y => a₂ (y 1) • η₁ y + b₂ (y 1) • η₂ y)) :
    Continuous L := by
  let x₁ : FloerOperatorDatum := ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩
  let x₂ : FloerOperatorDatum := ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩
  let x₃ : FloerOperatorDatum := ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩
  let xq : FloerOperatorDatum := ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩
  refine L.continuous_of_seq_closed_graph fun u v w hu hw => ?_
  choose η₁s hη₁s using fun n => mt₁.isRealization.exists_rep (u n).1
  choose η₂s hη₂s using fun n => mt₂.isRealization.exists_rep (u n).2
  obtain ⟨η₁, hη₁⟩ := mt₁.isRealization.exists_rep v.1
  obtain ⟨η₂, hη₂⟩ := mt₂.isRealization.exists_rep v.2
  obtain ⟨ζ₃, hζ₃⟩ := mt₃.isRealization.exists_rep w.1
  obtain ⟨ζq, hζq⟩ := mtq.isRealization.exists_rep w.2
  have hu1 : Tendsto (fun n => mt₁.choice.targetNorm (η₁s n - η₁)) atTop (𝓝 0) := by
    have e : (fun n => mt₁.choice.targetNorm (η₁s n - η₁)) = fun n => ‖(u n).1 - v.1‖ := by
      funext n
      exact (mt₁.isRealization.norm_rep _ _ (FloerOperatorBound.target_sub mt₁ (hη₁s n) hη₁)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_fst.continuousAt.tendsto.comp hu)
  have hu2 : Tendsto (fun n => mt₂.choice.targetNorm (η₂s n - η₂)) atTop (𝓝 0) := by
    have e : (fun n => mt₂.choice.targetNorm (η₂s n - η₂)) = fun n => ‖(u n).2 - v.2‖ := by
      funext n
      exact (mt₂.isRealization.norm_rep _ _ (FloerOperatorBound.target_sub mt₂ (hη₂s n) hη₂)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.continuousAt.tendsto.comp hu)
  let F₁ : ℕ → FloerForms x₃.raw := fun n y => a₁ (y 1) • η₁s n y + b₁ (y 1) • η₂s n y
  let F₂ : ℕ → FloerForms xq.raw := fun n y => a₂ (y 1) • η₁s n y + b₂ (y 1) • η₂s n y
  have hw1 : Tendsto (fun n => mt₃.choice.targetNorm (F₁ n - ζ₃)) atTop (𝓝 0) := by
    have e : (fun n => mt₃.choice.targetNorm (F₁ n - ζ₃)) = fun n => ‖(L (u n)).1 - w.1‖ := by
      funext n
      exact (mt₃.isRealization.norm_rep _ _
        (FloerOperatorBound.target_sub mt₃ (hL _ _ _ _ (hη₁s n) (hη₂s n)).1 hζ₃)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_fst.continuousAt.tendsto.comp hw)
  have hw2 : Tendsto (fun n => mtq.choice.targetNorm (F₂ n - ζq)) atTop (𝓝 0) := by
    have e : (fun n => mtq.choice.targetNorm (F₂ n - ζq)) = fun n => ‖(L (u n)).2 - w.2‖ := by
      funext n
      exact (mtq.isRealization.norm_rep _ _
        (FloerOperatorBound.target_sub mtq (hL _ _ _ _ (hη₁s n) (hη₂s n)).2 hζq)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.continuousAt.tendsto.comp hw)
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      mt₁.choice.targetNorm (η₁s n - η₁) ≤ (1 / 2 : ℝ) ^ j ∧
      mt₂.choice.targetNorm (η₂s n - η₂) ≤ (1 / 2 : ℝ) ^ j ∧
      mt₃.choice.targetNorm (F₁ n - ζ₃) ≤ (1 / 2 : ℝ) ^ j ∧
      mtq.choice.targetNorm (F₂ n - ζq) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    filter_upwards [hu1.eventually (Iic_mem_nhds hpos), hu2.eventually (Iic_mem_nhds hpos),
      hw1.eventually (Iic_mem_nhds hpos), hw2.eventually (Iic_mem_nhds hpos)] with n a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have hcomp_ae : ∀ d : Fin 2,
      (∀ᵐ y : PlaneCoord, Tendsto (fun j => (η₁s (φ j) y - η₁ y) (planeDir d)) atTop (𝓝 0)) ∧
      (∀ᵐ y : PlaneCoord, Tendsto (fun j => (η₂s (φ j) y - η₂ y) (planeDir d)) atTop (𝓝 0)) ∧
      (∀ᵐ y : PlaneCoord, Tendsto (fun j => (F₁ (φ j) y - ζ₃ y) (planeDir d)) atTop (𝓝 0)) ∧
      (∀ᵐ y : PlaneCoord, Tendsto (fun j => (F₂ (φ j) y - ζq y) (planeDir d)) atTop (𝓝 0)) := by
    intro d
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Seminorm.alongSeminorm x₁ mt₁.choice (x₁.raw.k - 1)).2.2.2
        (fun j => component x₁ d (η₁s (φ j) - η₁))
        (fun j => (mem_targetCarrier_iff.1 (mt₁.isRealization.rep_mem _ _
          (FloerOperatorBound.target_sub mt₁ (hη₁s (φ j)) hη₁))).2.2 d)
        (fun j => (targetNorm_component mt₁.choice _ d).trans (hφ j).1)
    · exact (Seminorm.alongSeminorm x₂ mt₂.choice (x₂.raw.k - 1)).2.2.2
        (fun j => component x₂ d (η₂s (φ j) - η₂))
        (fun j => (mem_targetCarrier_iff.1 (mt₂.isRealization.rep_mem _ _
          (FloerOperatorBound.target_sub mt₂ (hη₂s (φ j)) hη₂))).2.2 d)
        (fun j => (targetNorm_component mt₂.choice _ d).trans (hφ j).2.1)
    · exact (Seminorm.alongSeminorm x₃ mt₃.choice (x₃.raw.k - 1)).2.2.2
        (fun j => component x₃ d (F₁ (φ j) - ζ₃))
        (fun j => (mem_targetCarrier_iff.1 (mt₃.isRealization.rep_mem _ _
          (FloerOperatorBound.target_sub mt₃ (hL _ _ _ _ (hη₁s (φ j)) (hη₂s (φ j))).1 hζ₃))).2.2 d)
        (fun j => (targetNorm_component mt₃.choice _ d).trans (hφ j).2.2.1)
    · exact (Seminorm.alongSeminorm xq mtq.choice (xq.raw.k - 1)).2.2.2
        (fun j => component xq d (F₂ (φ j) - ζq))
        (fun j => (mem_targetCarrier_iff.1 (mtq.isRealization.rep_mem _ _
          (FloerOperatorBound.target_sub mtq (hL _ _ _ _ (hη₁s (φ j)) (hη₂s (φ j))).2 hζq))).2.2 d)
        (fun j => (targetNorm_component mtq.choice _ d).trans (hφ j).2.2.2)
  have hclm_eq : ∀ (A B : PlaneCoord →L[ℝ] x₃.raw.target.E),
      (∀ d : Fin 2, A (planeDir d) = B (planeDir d)) → A = B := by
    intro A B h
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [hv, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      h 0, h 1]
  have hae1 : AEEqOnPlane (fun y => a₁ (y 1) • η₁ y + b₁ (y 1) • η₂ y) ζ₃ := by
    filter_upwards [(hcomp_ae 0).1, (hcomp_ae 0).2.1, (hcomp_ae 0).2.2.1,
      (hcomp_ae 1).1, (hcomp_ae 1).2.1, (hcomp_ae 1).2.2.1] with y h10 h20 h30 h11 h21 h31
    refine hclm_eq _ _ fun d => ?_
    have hstep : ∀ (h1 : Tendsto (fun j => (η₁s (φ j) y - η₁ y) (planeDir d)) atTop (𝓝 0))
        (h2 : Tendsto (fun j => (η₂s (φ j) y - η₂ y) (planeDir d)) atTop (𝓝 0))
        (h3 : Tendsto (fun j => (F₁ (φ j) y - ζ₃ y) (planeDir d)) atTop (𝓝 0)),
        (a₁ (y 1) • η₁ y + b₁ (y 1) • η₂ y) (planeDir d) = ζ₃ y (planeDir d) := by
      intro h1 h2 h3
      have ht1 : Tendsto (fun j => η₁s (φ j) y (planeDir d)) atTop (𝓝 (η₁ y (planeDir d))) :=
        tendsto_of_sub_zero h1
      have ht2 : Tendsto (fun j => η₂s (φ j) y (planeDir d)) atTop (𝓝 (η₂ y (planeDir d))) :=
        tendsto_of_sub_zero h2
      have ht3 : Tendsto (fun j => F₁ (φ j) y (planeDir d)) atTop (𝓝 (ζ₃ y (planeDir d))) :=
        tendsto_of_sub_zero h3
      have hlim : Tendsto (fun j => F₁ (φ j) y (planeDir d)) atTop
          (𝓝 ((a₁ (y 1) • η₁ y + b₁ (y 1) • η₂ y) (planeDir d))) :=
        (ht1.const_smul (a₁ (y 1))).add (ht2.const_smul (b₁ (y 1)))
      exact tendsto_eq_of_norm hlim ht3
    fin_cases d
    · exact hstep h10 h20 h30
    · exact hstep h11 h21 h31
  have hae2 : AEEqOnPlane (fun y => a₂ (y 1) • η₁ y + b₂ (y 1) • η₂ y) ζq := by
    filter_upwards [(hcomp_ae 0).1, (hcomp_ae 0).2.1, (hcomp_ae 0).2.2.2,
      (hcomp_ae 1).1, (hcomp_ae 1).2.1, (hcomp_ae 1).2.2.2] with y h10 h20 h30 h11 h21 h31
    refine hclm_eq _ _ fun d => ?_
    have hstep : ∀ (h1 : Tendsto (fun j => (η₁s (φ j) y - η₁ y) (planeDir d)) atTop (𝓝 0))
        (h2 : Tendsto (fun j => (η₂s (φ j) y - η₂ y) (planeDir d)) atTop (𝓝 0))
        (h3 : Tendsto (fun j => (F₂ (φ j) y - ζq y) (planeDir d)) atTop (𝓝 0)),
        (a₂ (y 1) • η₁ y + b₂ (y 1) • η₂ y) (planeDir d) = ζq y (planeDir d) := by
      intro h1 h2 h3
      have ht1 : Tendsto (fun j => η₁s (φ j) y (planeDir d)) atTop (𝓝 (η₁ y (planeDir d))) :=
        tendsto_of_sub_zero h1
      have ht2 : Tendsto (fun j => η₂s (φ j) y (planeDir d)) atTop (𝓝 (η₂ y (planeDir d))) :=
        tendsto_of_sub_zero h2
      have ht3 : Tendsto (fun j => F₂ (φ j) y (planeDir d)) atTop (𝓝 (ζq y (planeDir d))) :=
        tendsto_of_sub_zero h3
      have hlim : Tendsto (fun j => F₂ (φ j) y (planeDir d)) atTop
          (𝓝 ((a₂ (y 1) • η₁ y + b₂ (y 1) • η₂ y) (planeDir d))) :=
        (ht1.const_smul (a₂ (y 1))).add (ht2.const_smul (b₂ (y 1)))
      exact tendsto_eq_of_norm hlim ht3
    fin_cases d
    · exact hstep h10 h20 h30
    · exact hstep h11 h21 h31
  have hLv := hL v.1 v.2 η₁ η₂ hη₁ hη₂
  refine Prod.ext ?_ ?_
  · exact mt₃.isRealization.unique _ _ _ hζ₃
      (mt₃.ae_rep _ _ _ hLv.1 hae1 (mt₃.isRealization.rep_mem _ _ hζ₃))
  · exact mtq.isRealization.unique _ _ _ hζq
      (mtq.ae_rep _ _ _ hLv.2 hae2 (mtq.isRealization.rep_mem _ _ hζq))

/-- Build the source `SO(2)` rotation equivalence `Φ : W₁ × W₂ ≃L[ℝ] W₃ × Wq` from carrier
preservation of `rotFwd` and `rotInv`. -/
theorem exists_sourceRotEquiv
    {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ p₃ q₃ pq qq : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ}
    {u₁ : FloerCylinderMap T p₁ q₁} {hu₁ : u₁.weighted k δ}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ}
    {u₂ : FloerCylinderMap T p₂ q₂} {hu₂ : u₂.weighted k δ}
    {P₃ : FloerCylinderPath T p₃ q₃} {hP₃ : P₃.admissible k δ}
    {u₃ : FloerCylinderMap T p₃ q₃} {hu₃ : u₃.weighted k δ}
    {Pq : FloerCylinderPath T pq qq} {hPq : Pq.admissible k δ}
    {uq : FloerCylinderMap T pq qq} {huq : uq.weighted k δ}
    {W₁ W₂ W₃ Wq : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [CompleteSpace W₃]
    [NormedAddCommGroup Wq] [NormedSpace ℝ Wq] [CompleteSpace Wq]
    (ms₁ : FloerSourceModel ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩ W₁)
    (ms₂ : FloerSourceModel ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩ W₂)
    (ms₃ : FloerSourceModel ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩ W₃)
    (msq : FloerSourceModel ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩ Wq)
    (hfwd : ∀ {ξ₁ ξ₂ : PlaneCoord → T.E},
      ξ₁ ∈ ms₁.choice.sourceCarrier → ξ₂ ∈ ms₂.choice.sourceCarrier →
      rotFwd₁ ξ₁ ξ₂ ∈ ms₃.choice.sourceCarrier ∧ rotFwd₂ ξ₁ ξ₂ ∈ msq.choice.sourceCarrier)
    (hinv : ∀ {ξ₃ ξq : PlaneCoord → T.E},
      ξ₃ ∈ ms₃.choice.sourceCarrier → ξq ∈ msq.choice.sourceCarrier →
      rotInv₁ ξ₃ ξq ∈ ms₁.choice.sourceCarrier ∧ rotInv₂ ξ₃ ξq ∈ ms₂.choice.sourceCarrier) :
    ∃ Φ : (W₁ × W₂) ≃L[ℝ] (W₃ × Wq),
      (∀ w₁ w₂ (ξ₁ ξ₂ : PlaneCoord → T.E), ms₁.rel w₁ ξ₁ → ms₂.rel w₂ ξ₂ →
        ms₃.rel (Φ (w₁, w₂)).1 (rotFwd₁ ξ₁ ξ₂) ∧ msq.rel (Φ (w₁, w₂)).2 (rotFwd₂ ξ₁ ξ₂)) ∧
      (∀ w₃ wq (ξ₃ ξq : PlaneCoord → T.E), ms₃.rel w₃ ξ₃ → msq.rel wq ξq →
        ms₁.rel (Φ.symm (w₃, wq)).1 (rotInv₁ ξ₃ ξq) ∧ ms₂.rel (Φ.symm (w₃, wq)).2 (rotInv₂ ξ₃ ξq)) := by
  have hΦ_ex : ∀ p : W₁ × W₂, ∃ q' : W₃ × Wq,
      ∀ ξ₁ ξ₂, ms₁.rel p.1 ξ₁ → ms₂.rel p.2 ξ₂ →
        ms₃.rel q'.1 (rotFwd₁ ξ₁ ξ₂) ∧ msq.rel q'.2 (rotFwd₂ ξ₁ ξ₂) := by
    intro ⟨w₁, w₂⟩
    obtain ⟨ξ₁₀, hξ₁₀⟩ := ms₁.isRealization.exists_rep w₁
    obtain ⟨ξ₂₀, hξ₂₀⟩ := ms₂.isRealization.exists_rep w₂
    have hm := hfwd (ms₁.isRealization.rep_mem _ _ hξ₁₀) (ms₂.isRealization.rep_mem _ _ hξ₂₀)
    obtain ⟨w₃, hw₃⟩ := ms₃.isRealization.surj _ hm.1
    obtain ⟨wq, hwq⟩ := msq.isRealization.surj _ hm.2
    refine ⟨(w₃, wq), fun ξ₁ ξ₂ h1 h2 => ?_⟩
    have hae1 := FloerOperatorBound.source_rep_ae ms₁ hξ₁₀ h1
    have hae2 := FloerOperatorBound.source_rep_ae ms₂ hξ₂₀ h2
    have hm' := hfwd (ms₁.isRealization.rep_mem _ _ h1) (ms₂.isRealization.rep_mem _ _ h2)
    refine ⟨ms₃.ae_rep _ _ _ hw₃ ?_ hm'.1, msq.ae_rep _ _ _ hwq ?_ hm'.2⟩
    · filter_upwards [hae1, hae2] with y e1 e2; simp [rotFwd₁, e1, e2]
    · filter_upwards [hae1, hae2] with y e1 e2; simp [rotFwd₂, e1, e2]
  choose Φ_fun hΦ_fun using hΦ_ex
  have hΦ_inv_ex : ∀ q' : W₃ × Wq, ∃ p : W₁ × W₂,
      ∀ ξ₃ ξq, ms₃.rel q'.1 ξ₃ → msq.rel q'.2 ξq →
        ms₁.rel p.1 (rotInv₁ ξ₃ ξq) ∧ ms₂.rel p.2 (rotInv₂ ξ₃ ξq) := by
    intro ⟨w₃, wq⟩
    obtain ⟨ξ₃₀, hξ₃₀⟩ := ms₃.isRealization.exists_rep w₃
    obtain ⟨ξq₀, hξq₀⟩ := msq.isRealization.exists_rep wq
    have hm := hinv (ms₃.isRealization.rep_mem _ _ hξ₃₀) (msq.isRealization.rep_mem _ _ hξq₀)
    obtain ⟨w₁, hw₁⟩ := ms₁.isRealization.surj _ hm.1
    obtain ⟨w₂, hw₂⟩ := ms₂.isRealization.surj _ hm.2
    refine ⟨(w₁, w₂), fun ξ₃ ξq h3 hq => ?_⟩
    have hae3 := FloerOperatorBound.source_rep_ae ms₃ hξ₃₀ h3
    have haeq := FloerOperatorBound.source_rep_ae msq hξq₀ hq
    have hm' := hinv (ms₃.isRealization.rep_mem _ _ h3) (msq.isRealization.rep_mem _ _ hq)
    refine ⟨ms₁.ae_rep _ _ _ hw₁ ?_ hm'.1, ms₂.ae_rep _ _ _ hw₂ ?_ hm'.2⟩
    · filter_upwards [hae3, haeq] with y e3 eq; simp [rotInv₁, e3, eq]
    · filter_upwards [hae3, haeq] with y e3 eq; simp [rotInv₂, e3, eq]
  choose Φ_inv_fun hΦ_inv_fun using hΦ_inv_ex
  let Φ_lin : (W₁ × W₂) →ₗ[ℝ] (W₃ × Wq) :=
    { toFun := Φ_fun
      map_add' := fun u v => by
        obtain ⟨ξ₁, hξ₁⟩ := ms₁.isRealization.exists_rep u.1
        obtain ⟨ξ₂, hξ₂⟩ := ms₂.isRealization.exists_rep u.2
        obtain ⟨ζ₁, hζ₁⟩ := ms₁.isRealization.exists_rep v.1
        obtain ⟨ζ₂, hζ₂⟩ := ms₂.isRealization.exists_rep v.2
        have hu := hΦ_fun u ξ₁ ξ₂ hξ₁ hξ₂
        have hv := hΦ_fun v ζ₁ ζ₂ hζ₁ hζ₂
        have huv := hΦ_fun (u + v) (ξ₁ + ζ₁) (ξ₂ + ζ₂)
          (ms₁.isRealization.rel_add _ _ _ _ hξ₁ hζ₁)
          (ms₂.isRealization.rel_add _ _ _ _ hξ₂ hζ₂)
        have ha1 : rotFwd₁ (ξ₁ + ζ₁) (ξ₂ + ζ₂) = rotFwd₁ ξ₁ ξ₂ + rotFwd₁ ζ₁ ζ₂ := by
          funext y; simp only [rotFwd₁, Pi.add_apply, smul_add]; abel
        have ha2 : rotFwd₂ (ξ₁ + ζ₁) (ξ₂ + ζ₂) = rotFwd₂ ξ₁ ξ₂ + rotFwd₂ ζ₁ ζ₂ := by
          funext y; simp only [rotFwd₂, Pi.add_apply, smul_add]; abel
        refine Prod.ext
          (ms₃.isRealization.unique _ _ _ (ha1 ▸ huv.1) (ms₃.isRealization.rel_add _ _ _ _ hu.1 hv.1))
          (msq.isRealization.unique _ _ _ (ha2 ▸ huv.2) (msq.isRealization.rel_add _ _ _ _ hu.2 hv.2))
      map_smul' := fun c u => by
        obtain ⟨ξ₁, hξ₁⟩ := ms₁.isRealization.exists_rep u.1
        obtain ⟨ξ₂, hξ₂⟩ := ms₂.isRealization.exists_rep u.2
        have hu := hΦ_fun u ξ₁ ξ₂ hξ₁ hξ₂
        have hcu := hΦ_fun (c • u) (c • ξ₁) (c • ξ₂)
          (ms₁.isRealization.rel_smul c _ _ hξ₁) (ms₂.isRealization.rel_smul c _ _ hξ₂)
        have hs1 : rotFwd₁ (c • ξ₁) (c • ξ₂) = c • rotFwd₁ ξ₁ ξ₂ := by
          funext y; simp only [rotFwd₁, Pi.smul_apply, smul_add, smul_comm _ c]
        have hs2 : rotFwd₂ (c • ξ₁) (c • ξ₂) = c • rotFwd₂ ξ₁ ξ₂ := by
          funext y; simp only [rotFwd₂, Pi.smul_apply, smul_add, smul_comm _ c]
        refine Prod.ext
          (ms₃.isRealization.unique _ _ _ (hs1 ▸ hcu.1) (ms₃.isRealization.rel_smul c _ _ hu.1))
          (msq.isRealization.unique _ _ _ (hs2 ▸ hcu.2) (msq.isRealization.rel_smul c _ _ hu.2)) }
  let Φ_inv_lin : (W₃ × Wq) →ₗ[ℝ] (W₁ × W₂) :=
    { toFun := Φ_inv_fun
      map_add' := fun u v => by
        obtain ⟨ξ₃, hξ₃⟩ := ms₃.isRealization.exists_rep u.1
        obtain ⟨ξq, hξq⟩ := msq.isRealization.exists_rep u.2
        obtain ⟨ζ₃, hζ₃⟩ := ms₃.isRealization.exists_rep v.1
        obtain ⟨ζq, hζq⟩ := msq.isRealization.exists_rep v.2
        have hu := hΦ_inv_fun u ξ₃ ξq hξ₃ hξq
        have hv := hΦ_inv_fun v ζ₃ ζq hζ₃ hζq
        have huv := hΦ_inv_fun (u + v) (ξ₃ + ζ₃) (ξq + ζq)
          (ms₃.isRealization.rel_add _ _ _ _ hξ₃ hζ₃)
          (msq.isRealization.rel_add _ _ _ _ hξq hζq)
        have ha1 : rotInv₁ (ξ₃ + ζ₃) (ξq + ζq) = rotInv₁ ξ₃ ξq + rotInv₁ ζ₃ ζq := by
          funext y; simp only [rotInv₁, Pi.add_apply, smul_add]; abel
        have ha2 : rotInv₂ (ξ₃ + ζ₃) (ξq + ζq) = rotInv₂ ξ₃ ξq + rotInv₂ ζ₃ ζq := by
          funext y; simp only [rotInv₂, Pi.add_apply, smul_add]; abel
        refine Prod.ext
          (ms₁.isRealization.unique _ _ _ (ha1 ▸ huv.1) (ms₁.isRealization.rel_add _ _ _ _ hu.1 hv.1))
          (ms₂.isRealization.unique _ _ _ (ha2 ▸ huv.2) (ms₂.isRealization.rel_add _ _ _ _ hu.2 hv.2))
      map_smul' := fun c u => by
        obtain ⟨ξ₃, hξ₃⟩ := ms₃.isRealization.exists_rep u.1
        obtain ⟨ξq, hξq⟩ := msq.isRealization.exists_rep u.2
        have hu := hΦ_inv_fun u ξ₃ ξq hξ₃ hξq
        have hcu := hΦ_inv_fun (c • u) (c • ξ₃) (c • ξq)
          (ms₃.isRealization.rel_smul c _ _ hξ₃) (msq.isRealization.rel_smul c _ _ hξq)
        have hs1 : rotInv₁ (c • ξ₃) (c • ξq) = c • rotInv₁ ξ₃ ξq := by
          funext y; simp only [rotInv₁, Pi.smul_apply, smul_add, smul_comm _ c]
        have hs2 : rotInv₂ (c • ξ₃) (c • ξq) = c • rotInv₂ ξ₃ ξq := by
          funext y; simp only [rotInv₂, Pi.smul_apply, smul_add, smul_comm _ c]
        refine Prod.ext
          (ms₁.isRealization.unique _ _ _ (hs1 ▸ hcu.1) (ms₁.isRealization.rel_smul c _ _ hu.1))
          (ms₂.isRealization.unique _ _ _ (hs2 ▸ hcu.2) (ms₂.isRealization.rel_smul c _ _ hu.2)) }
  have hΦ_li : Φ_inv_lin.comp Φ_lin = LinearMap.id := by
    refine LinearMap.ext fun ⟨w₁, w₂⟩ => Prod.ext ?_ ?_
    · obtain ⟨ξ₁, hξ₁⟩ := ms₁.isRealization.exists_rep w₁
      obtain ⟨ξ₂, hξ₂⟩ := ms₂.isRealization.exists_rep w₂
      have hf := hΦ_fun (w₁, w₂) ξ₁ ξ₂ hξ₁ hξ₂
      have hi := (hΦ_inv_fun (Φ_fun (w₁, w₂)) _ _ hf.1 hf.2).1
      rw [rotInv₁_rotFwd] at hi
      exact ms₁.isRealization.unique _ _ _ hi hξ₁
    · obtain ⟨ξ₁, hξ₁⟩ := ms₁.isRealization.exists_rep w₁
      obtain ⟨ξ₂, hξ₂⟩ := ms₂.isRealization.exists_rep w₂
      have hf := hΦ_fun (w₁, w₂) ξ₁ ξ₂ hξ₁ hξ₂
      have hi := (hΦ_inv_fun (Φ_fun (w₁, w₂)) _ _ hf.1 hf.2).2
      rw [rotInv₂_rotFwd] at hi
      exact ms₂.isRealization.unique _ _ _ hi hξ₂
  have hΦ_ri : Φ_lin.comp Φ_inv_lin = LinearMap.id := by
    refine LinearMap.ext fun ⟨w₃, wq⟩ => Prod.ext ?_ ?_
    · obtain ⟨ξ₃, hξ₃⟩ := ms₃.isRealization.exists_rep w₃
      obtain ⟨ξq, hξq⟩ := msq.isRealization.exists_rep wq
      have hi := hΦ_inv_fun (w₃, wq) ξ₃ ξq hξ₃ hξq
      have hf := (hΦ_fun (Φ_inv_fun (w₃, wq)) _ _ hi.1 hi.2).1
      rw [rotFwd₁_rotInv] at hf
      exact ms₃.isRealization.unique _ _ _ hf hξ₃
    · obtain ⟨ξ₃, hξ₃⟩ := ms₃.isRealization.exists_rep w₃
      obtain ⟨ξq, hξq⟩ := msq.isRealization.exists_rep wq
      have hi := hΦ_inv_fun (w₃, wq) ξ₃ ξq hξ₃ hξq
      have hf := (hΦ_fun (Φ_inv_fun (w₃, wq)) _ _ hi.1 hi.2).2
      rw [rotFwd₂_rotInv] at hf
      exact msq.isRealization.unique _ _ _ hf hξq
  refine ⟨
    { toLinearEquiv := LinearEquiv.ofLinear Φ_lin Φ_inv_lin hΦ_ri hΦ_li
      continuous_toFun := source_blend_continuous ms₁ ms₂ ms₃ msq
        rotC rotS (fun s => -rotS s) rotC Φ_lin (fun w₁ w₂ ξ₁ ξ₂ h1 h2 => hΦ_fun (w₁, w₂) ξ₁ ξ₂ h1 h2)
      continuous_invFun := source_blend_continuous ms₃ msq ms₁ ms₂
        rotC (fun s => -rotS s) rotS rotC Φ_inv_lin (fun w₃ wq ξ₃ ξq h3 hq => hΦ_inv_fun (w₃, wq) ξ₃ ξq h3 hq) },
    fun w₁ w₂ ξ₁ ξ₂ h1 h2 => hΦ_fun (w₁, w₂) ξ₁ ξ₂ h1 h2,
    fun w₃ wq ξ₃ ξq h3 hq => hΦ_inv_fun (w₃, wq) ξ₃ ξq h3 hq⟩

/-- Abstract linear realization of a pointwise 2×2 scalar combination `(a₁ f₁ + b₁ f₂, a₂ f₁ + b₂ f₂)`
between two pairs of class-realized function spaces on `PlaneCoord`. -/
private theorem exists_blendLin
    {E : Type} [AddCommGroup E] [Module ℝ E]
    {Y₁ Y₂ Y₃ Yq : Type}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    [NormedAddCommGroup Yq] [NormedSpace ℝ Yq]
    {rel₁ : Y₁ → (PlaneCoord → E) → Prop} {C₁ : Set (PlaneCoord → E)} {N₁ : (PlaneCoord → E) → ℝ}
    {rel₂ : Y₂ → (PlaneCoord → E) → Prop} {C₂ : Set (PlaneCoord → E)} {N₂ : (PlaneCoord → E) → ℝ}
    {rel₃ : Y₃ → (PlaneCoord → E) → Prop} {C₃ : Set (PlaneCoord → E)} {N₃ : (PlaneCoord → E) → ℝ}
    {relq : Yq → (PlaneCoord → E) → Prop} {Cq : Set (PlaneCoord → E)} {Nq : (PlaneCoord → E) → ℝ}
    (r₁ : IsClassRealization Y₁ rel₁ C₁ N₁)
    (r₂ : IsClassRealization Y₂ rel₂ C₂ N₂)
    (r₃ : IsClassRealization Y₃ rel₃ C₃ N₃)
    (rq : IsClassRealization Yq relq Cq Nq)
    (hae₁ : ∀ {y f g}, rel₁ y f → rel₁ y g → f =ᵐ[volume] g)
    (hae₂ : ∀ {y f g}, rel₂ y f → rel₂ y g → f =ᵐ[volume] g)
    (haer₃ : ∀ y f g, rel₃ y f → AEEqOnPlane f g → g ∈ C₃ → rel₃ y g)
    (haerq : ∀ y f g, relq y f → AEEqOnPlane f g → g ∈ Cq → relq y g)
    (a₁ b₁ a₂ b₂ : ℝ → ℝ)
    (hmem : ∀ {f₁ f₂ : PlaneCoord → E}, f₁ ∈ C₁ → f₂ ∈ C₂ →
      (fun y => a₁ (y 1) • f₁ y + b₁ (y 1) • f₂ y) ∈ C₃ ∧
      (fun y => a₂ (y 1) • f₁ y + b₂ (y 1) • f₂ y) ∈ Cq) :
    ∃ L : (Y₁ × Y₂) →ₗ[ℝ] (Y₃ × Yq),
      ∀ y₁ y₂ (f₁ f₂ : PlaneCoord → E), rel₁ y₁ f₁ → rel₂ y₂ f₂ →
        rel₃ (L (y₁, y₂)).1 (fun y => a₁ (y 1) • f₁ y + b₁ (y 1) • f₂ y) ∧
        relq (L (y₁, y₂)).2 (fun y => a₂ (y 1) • f₁ y + b₂ (y 1) • f₂ y) := by
  have hex : ∀ p : Y₁ × Y₂, ∃ q' : Y₃ × Yq,
      ∀ f₁ f₂, rel₁ p.1 f₁ → rel₂ p.2 f₂ →
        rel₃ q'.1 (fun y => a₁ (y 1) • f₁ y + b₁ (y 1) • f₂ y) ∧
        relq q'.2 (fun y => a₂ (y 1) • f₁ y + b₂ (y 1) • f₂ y) := by
    intro ⟨y₁, y₂⟩
    obtain ⟨f₁₀, hf₁₀⟩ := r₁.exists_rep y₁
    obtain ⟨f₂₀, hf₂₀⟩ := r₂.exists_rep y₂
    have hm := hmem (r₁.rep_mem _ _ hf₁₀) (r₂.rep_mem _ _ hf₂₀)
    obtain ⟨y₃, hy₃⟩ := r₃.surj _ hm.1
    obtain ⟨yq, hyq⟩ := rq.surj _ hm.2
    refine ⟨(y₃, yq), fun f₁ f₂ h1 h2 => ?_⟩
    have e1 := hae₁ hf₁₀ h1
    have e2 := hae₂ hf₂₀ h2
    have hm' := hmem (r₁.rep_mem _ _ h1) (r₂.rep_mem _ _ h2)
    refine ⟨haer₃ _ _ _ hy₃ ?_ hm'.1, haerq _ _ _ hyq ?_ hm'.2⟩
    · filter_upwards [e1, e2] with y h1y h2y; rw [h1y, h2y]
    · filter_upwards [e1, e2] with y h1y h2y; rw [h1y, h2y]
  choose F hF using hex
  refine ⟨
    { toFun := F
      map_add' := fun u v => by
        obtain ⟨f₁, hf₁⟩ := r₁.exists_rep u.1
        obtain ⟨f₂, hf₂⟩ := r₂.exists_rep u.2
        obtain ⟨g₁, hg₁⟩ := r₁.exists_rep v.1
        obtain ⟨g₂, hg₂⟩ := r₂.exists_rep v.2
        have hu := hF u f₁ f₂ hf₁ hf₂
        have hv := hF v g₁ g₂ hg₁ hg₂
        have huv := hF (u + v) (f₁ + g₁) (f₂ + g₂)
          (r₁.rel_add _ _ _ _ hf₁ hg₁) (r₂.rel_add _ _ _ _ hf₂ hg₂)
        have ha1 : (fun y => a₁ (y 1) • (f₁ + g₁) y + b₁ (y 1) • (f₂ + g₂) y) =
            (fun y => a₁ (y 1) • f₁ y + b₁ (y 1) • f₂ y) +
            (fun y => a₁ (y 1) • g₁ y + b₁ (y 1) • g₂ y) := by
          funext y; simp only [Pi.add_apply, smul_add]; abel
        have ha2 : (fun y => a₂ (y 1) • (f₁ + g₁) y + b₂ (y 1) • (f₂ + g₂) y) =
            (fun y => a₂ (y 1) • f₁ y + b₂ (y 1) • f₂ y) +
            (fun y => a₂ (y 1) • g₁ y + b₂ (y 1) • g₂ y) := by
          funext y; simp only [Pi.add_apply, smul_add]; abel
        refine Prod.ext
          (r₃.unique _ _ _ (ha1 ▸ huv.1) (r₃.rel_add _ _ _ _ hu.1 hv.1))
          (rq.unique _ _ _ (ha2 ▸ huv.2) (rq.rel_add _ _ _ _ hu.2 hv.2))
      map_smul' := fun c u => by
        obtain ⟨f₁, hf₁⟩ := r₁.exists_rep u.1
        obtain ⟨f₂, hf₂⟩ := r₂.exists_rep u.2
        have hu := hF u f₁ f₂ hf₁ hf₂
        have hcu := hF (c • u) (c • f₁) (c • f₂)
          (r₁.rel_smul c _ _ hf₁) (r₂.rel_smul c _ _ hf₂)
        have hs1 : (fun y => a₁ (y 1) • (c • f₁) y + b₁ (y 1) • (c • f₂) y) =
            c • (fun y => a₁ (y 1) • f₁ y + b₁ (y 1) • f₂ y) := by
          funext y; simp only [Pi.smul_apply, smul_add, smul_comm _ c]
        have hs2 : (fun y => a₂ (y 1) • (c • f₁) y + b₂ (y 1) • (c • f₂) y) =
            c • (fun y => a₂ (y 1) • f₁ y + b₂ (y 1) • f₂ y) := by
          funext y; simp only [Pi.smul_apply, smul_add, smul_comm _ c]
        refine Prod.ext
          (r₃.unique _ _ _ (hs1 ▸ hcu.1) (r₃.rel_smul c _ _ hu.1))
          (rq.unique _ _ _ (hs2 ▸ hcu.2) (rq.rel_smul c _ _ hu.2)) },
    fun y₁ y₂ f₁ f₂ h1 h2 => hF (y₁, y₂) f₁ f₂ h1 h2⟩

/-- Abstract `SO(2)` rotation linear equivalence on any class-realized function spaces. -/
private theorem exists_rotLinEquiv
    {E : Type} [AddCommGroup E] [Module ℝ E]
    {Y₁ Y₂ Y₃ Yq : Type}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    [NormedAddCommGroup Yq] [NormedSpace ℝ Yq]
    {rel₁ : Y₁ → (PlaneCoord → E) → Prop} {C₁ : Set (PlaneCoord → E)} {N₁ : (PlaneCoord → E) → ℝ}
    {rel₂ : Y₂ → (PlaneCoord → E) → Prop} {C₂ : Set (PlaneCoord → E)} {N₂ : (PlaneCoord → E) → ℝ}
    {rel₃ : Y₃ → (PlaneCoord → E) → Prop} {C₃ : Set (PlaneCoord → E)} {N₃ : (PlaneCoord → E) → ℝ}
    {relq : Yq → (PlaneCoord → E) → Prop} {Cq : Set (PlaneCoord → E)} {Nq : (PlaneCoord → E) → ℝ}
    (r₁ : IsClassRealization Y₁ rel₁ C₁ N₁)
    (r₂ : IsClassRealization Y₂ rel₂ C₂ N₂)
    (r₃ : IsClassRealization Y₃ rel₃ C₃ N₃)
    (rq : IsClassRealization Yq relq Cq Nq)
    (hae₁ : ∀ {y f g}, rel₁ y f → rel₁ y g → f =ᵐ[volume] g)
    (hae₂ : ∀ {y f g}, rel₂ y f → rel₂ y g → f =ᵐ[volume] g)
    (hae₃ : ∀ {y f g}, rel₃ y f → rel₃ y g → f =ᵐ[volume] g)
    (haeq : ∀ {y f g}, relq y f → relq y g → f =ᵐ[volume] g)
    (haer₁ : ∀ y f g, rel₁ y f → AEEqOnPlane f g → g ∈ C₁ → rel₁ y g)
    (haer₂ : ∀ y f g, rel₂ y f → AEEqOnPlane f g → g ∈ C₂ → rel₂ y g)
    (haer₃ : ∀ y f g, rel₃ y f → AEEqOnPlane f g → g ∈ C₃ → rel₃ y g)
    (haerq : ∀ y f g, relq y f → AEEqOnPlane f g → g ∈ Cq → relq y g)
    (hfwd : ∀ {f₁ f₂ : PlaneCoord → E}, f₁ ∈ C₁ → f₂ ∈ C₂ →
      rotFwd₁ f₁ f₂ ∈ C₃ ∧ rotFwd₂ f₁ f₂ ∈ Cq)
    (hinv : ∀ {f₃ fq : PlaneCoord → E}, f₃ ∈ C₃ → fq ∈ Cq →
      rotInv₁ f₃ fq ∈ C₁ ∧ rotInv₂ f₃ fq ∈ C₂) :
    ∃ e : (Y₁ × Y₂) ≃ₗ[ℝ] (Y₃ × Yq),
      (∀ y₁ y₂ (f₁ f₂ : PlaneCoord → E), rel₁ y₁ f₁ → rel₂ y₂ f₂ →
        rel₃ (e (y₁, y₂)).1 (rotFwd₁ f₁ f₂) ∧ relq (e (y₁, y₂)).2 (rotFwd₂ f₁ f₂)) ∧
      (∀ y₃ yq (f₃ fq : PlaneCoord → E), rel₃ y₃ f₃ → relq yq fq →
        rel₁ (e.symm (y₃, yq)).1 (rotInv₁ f₃ fq) ∧ rel₂ (e.symm (y₃, yq)).2 (rotInv₂ f₃ fq)) := by
  obtain ⟨L, hL⟩ := exists_blendLin r₁ r₂ r₃ rq hae₁ hae₂ haer₃ haerq
    rotC rotS (fun s => -rotS s) rotC hfwd
  obtain ⟨Linv, hLinv⟩ := exists_blendLin r₃ rq r₁ r₂ hae₃ haeq haer₁ haer₂
    rotC (fun s => -rotS s) rotS rotC hinv
  have hli : Linv.comp L = LinearMap.id := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · obtain ⟨f₁, hf₁⟩ := r₁.exists_rep p.1
      obtain ⟨f₂, hf₂⟩ := r₂.exists_rep p.2
      have hf := hL p.1 p.2 f₁ f₂ hf₁ hf₂
      have hi := (hLinv (L p).1 (L p).2 _ _ hf.1 hf.2).1
      exact r₁.unique _ _ _ (rotInv₁_rotFwd f₁ f₂ ▸ hi) hf₁
    · obtain ⟨f₁, hf₁⟩ := r₁.exists_rep p.1
      obtain ⟨f₂, hf₂⟩ := r₂.exists_rep p.2
      have hf := hL p.1 p.2 f₁ f₂ hf₁ hf₂
      have hi := (hLinv (L p).1 (L p).2 _ _ hf.1 hf.2).2
      exact r₂.unique _ _ _ (rotInv₂_rotFwd f₁ f₂ ▸ hi) hf₂
  have hri : L.comp Linv = LinearMap.id := by
    refine LinearMap.ext fun q' => Prod.ext ?_ ?_
    · obtain ⟨f₃, hf₃⟩ := r₃.exists_rep q'.1
      obtain ⟨fq, hfq⟩ := rq.exists_rep q'.2
      have hi := hLinv q'.1 q'.2 f₃ fq hf₃ hfq
      have hf := (hL (Linv q').1 (Linv q').2 _ _ hi.1 hi.2).1
      exact r₃.unique _ _ _ (rotFwd₁_rotInv f₃ fq ▸ hf) hf₃
    · obtain ⟨f₃, hf₃⟩ := r₃.exists_rep q'.1
      obtain ⟨fq, hfq⟩ := rq.exists_rep q'.2
      have hi := hLinv q'.1 q'.2 f₃ fq hf₃ hfq
      have hf := (hL (Linv q').1 (Linv q').2 _ _ hi.1 hi.2).2
      exact rq.unique _ _ _ (rotFwd₂_rotInv f₃ fq ▸ hf) hfq
  exact ⟨LinearEquiv.ofLinear L Linv hri hli, hL, hLinv⟩

/-- Build the target `SO(2)` rotation equivalence `Ψ : Y₁ × Y₂ ≃L[ℝ] Y₃ × Yq` from carrier
preservation of `rotFwd` and `rotInv`. -/
theorem exists_targetRotEquiv
    {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ p₃ q₃ pq qq : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ}
    {u₁ : FloerCylinderMap T p₁ q₁} {hu₁ : u₁.weighted k δ}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ}
    {u₂ : FloerCylinderMap T p₂ q₂} {hu₂ : u₂.weighted k δ}
    {P₃ : FloerCylinderPath T p₃ q₃} {hP₃ : P₃.admissible k δ}
    {u₃ : FloerCylinderMap T p₃ q₃} {hu₃ : u₃.weighted k δ}
    {Pq : FloerCylinderPath T pq qq} {hPq : Pq.admissible k δ}
    {uq : FloerCylinderMap T pq qq} {huq : uq.weighted k δ}
    {Y₁ Y₂ Y₃ Yq : Type}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [CompleteSpace Y₃]
    [NormedAddCommGroup Yq] [NormedSpace ℝ Yq] [CompleteSpace Yq]
    (mt₁ : FloerTargetModel ⟨⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩, hu₁⟩ Y₁)
    (mt₂ : FloerTargetModel ⟨⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩, hu₂⟩ Y₂)
    (mt₃ : FloerTargetModel ⟨⟨T, p₃, q₃, P₃, u₃, k, δ, hP₃⟩, hu₃⟩ Y₃)
    (mtq : FloerTargetModel ⟨⟨T, pq, qq, Pq, uq, k, δ, hPq⟩, huq⟩ Yq)
    (hfwd : ∀ {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)},
      η₁ ∈ mt₁.choice.targetCarrier → η₂ ∈ mt₂.choice.targetCarrier →
      rotFwd₁ η₁ η₂ ∈ mt₃.choice.targetCarrier ∧ rotFwd₂ η₁ η₂ ∈ mtq.choice.targetCarrier)
    (hinv : ∀ {η₃ ηq : PlaneCoord → (PlaneCoord →L[ℝ] T.E)},
      η₃ ∈ mt₃.choice.targetCarrier → ηq ∈ mtq.choice.targetCarrier →
      rotInv₁ η₃ ηq ∈ mt₁.choice.targetCarrier ∧ rotInv₂ η₃ ηq ∈ mt₂.choice.targetCarrier) :
    ∃ Ψ : (Y₁ × Y₂) ≃L[ℝ] (Y₃ × Yq),
      (∀ y₁ y₂ (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), mt₁.rel y₁ η₁ → mt₂.rel y₂ η₂ →
        mt₃.rel (Ψ (y₁, y₂)).1 (rotFwd₁ η₁ η₂) ∧ mtq.rel (Ψ (y₁, y₂)).2 (rotFwd₂ η₁ η₂)) ∧
      (∀ y₃ yq (η₃ ηq : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), mt₃.rel y₃ η₃ → mtq.rel yq ηq →
        mt₁.rel (Ψ.symm (y₃, yq)).1 (rotInv₁ η₃ ηq) ∧ mt₂.rel (Ψ.symm (y₃, yq)).2 (rotInv₂ η₃ ηq)) := by
  obtain ⟨e, he_fwd, he_inv⟩ := exists_rotLinEquiv (E := PlaneCoord →L[ℝ] T.E)
    mt₁.isRealization mt₂.isRealization mt₃.isRealization mtq.isRealization
    (FloerOperatorBound.target_rep_ae mt₁) (FloerOperatorBound.target_rep_ae mt₂)
    (FloerOperatorBound.target_rep_ae mt₃) (FloerOperatorBound.target_rep_ae mtq)
    mt₁.ae_rep mt₂.ae_rep mt₃.ae_rep mtq.ae_rep hfwd hinv
  refine ⟨
    { toLinearEquiv := e
      continuous_toFun := target_blend_continuous mt₁ mt₂ mt₃ mtq
        rotC rotS (fun s => -rotS s) rotC e.toLinearMap he_fwd
      continuous_invFun := target_blend_continuous mt₃ mtq mt₁ mt₂
        rotC (fun s => -rotS s) rotS rotC e.symm.toLinearMap he_inv },
    he_fwd, he_inv⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
