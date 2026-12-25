import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Regression for the nodal linear Cousin target

The earlier statement of `verify_pr_analysis_dm2_charts_node_univ_exist_solve_linear` related the
finitely many smooth product charts only through their mutual `r`-disk overlaps `Ov`, `KS`, `δw`
and through the vanishing condition `VF` at the marks.  It did not relate the charts to the two
branches of each node of the central fibre.  Consequently a product chart whose `r`-disk at `b`
meets no other chart's `r`-disk satisfies every overlap condition vacuously, and the local field
`1` on that chart together with `v = 0` refutes the old zero-kernel claim
(`old_kernel_claim_refuted`).  The corrected target requires the product charts to cover the whole
smooth locus of the central fibre and adds the branch fields; `covering_excludes_isolated_chart`
shows that the corrected covering hypothesis alone already rules the isolated-chart pattern out,
and `covering_forbids_isolated_chart` packages this as a direct contradiction.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Regression

variable {g n m δ : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- Overlap of the `r`-disks of charts `i` and `j` at `b`, written in chart `i`'s coordinate
(same formula as the `Ov` of the target). -/
def Ov (ψ : Fin m → ℂ → F.B → F.T) (b : F.B) (r : ℝ) : Fin m → Fin m → Set ℂ :=
  fun i j => {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i z b}

/-- Change of chart `i` → chart `j` at `b` (same formula as the `G` of the target). -/
def G (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (b : F.B) : Fin m → Fin m → ℂ → ℂ :=
  fun i j z => φ j (ψ i z b)

/-- Kodaira–Spencer cocycle of the base vector `v`, divided by the stretch of the chart change
(same formula as the `KS` of the target). -/
def KS (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (b : F.B) :
    Fin m → Fin m → BaseModel g n → ℂ → ℂ :=
  fun i j v z =>
    (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
      deriv (G φ ψ b i j) z

/-- Coboundary of the local fields `w`, in chart `i`'s coordinate (same formula as `δw`). -/
def δw (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (b : F.B) :
    (Fin m → ℂ → ℂ) → Fin m → Fin m → ℂ → ℂ :=
  fun w i j z => w j (G φ ψ b i j z) / deriv (G φ ψ b i j) z - w i z

/-- Local holomorphic fields vanishing at the marks (same formula as `VF`). -/
def VF (ψ : Fin m → ℂ → F.B → F.T) (V : Set F.B) (r : ℝ) : (Fin m → ℂ → ℂ) → Prop :=
  fun w =>
    (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
    (∀ i, (∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t) → w i 0 = 0)

/-- Smoothing directions `dτ v j` of the base vector `v` (same formula as the `dτ` of the target). -/
def dτ (τ : Fin δ → F.B → ℂ) (b : F.B) : BaseModel g n → Fin δ → ℂ :=
  fun v j => show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (τ j) b v

/-- **Old defect, isolated unmarked chart.**  If the `r`-disk of an unmarked chart `i₀` at `b` meets
no other chart's `r`-disk, then `v = 0` together with the field `1` on `i₀` and `0` elsewhere
satisfies `VF`, every old overlap equation and every smoothing-direction equation, yet is nonzero.
Hence the old zero-kernel conclusion was false under the old hypotheses. -/
theorem old_kernel_claim_refuted
    (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (V : Set F.B) (r : ℝ)
    (τ : Fin δ → F.B → ℂ) (i₀ : Fin m)
    (hr : 0 < r) (hr1 : r ≤ 1) (hbV : b ∈ V)
    (hchart : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V, φ i₀ (ψ i₀ z t) = z)
    (hiso : ∀ j, j ≠ i₀ → Ov ψ b r i₀ j = ∅)
    (hunm : ¬ ∃ k : Fin n, ∀ t ∈ V, ψ i₀ 0 t = F.F.mark k t) :
    ¬ ∀ (v : BaseModel g n) (w : Fin m → ℂ → ℂ),
      VF ψ V r w →
      (∀ i j, ∀ z ∈ Ov ψ b r i j, KS φ ψ b i j v z + δw φ ψ b w i j z = 0) →
      (∀ j, dτ τ b v j = 0) →
      v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0 := by
  intro H
  have hVF : VF ψ V r (fun i _ => if i = i₀ then (1 : ℂ) else 0) := by
    unfold VF
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i = i₀
      · have e : (fun i _ => if i = i₀ then (1 : ℂ) else 0) i = fun _ : ℂ => (1 : ℂ) := by
          funext z; simp [h]
        rw [e]
        exact differentiableOn_const (1 : ℂ)
      · have e : (fun i _ => if i = i₀ then (1 : ℂ) else 0) i = fun _ : ℂ => (0 : ℂ) := by
          funext z; simp [h]
        rw [e]
        exact differentiableOn_const (0 : ℂ)
    · by_cases h : i = i₀
      · subst h; exact absurd hi hunm
      · simp [h]
  have hov : ∀ i j, ∀ z ∈ Ov ψ b r i j,
      KS φ ψ b i j 0 z + δw φ ψ b (fun i _ => if i = i₀ then (1 : ℂ) else 0) i j z = 0 := by
    intro i j z hz
    have hKS : KS φ ψ b i j 0 z = 0 := by
      show (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b 0) /
        deriv (G φ ψ b i j) z = 0
      rw [map_zero, zero_div]
    rw [hKS, zero_add]
    by_cases hi : i = i₀
    · rw [hi] at hz ⊢
      by_cases hj : j = i₀
      · rw [hj] at hz ⊢
        simp only [Ov, mem_setOf_eq] at hz
        have hz1 : z ∈ Metric.ball (0 : ℂ) (1 : ℝ) := Metric.ball_subset_ball hr1 hz.1
        have hin : {y : ℂ | φ i₀ (ψ i₀ y b) = y} ∈ 𝓝 z :=
          (_root_.mem_nhds_iff).2 ⟨Metric.ball (0 : ℂ) 1, fun y hy => hchart y hy b hbV,
            Metric.isOpen_ball, hz1⟩
        have heq : (fun z => φ i₀ (ψ i₀ z b)) =ᶠ[𝓝 z] id := hin
        have hG : G φ ψ b i₀ i₀ = fun z => φ i₀ (ψ i₀ z b) := rfl
        have hd : deriv (G φ ψ b i₀ i₀) z = 1 := by
          rw [hG, Filter.EventuallyEq.deriv_eq heq]
          exact deriv_id z
        simp only [δw]
        rw [hd]
        simp
      · rw [hiso j hj] at hz
        exact absurd hz (fun h => h)
    · by_cases hj : j = i₀
      · rw [hj] at hz ⊢
        have hempty : z ∉ Ov ψ b r i i₀ := by
          intro hz'
          simp only [Ov, mem_setOf_eq] at hz'
          obtain ⟨hz1, z', hz2, heq⟩ := hz'
          have hmem : z' ∈ Ov ψ b r i₀ i := by
            show z' ∈ Metric.ball (0 : ℂ) r ∧ ∃ z'' ∈ Metric.ball (0 : ℂ) r, ψ i z'' b = ψ i₀ z' b
            exact ⟨hz2, z, hz1, heq.symm⟩
          rw [hiso i hi] at hmem
          exact hmem
        exact absurd hz hempty
      · simp only [δw]
        simp [hi, hj]
  have hdτ : ∀ j, dτ τ b 0 j = 0 := by
    intro j
    show (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (τ j) b) 0 = 0
    exact map_zero _
  obtain ⟨-, hw⟩ := H 0 (fun i _ => if i = i₀ then (1 : ℂ) else 0) hVF hov hdτ
  have h1 := hw i₀ 0 (Metric.mem_ball_self hr)
  simp at h1

/-- **Corrected covering hypothesis.**  If every smooth point of the central fibre lies in the
half-disk of some product chart, then a chart whose `r`-disk contains a smooth point outside its
own half-disk necessarily overlaps a *different* chart: the isolated-chart pattern of
`old_kernel_claim_refuted` cannot occur. -/
theorem covering_excludes_isolated_chart
    (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (V : Set F.B) (r : ℝ) (i₀ : Fin m)
    (hbV : b ∈ V) (hr1 : r ≤ 1) (hr2 : 1 / 2 ≤ r)
    (hchart : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V, φ i (ψ i z t) = z)
    (hcov : ∀ y : F.T, F.F.proj y = b →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) r) (hz₀' : z₀ ∉ Metric.ball (0 : ℂ) (1/2))
    (hsm : ψ i₀ z₀ b ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    (hproj : F.F.proj (ψ i₀ z₀ b) = b) :
    ∃ j, j ≠ i₀ ∧ z₀ ∈ Ov ψ b r i₀ j := by
  obtain ⟨j, z', hz', hj⟩ := hcov _ hproj hsm
  have hji : j ≠ i₀ := by
    intro h
    apply hz₀'
    have hz'1 : z' ∈ Metric.ball (0 : ℂ) (1 : ℝ) := Metric.ball_subset_ball (by norm_num) hz'
    have hz01 : z₀ ∈ Metric.ball (0 : ℂ) (1 : ℝ) := Metric.ball_subset_ball hr1 hz₀
    have e₁ : φ i₀ (ψ i₀ z' b) = z' := by
      rw [← h]; exact hchart j z' hz'1 b hbV
    have e₂ : φ i₀ (ψ i₀ z₀ b) = z₀ := hchart i₀ z₀ hz01 b hbV
    rw [h] at hj
    have hzz : z' = z₀ := by rw [← e₁, ← e₂, hj]
    rw [← hzz]; exact hz'
  refine ⟨j, hji, ?_⟩
  show z₀ ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i₀ z₀ b
  exact ⟨hz₀, z', Metric.ball_subset_ball hr2 hz', hj⟩

/-- Under the corrected covering hypothesis, a chart whose `r`-disk at `b` consists of smooth
points of the central fibre cannot be isolated: some *different* chart meets its `r`-disk. -/
theorem covering_forbids_isolated_chart
    (φ : Fin m → F.T → ℂ) (ψ : Fin m → ℂ → F.B → F.T) (V : Set F.B) (r : ℝ) (i₀ : Fin m)
    (hbV : b ∈ V) (hr2 : 1 / 2 < r) (hr1 : r ≤ 1)
    (hchart : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V, φ i (ψ i z t) = z)
    (hcov : ∀ y : F.T, F.F.proj y = b →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y)
    (hsm : ∀ z ∈ Metric.ball (0 : ℂ) r, F.F.proj (ψ i₀ z b) = b ∧
      ψ i₀ z b ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ¬ ∀ j, j ≠ i₀ → Ov ψ b r i₀ j = ∅ := by
  intro hiso
  have hz₀ : (((r + 1 / 2) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_abs, Complex.abs_ofReal,
      abs_of_nonneg (by linarith)]
    linarith
  have hz₀' : (((r + 1 / 2) / 2 : ℝ) : ℂ) ∉ Metric.ball (0 : ℂ) (1 / 2) := by
    intro h
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_abs, Complex.abs_ofReal,
      abs_of_nonneg (by linarith)] at h
    linarith
  obtain ⟨j, hji, hmem⟩ := covering_excludes_isolated_chart φ ψ V r i₀ hbV hr1 (by linarith) hchart
    hcov hz₀ hz₀' (hsm _ hz₀).2 (hsm _ hz₀).1
  rw [hiso j hji] at hmem
  exact hmem

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Regression

end
