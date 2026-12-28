import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceRef
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceDiff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceW

/-! The estimate of the difference of the two composite coefficients on one window, without any
reference to the weak equations. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 2000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (sob_smooth)
open scoped Manifold ContDiff Topology ENNReal

set_option maxRecDepth 8000 in
/-- **The estimate of the data on one window.** -/
theorem piece_res {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    {o : FloerEnd T} (A : FloerTube o) (aa b : T.M) {d m' : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ))
    (M0 : ℝ × (Fin A.n → ℝ) → (Fin m' → ℝ) →L[ℝ] T.E) (ΩM : Set (ℝ × (Fin A.n → ℝ)))
    (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (dd : Fin 2)
    (σ : PlaneCoord → ℝ) (hσ : ContDiff ℝ ∞ σ) (zt : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (K3 : Set (ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ))) (hK3 : IsCompact K3)
    (hK3W : ∀ w ∈ K3, packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, 0, 0, 0, 0, 0, 0] ∈
      WT g.transport x0.path a.path a.map a.small aa b e A ΩM)
    (R1 : ℝ≥0∞) (hR1 : R1 ≠ ⊤) (ε : ℝ) (hε : 0 < ε) {m : ℕ} (hm4 : 4 ≤ m) (hmk : m + 1 = k) :
    ∃ η : ℝ, 0 < η ∧ ∃ S : Finset (Set (FloerPair T p q)),
      (∀ t ∈ S, FloerBasic k δ (fun _ => Set.univ) 0 t ∧ (a.path, a.map) ∈ t) ∧
      ∀ (c : FloerStage T p q k δ R), (∀ t ∈ S, (c.path, c.map) ∈ t) →
      ∀ v0 v1 v : PlaneCoord → Fin A.n → ℝ,
        ContinuousOn v0 (ball zt r) → ContinuousOn v1 (ball zt r) → ContinuousOn v (ball zt r) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v0 y i)) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v1 y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v0 y i)) ≤ R1 →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v1 y i)) ≤ R1 →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i - v1 y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i)) ≤ ENNReal.ofReal η →
        (∀ y ∈ closure (ball zt (r/2)), (y 0, σ y, v0 y, v1 y) ∈ K3) →
      ∀ g0 : PlaneCoord → Fin m' → ℝ, ContinuousOn g0 (ball zt (r/4)) →
        (∀ i, IsChartSobolev (ball zt (r/4)) k 2 (fun y => g0 y i)) →
        (∀ i, IsChartSobolev (ball zt (r/8)) m 2 (fun y =>
          (phiD g.transport x0.path a.path a.map a.small aa b e A M0 dd c.path c.small c.map
              (dataB σ v0 v1 v) g0 (fun i y => fderiv ℝ g0 y (planeDir i)) y -
            phiD g.transport x0.path a.path a.map a.small aa b e A M0 dd a.path a.small a.map
              (dataB σ v0 v1 v1) g0 (fun i y => fderiv ℝ g0 y (planeDir i)) y) i)) ∧
        (∑ i, chartSobolevENorm (ball zt (r/8)) m 2 (fun y =>
          (phiD g.transport x0.path a.path a.map a.small aa b e A M0 dd c.path c.small c.map
              (dataB σ v0 v1 v) g0 (fun i y => fderiv ℝ g0 y (planeDir i)) y -
            phiD g.transport x0.path a.path a.map a.small aa b e A M0 dd a.path a.small a.map
              (dataB σ v0 v1 v1) g0 (fun i y => fderiv ℝ g0 y (planeDir i)) y) i)) ≤
          ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball zt (r/4)) k 2 (fun y => g0 y i) := by
  have hk4 : 4 ≤ k := by omega
  have hm3 : 3 ≤ m := by omega
  have hbd : Bornology.IsBounded (ball zt r) := isBounded_ball
  obtain ⟨KF0, hKF0, hKW, hfaKm⟩ := ref_compact hm4 hmk σ zt r hr K3 hK3
    (WT g.transport x0.path a.path a.map a.small aa b e A ΩM)
    (refB_mem_WT g.transport x0.path a.path a.map a.small aa b e A ΩM K3 hK3W) R1 hR1
  -- the bound of the norm of the reference data
  obtain ⟨R0, hR0def⟩ : ∃ R0 : ℝ≥0∞,
      R0 = (∑ j : Fin 2, chartSobolevENorm (ball zt r) m 2 (fun y => ![y 0, σ y] j)) + 9 * R1 :=
    ⟨_, rfl⟩
  have hR0 : R0 ≠ ⊤ := by
    rw [hR0def]
    refine ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun j _ => ?_).ne,
      ENNReal.mul_ne_top (by norm_num) hR1⟩
    have hts : IsChartSobolev (ball zt r) m 2 (fun y => ![y 0, σ y] j) := by
      fin_cases j
      · exact sob_smooth isOpen_ball hbd (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact sob_smooth isOpen_ball hbd hσ
    exact (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.enorm_ne_top
      hts).lt_top
  obtain ⟨ηl, hηl, S, hS, hest⟩ := local_est g.transport x0.path a.path a.map a.small aa b e A M0
    ΩM hΩ hM dd hm4 (ball zt (r/8)) (ball zt (r/4)) (ball zt (r/2)) (ball zt r) isOpen_ball
    isOpen_ball isOpen_ball isOpen_ball (relC_ball zt (by linarith)) (relC_ball zt (by linarith))
    (relC_ball zt (by linarith)) KF0 hKF0 hKW R0 hR0 ε hε
  refine ⟨ηl / 3, by positivity, S, hS, fun c hcS v0 v1 v c0 c1 cv s0 s1 n0
    n1 sd nd hK3y g0 cg sg => ?_⟩
  have sv : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i) := by
    intro i
    have h1 := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.sob_add
      isOpen_ball (s1 i) (sd i)
    have e1 : (fun y => v1 y i + (v y i - v1 y i)) = fun y => v y i := by
      funext y
      ring
    rwa [e1] at h1
  have C1v : ContDiffOn ℝ 2 v1 (ball zt r) := sob_contDiffOn hk4 isOpen_ball c1 s1
  have Cv : ContDiffOn ℝ 2 v (ball zt r) := sob_contDiffOn hk4 isOpen_ball cv sv
  have Cg : ContDiffOn ℝ 2 g0 (ball zt (r/4)) := sob_contDiffOn hk4 isOpen_ball cg sg
  obtain ⟨fa, hfadef⟩ : ∃ fa : PlaneCoord → Fin (bDim A.n) → ℝ, fa = dataB σ v0 v1 v1 := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : PlaneCoord → Fin (bDim A.n) → ℝ, f = dataB σ v0 v1 v := ⟨_, rfl⟩
  obtain ⟨hfaS, hfaC, hfaN⟩ := dataB_sob hm3 hmk isOpen_ball hbd hσ c0 c1 c1 s0 s1 s1
  obtain ⟨-, hfC, -⟩ := dataB_sob hm3 hmk isOpen_ball hbd hσ c0 c1 cv s0 s1 sv
  have hfaR : (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => fa y i)) ≤ R0 := by
    rw [hfadef, hR0def]
    exact hfaN R1 n0 n1 n1
  have hfaK : ∀ y ∈ closure (ball zt (r/2)), fa y ∈ KF0 := by
    rw [hfadef]
    exact hfaKm v0 v1 c0 c1 s0 s1 n0 n1 hK3y
  obtain ⟨hfdm, hfnm⟩ := diff_data hm3 hmk σ zt r ηl hηl.le v0 v1 v c1 cv C1v Cv sd nd
  have hfd : ∀ i, IsChartSobolev (ball zt r) m 2 (fun y => f y i - fa y i) := by
    rw [hfdef, hfadef]
    exact hfdm
  have hfn : (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => f y i - fa y i)) ≤
      ENNReal.ofReal ηl := by
    rw [hfdef, hfadef]
    exact hfnm
  have hres := hest c.path c.small c.map hcS fa f (hfadef ▸ hfaC) (fun i => hfadef ▸ hfaS i) hfaR
    hfaK (hfdef ▸ hfC) hfd hfn g0 (fun i y => fderiv ℝ g0 y (planeDir i))
    (fun i => by rw [hmk]; exact sg i)
    (fun i q => weak_fderiv isOpen_ball (Cg.of_le (by norm_num)) i q)
  rw [hfdef, hfadef, hmk] at hres
  exact hres

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
