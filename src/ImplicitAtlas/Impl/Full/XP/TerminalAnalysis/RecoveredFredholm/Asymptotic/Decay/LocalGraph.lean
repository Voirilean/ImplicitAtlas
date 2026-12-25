import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Model
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Jets
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Transfer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Basic

/-!
# C.11.2: the local derivative estimate for small graph solutions

The interior estimate for discs is applied to the conjugated graph model of one solution:
the threshold depends only on the fixed finite jet, and the constant for the derivative of
order `k` uses the uniform jet bound of the order requested by the estimate.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- Pardon C.11.2: every small solution of the graph equation on a cylinder region has all
derivatives, at points of distance at least one from the boundary, bounded by the `L²` norm on
the surrounding unit square, with constants independent of the region and the point. -/
theorem graphLocalBound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (δ : ℝ) (hδ : 0 < δ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V)
    (hc : ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) →
      (∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε) →
      (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0) →
      ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x → ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k ξ x‖ ≤
        C k * Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) := by
  obtain ⟨G⟩ := graphDiscModel (V := V) δ hδ K R hc
  obtain ⟨l₀, l, _, hE⟩ := Estimate.interiorEstimateClaim
  obtain ⟨B₀, hB₀, hJ₀⟩ := uniformGraphJets G l₀
  obtain ⟨e, he, hk⟩ := hE G.n B₀ hB₀
  obtain ⟨T, hT, htr⟩ := graphDiscTransfer G δ hδ
  obtain ⟨ε, hε, hεδ, hloc⟩ := htr e he
  have hstep : ∀ k, ∃ D : ℝ, 0 < D ∧ ∀ t, DiscInteriorEstimate (G.j t) G.u e D k := by
    intro k
    obtain ⟨Bk, _, hJk⟩ := uniformGraphJets G (l k)
    obtain ⟨D, hD, hest⟩ := hk k (max B₀ Bk) (le_max_left _ _)
    refine ⟨D, hD, fun t => hest (G.j t) G.u ?_ (G.ref_disc t) (hJ₀ t) ?_⟩
    · have hsub : ∀ z ∈ Metric.ball (0 : BallModel G.n) 1, ‖z‖ < (3/2 : ℝ) := by
        intro z hz
        have h : ‖z‖ < 1 := by simpa using hz
        exact lt_trans h (by norm_num)
      refine ⟨?_, fun z hz v => G.j_square t z (hsub z hz) v⟩
      exact G.j_smooth.comp (contDiff_const.prod contDiff_id).contDiffOn
        (fun z hz => hsub z hz)
    · intro m hm
      exact ⟨fun z hz => le_trans ((hJk t m hm).1 z hz) (le_max_right _ _),
        fun x hx => le_trans ((hJk t m hm).2 x hx) (le_max_right _ _)⟩
  choose D hD hest using hstep
  refine ⟨ε, hε, hεδ, fun k => T * D k * T, fun k => mul_pos (mul_pos hT (hD k)) hT, ?_⟩
  intro r ξ hξ hsm hpde x hx hd k
  obtain ⟨h1, h2, h3, h4⟩ := hloc r ξ hξ hsm hpde x hx hd
  have h5 := hest k (x 0) _ h1 h2
  refine (h3 k).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (h5.trans (mul_le_mul_of_nonneg_left h4 (hD k).le)) hT.le).trans (le_of_eq ?_)
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
