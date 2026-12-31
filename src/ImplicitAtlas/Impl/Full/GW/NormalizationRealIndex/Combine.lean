import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.AnalyticFacts
import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit

/-! Riemann–Roch on all components and reduction of the normalized index. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.AN.SingHom
namespace ImplicitAtlas.Full.GW.NodalIndex

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

private theorem rank_two_pi {I : Type} [Fintype I] {n : ℕ} (E : I → Fin n → Type)
    [∀ i j, AddCommGroup (E i j)] [∀ i j, Module ℝ (E i j)]
    [∀ i j, FiniteDimensional ℝ (E i j)] :
    Module.finrank ℝ (∀ i j, E i j) = ∑ i, ∑ j, Module.finrank ℝ (E i j) := by
  simp only [Module.finrank_pi_fintype]

/-- Real dimensions of the two divisor spaces, including disconnected
normalizations and the zero bundle. -/
theorem all_divisors_real_index (Γ : NodalCurve) {n : ℕ} (d : Divisors Γ n) :
    (Module.finrank ℝ (Functions d) : ℤ) - Module.finrank ℝ (DualForms d) =
    (1 - Γ.arithmeticGenus) * (2 * n) + 2 * totalDegree d + (Γ.numNodes : ℤ) * (2 * n) := by
  classical
  letI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents ℂ
  letI := Fintype.ofFinite (ConnectedComponents Γ.N)
  haveI hL (K : ConnectedComponents Γ.N) (j : Fin n) :
      FiniteDimensional ℝ (diffSpace (Piece ℂ K) 0 (d K j)) := by
    letI := piece_connected ℂ K
    letI := piece_compact ℂ K
    letI := (Impl.Deformation.riemannRoch (Piece ℂ K) (d K j)).1
    exact FiniteDimensional.trans ℝ ℂ _
  haveI hΩ (K : ConnectedComponents Γ.N) (j : Fin n) :
      FiniteDimensional ℝ (Module.Dual ℂ (diffSpace (Piece ℂ K) 1 (fun p => -d K j p))) := by
    letI := piece_connected ℂ K
    letI := piece_compact ℂ K
    letI := (Impl.Deformation.riemannRoch (Piece ℂ K) (d K j)).2.1
    exact FiniteDimensional.trans ℝ ℂ _
  unfold Functions DualForms
  simp only [rank_two_pi, Nat.cast_sum, ← Finset.sum_sub_distrib]
  simp_rw [divisor_real_index (Γ := Γ)]
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents totalDegree
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Conditional reduction using a single divisor frame and a single operator.
Fredholmness and Riemann–Roch come from the integrated compact and DM theories. -/
theorem reduce_normalization_real_index
    (frames : FrameExistence) (degree : FrameDegree) (change : OperatorExistence)
    (kernel : KernelComparison) (cokernel : CokernelComparison) :
    NormalizationRealIndexStatement := by
  intro V X _ _ _ _ M J Γ u β c hs hu hc A ι _ _ _ B hg k hk W Y _ _ _ _ _ _ RW RY D hD
  have hF := normalization_fredholm B k hk W Y RW RY D hD
  refine ⟨hF, ?_⟩
  obtain ⟨F, hf, z, hz, hfund, hr, hwind⟩ := pullback_cycle J Γ u β c hu hc
  obtain ⟨d, τ, hτ⟩ := frames Γ B hg.1 F.n ((chart_rank J u B hg).trans hr)
  have hdeg : totalDegree d = c := by
    have h := (degree J Γ u hs B hg.1 hg.2 F hf z hz hfund d τ hτ).trans hwind
    exact_mod_cast h
  obtain ⟨D₀, h₀, hcompact⟩ := change Γ B hg.1 d τ hτ k hk W Y RW RY D hD
  obtain ⟨e⟩ := kernel Γ B hg.1 d τ hτ k hk W Y RW RY D₀ h₀
  obtain ⟨f⟩ := cokernel Γ B hg.1 d τ hτ k hk W Y RW RY D₀ h₀
  have hindex : operatorIndex D₀ = operatorIndex D := by
    have h := (CompactFredholm.proved.2.1 W Y D (-(D - D₀)) hF hcompact.neg).2
    simpa only [← sub_eq_add_neg, sub_sub_cancel] using h
  rw [← hindex, operatorIndex, e.finrank_eq, f.finrank_eq, all_divisors_real_index, hdeg, hr]
  push_cast
  ring

end ImplicitAtlas.Full.GW.NodalIndex
end
