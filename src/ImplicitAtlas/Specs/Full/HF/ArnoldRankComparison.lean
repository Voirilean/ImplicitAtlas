import ImplicitAtlas.Impl.Full.HF.FreeRankBound.Proofs
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Result
import ImplicitAtlas.Specs.Full.HF.ArnoldFlow
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.FixedPoints

/-! Pardon (10.7.4)--(10.7.6), Lemmas 10.8.1 and 10.8.2.
The algebraic comparison is a theorem for the actual square-zero
quotient over a nontrivial commutative ring. Geometric readouts are
assembled in the implementation, not presupposed by the rank theorem. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF

/-- Actual cycles modulo actual boundaries: lift a free homology basis
through the surjection of cycles, inject cycles into chains, then compare
finite free ranks over the same commutative ring. No field replacement
and no rank-bound hypothesis. -/
theorem hf08_rank_comparison {R : Type} [CommRing R] [Nontrivial R]
    {G : FA.GradedRingStr R} (C : FA.DgModule R G) (m b : ℕ)
    (e : C.toGradedModule.carrier ≃ₗ[R] (Fin m → R))
    (h : differentialHomology C.d.toLinearMap C.d_sq ≃ₗ[R] (Fin b → R)) : b ≤ m := by
  obtain ⟨q,hq,_⟩ := (differentialHomology_equiv_iff C.d.toLinearMap C.d_sq).mp ⟨h⟩
  obtain ⟨s,hs,_⟩ := cyclesSection C.d.toLinearMap q hq
  exact injectionRankBound_holds R b m (e.toLinearMap.comp s) (e.injective.comp hs)

section Readout
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {H : Hamiltonian M} (F : Flow H) (R : Type) [CommRing R] [Nontrivial R]
  (G : FA.GradedRingStr R) (C : FA.DgModule R G)

/-- Locked shape of the finite rank readout. In the actual application
the ranks of these two modules are extracted from the same MF vertex. -/
def HF08RankReadout : Prop :=
  Nonempty (C.toGradedModule.carrier ≃ₗ[R] (Fin ((fixedSet F).ncard) → R)) ∧
  Nonempty (differentialHomology C.d.toLinearMap C.d_sq ≃ₗ[R]
    (Fin (HF08BettiSum E X) → R))

theorem hf08_rank_readout_bound (h : HF08RankReadout F R G C) :
    HF08BettiSum E X ≤ (fixedSet F).ncard := by
  obtain ⟨⟨e⟩,⟨h⟩⟩ := h
  exact hf08_rank_comparison C _ _ e h

end Readout
end ImplicitAtlas.Full.HF
end
