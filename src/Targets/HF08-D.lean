import ImplicitAtlas.Specs.Full.HF.ArnoldRankComparison
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

example {R : Type} [CommRing R] [Nontrivial R] {G : FA.GradedRingStr R}
    (C : FA.DgModule R G) (m b : ℕ)
    (e : C.toGradedModule.carrier ≃ₗ[R] (Fin m → R))
    (h : differentialHomology C.d.toLinearMap C.d_sq ≃ₗ[R] (Fin b → R)) : b ≤ m := hf08_rank_comparison C m b e h
example {H : Hamiltonian M} (F : Flow H)
    (R : Type) [CommRing R] [Nontrivial R] (G : FA.GradedRingStr R)
    (C : FA.DgModule R G) (h : HF08RankReadout F R G C) :
    HF08BettiSum E X ≤ (fixedSet F).ncard := hf08_rank_readout_bound F R G C h
example {H : Hamiltonian M} (F : Flow H)
    (R : Type) [CommRing R] [Nontrivial R] (G : FA.GradedRingStr R)
    (C : FA.DgModule R G) : HF08RankReadout F R G C ↔ Nonempty (C.toGradedModule.carrier ≃ₗ[R] (Fin ((fixedSet F).ncard) → R)) ∧
  Nonempty (differentialHomology C.d.toLinearMap C.d_sq ≃ₗ[R]
    (Fin (HF08BettiSum E X) → R)) := Iff.rfl

end ImplicitAtlas.Full.HF
end
