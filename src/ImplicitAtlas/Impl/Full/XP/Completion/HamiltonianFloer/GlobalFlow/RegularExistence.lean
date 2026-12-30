import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
import ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.Basic

/-!
# Existence of a regular Hamiltonian on a closed symplectic manifold

Pardon §§10.5 & 10.8 (pp. 105–106, Lemma 10.5.4): from a Morse–Smale pair `(J, H₀)` on a closed
symplectic manifold `M`, the small autonomous Hamiltonian `ε · H₀` for sufficiently small `ε > 0`
admits a Hamiltonian flow `Φ` whose time-one fixed points are all nondegenerate (`Regular Φ`).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-- Every closed symplectic manifold admitting capped geometry (`SphereImageStatement X`, supplying
a `DiskChain`) carries a Hamiltonian `H` and flow `F : Flow H` which is `Regular`. -/
theorem exists_regular_hamiltonian
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {M : GW.ClosedSymplectic E X} (hcap : HF08CappedGeometry M) :
    ∃ (H : Hamiltonian M) (F : Flow H), Regular F := by
  obtain ⟨D⟩ := hcap.1.1
  have hmc := ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.proved E X M
  obtain ⟨J, H₀, Fgrad, hms⟩ := hmc.1.1
  obtain ⟨δ, hδ, ⟨_, hex, _⟩, hreg⟩ := hmc.2.2.2.2.1 J H₀ Fgrad hms
  have hε : 0 < δ / 2 := half_pos hδ
  obtain ⟨H, Φ, hH, _⟩ := hex (δ / 2) hε
  exact ⟨H, Φ, (hreg (δ / 2) ⟨hε, half_lt_self hδ⟩ H hH D Φ).1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow
end
