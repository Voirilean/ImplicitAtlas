import ImplicitAtlas.Specs.Full.HF.ArnoldFlow
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

example {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X) :
    HF08GlobalExtension F flow ↔ (∀ t ∈ Set.Icc (0 : ℝ) 1, flow t = F.evolution t) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun p : ℝ × X => flow p.1 p.2) ∧
  (∀ x t, AN.IsFloerSolutionAt M.symp H.value (fun s => flow s x) t) ∧
  (∀ x t, flow (t+1) x = flow t (F.evolution 1 x)) ∧
  ∀ x, timeOne F x = x → periodLoop flow x = flowLoop F x := Iff.rfl
example {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X)
    (h : HF08GlobalExtension F flow) (x : X) (hx : timeOne F x = x) :
    (∀ t : ℝ, flow (t+1) x = flow t x) ∧ periodLoop flow x = flowLoop F x := by
  refine ⟨?_, h.2.2.2.2 x hx⟩
  intro t
  rw [h.2.2.2.1 x t]
  exact congrArg (flow t) hx
example (M : GW.ClosedSymplectic E X) :
    HF08GlobalFlowStatement M ↔
    ∀ (H : Hamiltonian M) (F : Flow H), ∃! flow : ℝ → X → X,
      HF08GlobalExtension F flow := Iff.rfl
example (M : GW.ClosedSymplectic E X) :
    HF08BettiFinite M ↔ (∀ k : ℕ, FiniteDimensional ℚ (VFC.HQ k X)) ∧
  ∀ k : ℕ, Module.finrank ℝ E < k → Subsingleton (VFC.HQ k X) := Iff.rfl
example [FiniteDimensional ℝ E] (M : GW.ClosedSymplectic E X) :
    HF08CoordinateRegularity M ↔
      ∀ (H : Hamiltonian M) (F : Flow H), Regular F ↔ timeOneRegular E F.evolution := Iff.rfl

end ImplicitAtlas.Full.HF
end
