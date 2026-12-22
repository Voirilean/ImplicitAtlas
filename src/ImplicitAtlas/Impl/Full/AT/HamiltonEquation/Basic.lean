import ImplicitAtlas.Specs.Full.AT.HamiltonEquation

/-!
# Unfolding lemmas for the chartwise Hamiltonian definitions (Pardon Def. 10.1.2, (10.2.1), §C.11)

Every definition of `ImplicitAtlas.Specs.Full.AT.HamiltonEquation` is a `Prop` given by a
conjunction of chartwise conditions; these lemmas unfold them on request.
-/

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- Def. 10.1.2: smoothness and 1-periodicity of the Hamiltonian, unfolded. -/
theorem periodicHamiltonian_iff (H : ℝ → M → ℝ) : periodicHamiltonian E H ↔
    (∀ t : ℝ, ∀ x : M, H (t + 1) x = H t x) ∧
    ∀ (p : M) (t : ℝ), ∀ y ∈ (chartAt E p).target,
      ContDiffAt ℝ ∞ (fun z : ℝ × E => H z.1 ((chartAt E p).symm z.2)) (t, y) := Iff.rfl

theorem periodicHamiltonian.mk {H : ℝ → M → ℝ}
    (period : ∀ t : ℝ, ∀ x : M, H (t + 1) x = H t x)
    (smooth : ∀ (p : M) (t : ℝ), ∀ y ∈ (chartAt E p).target,
      ContDiffAt ℝ ∞ (fun z : ℝ × E => H z.1 ((chartAt E p).symm z.2)) (t, y)) :
    periodicHamiltonian E H := ⟨period, smooth⟩

theorem periodicHamiltonian.period {H : ℝ → M → ℝ} (h : periodicHamiltonian E H) :
    ∀ t : ℝ, ∀ x : M, H (t + 1) x = H t x := h.1

theorem periodicHamiltonian.smooth {H : ℝ → M → ℝ} (h : periodicHamiltonian E H) :
    ∀ (p : M) (t : ℝ), ∀ y ∈ (chartAt E p).target,
      ContDiffAt ℝ ∞ (fun z : ℝ × E => H z.1 ((chartAt E p).symm z.2)) (t, y) := h.2

/-- The Hamilton equation for a curve, unfolded. -/
theorem hamiltonCurve_iff (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (γ : ℝ → M) :
    hamiltonCurve E sympForm H γ ↔
      Continuous γ ∧
        ∀ (t : ℝ) (p : M), γ t ∈ (chartAt E p).source →
          ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (γ s)) v t ∧
            ∀ w : E, sympForm p (chartAt E p (γ t)) v w =
              -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (γ t)) w) :=
  Iff.rfl

/-- Def. 10.1.2: periodic orbits are 1-periodic Hamiltonian curves, unfolded. -/
theorem periodicOrbit_iff (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (γ : ℝ → M) :
    periodicOrbit E sympForm H γ ↔
      hamiltonCurve E sympForm H γ ∧ ∀ t : ℝ, γ (t + 1) = γ t := Iff.rfl

/-- Def. 10.1.2: the Hamiltonian flow from the identity, unfolded. -/
theorem solvesHamilton_iff (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (flow : ℝ → M → M) :
    solvesHamilton E sympForm H flow ↔
      (∀ x : M, flow 0 x = x) ∧ Continuous (fun z : ℝ × M => flow z.1 z.2) ∧
        ∀ (t : ℝ) (x p : M), flow t x ∈ (chartAt E p).source →
          ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (flow s x)) v t ∧
            ∀ w : E, sympForm p (chartAt E p (flow t x)) v w =
              -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (flow t x)) w) :=
  Iff.rfl

/-- Every trajectory of a solution of the Hamilton equation is a Hamiltonian curve. -/
theorem solvesHamilton.hamiltonCurve (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    {flow : ℝ → M → M} (h : solvesHamilton E sympForm H flow) (x : M) :
    hamiltonCurve E sympForm H (fun t => flow t x) :=
  ⟨by
      simpa using h.2.1.comp
        ((continuous_id.prod_mk (continuous_const : Continuous (fun _ : ℝ => x))) :
          Continuous (fun t : ℝ => (t, x))),
    fun t p hp => h.2.2 t x p hp⟩

/-- The stationary Floer cylinder, unfolded. -/
theorem stationaryFloerCylinder_iff (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (J : LocalEndo E M) (γ : ℝ → M) :
    stationaryFloerCylinder E sympForm H J γ ↔
      Continuous γ ∧
        ∀ (t : ℝ) (p : M), γ t ∈ (chartAt E p).source →
          ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (γ s)) v t ∧
            ∀ X : E, (∀ w : E, sympForm p (chartAt E p (γ t)) X w =
                -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (γ t)) w)) →
              J p (chartAt E p (γ t)) (v - X) = 0 := Iff.rfl

/-- The metric `g = ω(·, J·)`, unfolded. -/
theorem metricOf_apply (sympForm : LocalTwoForm E M) (J : LocalEndo E M) (p : M) (y ξ η : E) :
    metricOf E sympForm J p y ξ η = sympForm p y ξ (J p y η) := rfl

/-- Def. 10.1.2: existence and uniqueness of the chartwise Hamiltonian vector field, unfolded. -/
theorem hamiltonVectorExistsUnique_iff (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) :
    hamiltonVectorExistsUnique E sympForm H ↔
      (∀ p : M, ∀ y ∈ (chartAt E p).target, GW.symplecticFiber (sympForm p y)) →
        ∀ (t : ℝ) (p : M), ∀ y ∈ (chartAt E p).target,
          ∃! X : E, ∀ w : E,
            sympForm p y X w =
              -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y w) := Iff.rfl

/-- Uniqueness of the chartwise Hamiltonian vector field: two vectors with the same contraction
against the form coincide, by nondegeneracy of the form in the first slot on chart targets. -/
theorem hamiltonVectorUnique {sympForm : LocalTwoForm E M} {H : ℝ → M → ℝ}
    (h : symplecticInCharts E sympForm) (t : ℝ) (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    {X X' : E} (hX : ∀ w : E,
      sympForm p y X w = -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y w))
    (hX' : ∀ w : E,
      sympForm p y X' w = -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y w)) :
    X = X' := by
  obtain ⟨hsym, _, _⟩ := h.1 p y hy
  have hsub : ∀ w : E, sympForm p y (X - X') w = 0 := by
    intro w
    simp only [map_sub, LinearMap.sub_apply, hX w, hX' w, sub_self]
  have hzero := hsym.2 (X - X') hsub
  rwa [sub_eq_zero] at hzero

end ImplicitAtlas.Full.AT
end
