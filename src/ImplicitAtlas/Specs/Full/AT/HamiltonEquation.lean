import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AT.ClosedSymplecticForm

/-!
# Smooth periodic Hamiltonians and the Hamiltonian flow equation

Pardon Def. 10.1.2, (10.2.1) and §C.11. A smooth Hamiltonian `H : M × S¹ → ℝ` is
represented by a lift `H : ℝ → M → ℝ` which is 1-periodic in time and smooth in every
chart (`periodicHamiltonian`). Its Hamiltonian vector field is defined through
`ω(X_H, w) = -dH(w)` in charts, and a trajectory solves `γ'(t) = X_H(t, γ(t))`
(`hamiltonCurve`); a periodic orbit is a 1-periodic trajectory (`periodicOrbit`). The
Hamiltonian flow from the identity is a jointly continuous family `flow : ℝ × M → M`
with `flow 0 = id` whose trajectories solve the equation in every chart
(`solvesHamilton`). With this convention the Floer equation `∂s u + J(∂t u − X_H) = 0`
of (10.2.1)/§C.11 is the negative gradient flow of the action functional for the metric
`g = ω(·, J·)`, and for time-independent `H` its `S¹`-invariant trajectories are the
Morse flow lines of `H` (§10.5, Lemma 10.5.3); the docking statements are recorded
below as propositions. Existence and uniqueness of the flow, smooth dependence, the
integer shift and the identification of periodic orbits with the fixed points of the
time 1 map are stated as propositions and are never assumed in a definition.
-/

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

section Definitions

/-- Def. 10.1.2: a smooth Hamiltonian `H : M × S¹ → ℝ`, represented by a lift
`H : ℝ → M → ℝ` that is 1-periodic in time and `C^∞` in time and in every chart. -/
def periodicHamiltonian (H : ℝ → M → ℝ) : Prop :=
  (∀ t : ℝ, ∀ x : M, H (t + 1) x = H t x) ∧
    ∀ (p : M) (t : ℝ), ∀ y ∈ (chartAt E p).target,
      ContDiffAt ℝ ∞ (fun z : ℝ × E => H z.1 ((chartAt E p).symm z.2)) (t, y)

/-- Def. 10.1.2: `γ : ℝ → M` solves the Hamilton equation `γ'(t) = X_H(t)(γ(t))`, i.e. it is
continuous and in every chart at `p` around `γ t` its representation is differentiable at `t`
with velocity `v` characterised by `ω(X_H, w) = -dH(w)`:
`sympForm p (chartAt E p (γ t)) v w = -(fderiv ℝ (fun z => H t ((chartAt E p).symm z)) (chartAt E p (γ t)) w)`. -/
def hamiltonCurve (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (γ : ℝ → M) : Prop :=
  Continuous γ ∧
    ∀ (t : ℝ) (p : M), γ t ∈ (chartAt E p).source →
      ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (γ s)) v t ∧
        ∀ w : E, sympForm p (chartAt E p (γ t)) v w =
          -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (γ t)) w)

/-- Def. 10.1.2: a periodic orbit of `H`, i.e. a smooth map `S¹ → M` lifted to a 1-periodic
curve `γ : ℝ → M` solving the Hamilton equation. -/
def periodicOrbit (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (γ : ℝ → M) : Prop :=
  hamiltonCurve E sympForm H γ ∧ ∀ t : ℝ, γ (t + 1) = γ t

/-- Def. 10.1.2: the Hamiltonian flow from the identity: `flow 0 = id`, `flow` is jointly
continuous, and on each trajectory `s ↦ flow s x` the chart representation is differentiable at
`t` with velocity `v` satisfying `ω(X_H, w) = -dH(w)` at `flow t x` whenever `flow t x` lies in
the chart source. -/
def solvesHamilton (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (flow : ℝ → M → M) : Prop :=
  (∀ x : M, flow 0 x = x) ∧ Continuous (fun z : ℝ × M => flow z.1 z.2) ∧
    ∀ (t : ℝ) (x p : M), flow t x ∈ (chartAt E p).source →
      ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (flow s x)) v t ∧
        ∀ w : E, sympForm p (chartAt E p (flow t x)) v w =
          -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (flow t x)) w)

/-- Def. 10.1.2: the Hamiltonian vector field in charts. If the form is nondegenerate in the
first slot on chart targets, then at every `(t, p, y)` there is a unique vector `X_H` with
`ω(X_H, w) = -dH_t(w)` for all `w`. -/
def hamiltonVectorExistsUnique (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) : Prop :=
  (∀ p : M, ∀ y ∈ (chartAt E p).target, GW.symplecticFiber (sympForm p y)) →
    ∀ (t : ℝ) (p : M), ∀ y ∈ (chartAt E p).target,
      ∃! X : E, ∀ w : E,
        sympForm p y X w = -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y w)

end Definitions

section Flow

/-- Def. 10.1.2, §C.11: on a closed smooth manifold with a smooth closed nondegenerate form in
charts, the Hamiltonian vector field of a smooth periodic Hamiltonian is smooth in charts, hence
locally Lipschitz, and compactness gives a flow defined for all times: the Hamiltonian flow from
the identity exists for all `t` and is unique. -/
def hamiltonFlowExistsUnique (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) : Prop :=
  ClosedSmoothInput E M → symplecticInCharts E sympForm → periodicHamiltonian E H →
    ∃! flow : ℝ → M → M, solvesHamilton E sympForm H flow

/-- Def. 10.1.2, §C.11: smooth dependence of the flow on time and initial value: in any two charts
the map `(s, y) ↦ chartAt E p (flow s ((chartAt E q).symm y))` is `C^∞` at `(t₀, chartAt E q x₀)`
whenever `flow t₀ x₀` lies in the chart at `p`. -/
def hamiltonFlowSmoothDependence (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) : Prop :=
  ∀ flow : ℝ → M → M, ClosedSmoothInput E M → symplecticInCharts E sympForm →
    periodicHamiltonian E H → solvesHamilton E sympForm H flow →
      ∀ (q p : M) (t₀ : ℝ) (x₀ : M), x₀ ∈ (chartAt E q).source →
        flow t₀ x₀ ∈ (chartAt E p).source →
          ContDiffAt ℝ ∞
            (fun z : ℝ × E => chartAt E p (flow z.1 ((chartAt E q).symm z.2)))
            (t₀, chartAt E q x₀)

/-- 1-periodicity of `H` makes the flow equivariant under integer time shifts: `flow (t + n)` is
`flow t` after `n` steps of the time 1 map `φ_H = flow 1` of Def. 10.1.2. -/
def hamiltonFlowIntegerShift (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (flow : ℝ → M → M) : Prop :=
  ClosedSmoothInput E M → symplecticInCharts E sympForm → periodicHamiltonian E H →
    solvesHamilton E sympForm H flow →
      ∀ (n : ℤ) (t : ℝ) (x : M), flow (t + (n : ℝ)) x = flow t (flow (n : ℝ) x)

/-- Def. 10.1.2: the periodic orbits of `H` are exactly the trajectories through the fixed points
of the time 1 map `φ_H = flow 1`: through a fixed point the trajectory is 1-periodic, and every
periodic orbit is the trajectory through its starting point, which is fixed by `flow 1`. No
count of such orbits is implied. -/
def periodicOrbitExtension (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (flow : ℝ → M → M) : Prop :=
  ClosedSmoothInput E M → symplecticInCharts E sympForm → periodicHamiltonian E H →
    solvesHamilton E sympForm H flow →
      (∀ x : M, flow 1 x = x → periodicOrbit E sympForm H (fun t => flow t x)) ∧
        (∀ γ : ℝ → M, periodicOrbit E sympForm H γ →
          flow 1 (γ 0) = γ 0 ∧ ∀ t : ℝ, γ t = flow t (γ 0))

end Flow

section Docking

/-- A chartwise endomorphism field, e.g. an almost complex structure `J p y : E →ₗ[ℝ] E` at the
chart coordinate `y` of the chart at `p`. -/
abbrev LocalEndo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] : Type :=
  M → E → (E →ₗ[ℝ] E)

/-- The Riemannian metric induced by a form and an almost complex structure, `g = ω(·, J·)` (§C.11). -/
def metricOf (sympForm : LocalTwoForm E M) (J : LocalEndo E M) (p : M) (y ξ η : E) : ℝ :=
  sympForm p y ξ (J p y η)

/-- An almost complex structure in charts (`J² = -id`, smooth coefficients) compatible with the
form: `ω(J·, J·) = ω` and `g = ω(·, J·)` is positive definite on chart targets (§9.1). -/
def compatibleAlmostComplex (sympForm : LocalTwoForm E M) (J : LocalEndo E M) : Prop :=
  (∀ p : M, ∀ y ∈ (chartAt E p).target,
      (∀ v : E, J p y (J p y v) = -v) ∧ (∀ u : E, ContDiffAt ℝ ∞ (fun z : E => J p z u) y)) ∧
    ∀ p : M, ∀ y ∈ (chartAt E p).target,
      (∀ u v : E, sympForm p y (J p y u) (J p y v) = sympForm p y u v) ∧
      ∀ v : E, v ≠ 0 → 0 < sympForm p y v (J p y v)

/-- The stationary cylinder `u (s, t) = γ t` for the almost complex structure `J` of (10.2.1): the
Floer equation `∂s u + J (∂t u − X_H) = 0` of §C.11 reads `J (γ' − X_H) = 0` in every chart. -/
def stationaryFloerCylinder (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (J : LocalEndo E M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧
    ∀ (t : ℝ) (p : M), γ t ∈ (chartAt E p).source →
      ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (γ s)) v t ∧
        ∀ X : E, (∀ w : E, sympForm p (chartAt E p (γ t)) X w =
            -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (γ t)) w)) →
          J p (chartAt E p (γ t)) (v - X) = 0

/-- Docking with the Floer equation (10.2.1), §C.11: for an almost complex structure in charts and
a nondegenerate form, a curve is a Hamiltonian curve (Def. 10.1.2) iff the stationary cylinder
`u (s, t) = γ t` solves the Floer equation; hence the 1-periodic stationary solutions are the
periodic orbits, i.e. the generators of Def. 10.2.1 and the asymptotic limits of Def 10.2.2. -/
def hamiltonEquationToFloer (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (J : LocalEndo E M) : Prop :=
  FiniteDimensional ℝ E → symplecticInCharts E sympForm →
    (∀ p : M, ∀ y ∈ (chartAt E p).target, ∀ v : E, J p y (J p y v) = -v) →
      ∀ γ : ℝ → M, hamiltonCurve E sympForm H γ ↔ stationaryFloerCylinder E sympForm H J γ

/-- §C.11: `J (∂t u − X_H)` is the gradient, for the metric `g = ω(·, J·)`, of the density of the
action functional whose differential at `γ` in direction `ξ` is `-ω(ξ, γ') + dH(ξ)`; hence the
Floer equation `∂s u + J (∂t u − X_H) = 0` is the negative gradient flow equation. -/
def hamiltonFloerNegativeGradient (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (J : LocalEndo E M) : Prop :=
  (∀ p : M, ∀ y ∈ (chartAt E p).target, ∀ v : E, J p y (J p y v) = -v) →
    ∀ (t : ℝ) (p : M), ∀ y ∈ (chartAt E p).target, ∀ v X : E,
      (∀ w : E, sympForm p y X w =
          -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y w)) →
        ∀ ξ : E, metricOf E sympForm J p y ξ (J p y (v - X)) =
          -(sympForm p y ξ v) + fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) y ξ

/-- §10.5, Lemma 10.5.3 (`S¹`-invariant Hamiltonians): for a time-independent Hamiltonian and a
compatible almost complex structure `J X_H` is the negative `g`-gradient of `H`, so the `S¹`-invariant
solutions of the Floer equation are the Morse flow lines of `H` for the metric `g = ω(·, J·)`. -/
def hamiltonEquationToMorse (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ)
    (J : LocalEndo E M) : Prop :=
  (∀ (t : ℝ) (x : M), H t x = H 0 x) →
    ∀ p : M, ∀ y ∈ (chartAt E p).target,
      (∀ u v : E, sympForm p y (J p y u) (J p y v) = sympForm p y u v) →
      ∀ X : E, (∀ w : E, sympForm p y X w =
          -(fderiv ℝ (fun z : E => H 0 ((chartAt E p).symm z)) y w)) →
        ∀ ξ : E, metricOf E sympForm J p y (J p y X) ξ =
          -(fderiv ℝ (fun z : E => H 0 ((chartAt E p).symm z)) y ξ)

/-- Conversion to and from the tangent bundle input of GW01/AN: when the tangent-bundle form
`σ.omega` has the chart coefficients of `sympForm` at the chart at each point, the trajectories of
the flow solve the chartwise Hamilton equation iff their chart velocities at `flow t x` are
`-AN.hamiltonianField σ (H t) (flow t x)`: the convention `ω(X_H, w) = -dH(w)` of Def. 10.1.2 is
the negative of the convention `ι(X_H)ω = dH` of `AN.hamiltonianField`. -/
def hamiltonFlowTangentBundleCompat (σ : AN.SymplecticStructure 𝓘(ℝ, E) M)
    (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) : Prop :=
  (∀ x : M, ∀ v w : E, σ.omega x v w = sympForm x (chartAt E x x) v w) →
    symplecticInCharts E sympForm →
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H) →
      ∀ flow : ℝ → M → M, (∀ x : M, flow 0 x = x) →
        Continuous (fun z : ℝ × M => flow z.1 z.2) →
          (solvesHamilton E sympForm H flow ↔
            ∀ (t : ℝ) (x : M), HasDerivAt (fun r : ℝ => chartAt E (flow t x) (flow r x))
              (-(AN.hamiltonianField σ (H t) (flow t x)) : E) t)

end Docking

end ImplicitAtlas.Full.AT
end
