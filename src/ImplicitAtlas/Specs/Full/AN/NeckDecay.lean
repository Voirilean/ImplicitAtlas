import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev
import ImplicitAtlas.Specs.Full.AN.NewtonPicard
import ImplicitAtlas.Specs.Full.AN.GluingChart

/-!
# AN07-B · Pardon B.11.1, C.11.1 and graph convergence versus weighted-norm convergence

* `NeckTarget n`, `Jstd n`, `neckBoundaryEnergy`, `IsHolomorphicNeck`, `ACStructureNear`,
  `NeckDecayStatement`: **Proposition B.11.1** (a priori estimate on long pseudo-holomorphic necks): for all
  `μ < 1` there is `ε > 0` such that every `J`-holomorphic `u : [−R, R] × S¹ → B_{2n}(1)` with
  `∫_{∂} |du/dt|² < ε` satisfies `|D^{k+1} u (s, t)| ≤ c_k e^{μ (|s| − R)} (∫_{∂} |du/dt|²)^{1/2}` for
  `|s| ≤ R − 1`, for every `J` with `‖J − J_std‖_{C²} ≤ ε`.
* `asymptoticOperator`, `cylinderL2Norm`, `PeriodicSmooth`, `asymptoticGap`, `NonDegenerate`,
  `covariantDerivative`, `ConnectingCylinderEquation`, `ConnectingCylinderData`, `HasHalfLineDecay`,
  `HasNegativeHalfLineDecay`, `HasIntervalDecay`, `ConnectingCylinderDecay`: **Proposition C.11.1** (a
  priori estimate on decay of connecting cylinders) in the equivalent form (C.11.4); `asymptoticGap` is the
  smallest magnitude `δ` of the eigenvalues of the self-adjoint asymptotic operator (C.11.1)–(C.11.2),
  positive for a non-degenerate orbit on a nontrivial space (`AsymptoticGapPositive`, to be proved).
* `neckWeightedNormSq`, `WeightedNormConvergence`, `GraphConvergence`, `NeckDecayBridgesConvergence`: the
  distinction of B.11.5 / C.11.3 between the convergence of the graphs (`C^∞` on compact sets away from the
  nodes) and the convergence `‖ξ_i‖_{k,2,δ} → 0` in the weighted norm; only Proposition B.11.1 turns the
  first (through the boundary energies) into the second, using `δ < 1`.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ### Proposition B.11.1: long pseudo-holomorphic necks -/

/-- The target of the neck of B.11.1: `ℝ^{2n} = ℝ^n × ℝ^n` (with the sup norm, equivalent to the standard
Euclidean metric `g_std`); `B_{2n}(1)` is the unit ball for this norm. -/
abbrev NeckTarget (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- The standard complex structure on `ℝ^{2n} = ℂ^n`: `J_std (a, b) = (−b, a)`. -/
def Jstd (n : ℕ) : NeckTarget n →L[ℝ] NeckTarget n :=
  (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) |>.prod
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))

@[simp] theorem Jstd_apply (n : ℕ) (x : NeckTarget n) : Jstd n x = (-x.2, x.1) := rfl

/-- `∫_{∂[−R,R]×S¹} |du/dt|² dt`, the boundary energy of a cylinder `u (s, t)` on `[−R, R] × S¹`
(`S¹ = ℝ/ℤ`), with `u_s := fderiv u (s, t) (1, 0)` and `u_t := fderiv u (s, t) (0, 1)`. -/
def neckBoundaryEnergy (n : ℕ) (u : ℝ × ℝ → NeckTarget n) (R : ℝ) : ℝ :=
  (∫ t in Set.Icc 0 1, ‖fderiv ℝ u (-R, t) (0, 1)‖ ^ 2) +
    ∫ t in Set.Icc 0 1, ‖fderiv ℝ u (R, t) (0, 1)‖ ^ 2

/-- The hypotheses on the map of B.11.1: smooth, `1`-periodic in `t`, valued in `B_{2n}(1)`, and
`J`-holomorphic, `u_t = J (u) u_s`. -/
def IsHolomorphicNeck (n : ℕ) (J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n))
    (u : ℝ × ℝ → NeckTarget n) : Prop :=
  ContDiff ℝ ⊤ u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ s t, ‖u (s, t)‖ < 1) ∧
    ∀ s t, fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0))

/-- `J` is a smooth almost complex structure with `‖J − J_std‖_{C²} ≤ ε` on `B_{2n}(1)`. -/
def ACStructureNear (n : ℕ) (J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n)) (ε : ℝ) : Prop :=
  (∀ x v, J x (J x v) = -v) ∧ ContDiff ℝ ⊤ J ∧ ∀ x : NeckTarget n, ‖x‖ < 1 →
    ‖J x - Jstd n‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 1 J x‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 2 J x‖ ≤ ε

/-- **Proposition B.11.1** (a priori estimate on long pseudo-holomorphic necks; statement to be proved):
for all `μ < 1` there exists `ε > 0` such that for every almost complex structure `J` on `B_{2n}(1)` with
`‖J − J_std‖_{C²} ≤ ε` there are constants `c_k` so that for every `R` and every `J`-holomorphic
`u : [−R, R] × S¹ → B_{2n}(1)` with `∫_{∂} |du/dt|² < ε`,
`|D^{k+1} u (s, t)| ≤ c_k e^{μ (|s| − R)} (∫_{∂} |du/dt|²)^{1/2}` for `|s| ≤ R − 1` and all `k`
(i.e. all positive derivative orders `k + 1 ≥ 1`, matching `BubbleNeckEstimate` and Pardon B.11.1). -/
def NeckDecayStatement (n : ℕ) : Prop :=
  ∀ μ < 1, ∃ ε : ℝ, 0 < ε ∧
    ∀ J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n), ACStructureNear n J ε →
      ∃ c : ℕ → ℝ, ∀ R : ℝ, ∀ u : ℝ × ℝ → NeckTarget n, IsHolomorphicNeck n J u →
        neckBoundaryEnergy n u R < ε →
        ∀ k : ℕ, ∀ s t : ℝ, |s| ≤ R - 1 →
          ‖iteratedFDeriv ℝ (k + 1) u (s, t)‖ ≤
            c k * Real.exp (μ * (|s| - R)) * Real.sqrt (neckBoundaryEnergy n u R)

/-! ### Proposition C.11.1: decay of connecting cylinders -/

section ConnectingCylinder
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The asymptotic operator (C.11.1)–(C.11.2) `A_γ : L²(S¹, γ*TM) → L²(S¹, γ*TM)`,
`ξ ↦ J ∘ L_{X_H} ξ`, in a unitary trivialization of `γ*TM` over `S¹ = ℝ/ℤ`: `J (t)` is the almost
complex structure along the orbit, `Γ (t)` is the connection `L_{X_H}`, so
`A_γ ξ (t) = J (t) (∂_t ξ (t) + Γ (t) (ξ (t)))`. -/
def asymptoticOperator (J Γ : ℝ → (V →L[ℝ] V)) (ξ : ℝ → V) : ℝ → V :=
  fun t => J t (deriv ξ t + Γ t (ξ t))

/-- The `L²(S¹)` norm of a section. -/
def cylinderL2Norm (ξ : ℝ → V) : ℝ := Real.sqrt (∫ t in Set.Icc 0 1, ‖ξ t‖ ^ 2)

/-- Smooth `1`-periodic sections of the trivial bundle `S¹ × V`. -/
def PeriodicSmooth (ξ : ℝ → V) : Prop := ContDiff ℝ ⊤ ξ ∧ ∀ t, ξ (t + 1) = ξ t

/-- The smallest magnitude of the eigenvalues of the self-adjoint asymptotic operator (C.11.1)–(C.11.2):
the bottom of its spectrum in absolute value, `inf_{‖ξ‖_{L²} = 1} ‖A_γ ξ‖_{L²}`. -/
def asymptoticGap (J Γ : ℝ → (V →L[ℝ] V)) : ℝ :=
  sInf {c : ℝ | ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 ∧
    c = cylinderL2Norm (asymptoticOperator J Γ ξ)}

/-- The orbit is non-degenerate: the asymptotic operator has no kernel. -/
def NonDegenerate (J Γ : ℝ → (V →L[ℝ] V)) : Prop :=
  ∀ ξ : ℝ → V, PeriodicSmooth ξ → asymptoticOperator J Γ ξ = 0 → ξ = 0

/-- The covariant derivative `∂_t ξ := d/dt ξ + Γ (t) ξ` of a section `ξ (t, s)` of `S¹ × ℝ_s × V`
(the connection `L_{X_H}`). -/
def covariantDerivative (Γ : ℝ → (V →L[ℝ] V)) (ξ : ℝ × ℝ → V) (t s : ℝ) : V :=
  fderiv ℝ ξ (t, s) (1, 0) + Γ t (ξ (t, s))

/-- The equation (C.11.4): `∂_s ξ + J ∂_t ξ + A (ξ) ∂_t ξ + Q (ξ) = 0`, with `∂_t` the connection. -/
def ConnectingCylinderEquation (J Γ : ℝ → (V →L[ℝ] V)) (A : ℝ → ℝ → V → (V →L[ℝ] V))
    (Q : ℝ → ℝ → V → V) (ξ : ℝ × ℝ → V) : Prop :=
  ∀ t s : ℝ,
    fderiv ℝ ξ (t, s) (0, 1) + J t (covariantDerivative Γ ξ t s) +
      A t s (ξ (t, s)) (covariantDerivative Γ ξ t s) + Q t s (ξ (t, s)) = 0

/-- The nonlinear bundle maps of (C.11.4): smooth, `1`-periodic in `t`, independent of `s` (in the paper
they are bundle maps of `γ* TM`, fixed by the data along the asymptotic orbit), with `A (0) = 0`,
`Q (0) = 0` and `Q'(0, ·) = 0`. -/
def ConnectingCylinderData (A : ℝ → ℝ → V → (V →L[ℝ] V)) (Q : ℝ → ℝ → V → V) : Prop :=
  ContDiff ℝ ⊤ (Function.uncurry (Function.uncurry A)) ∧ ContDiff ℝ ⊤ (Function.uncurry (Function.uncurry Q)) ∧
    (∀ t s, A (t + 1) s = A t s) ∧ (∀ t s, Q (t + 1) s = Q t s) ∧
    (∀ t s, A t s 0 = 0) ∧ (∀ t s, Q t s 0 = 0) ∧ (∀ t s, fderiv ℝ (Q t s) 0 = 0) ∧
    (∀ t s, A t s = A t 0) ∧ (∀ t s, Q t s = Q t 0)

/-- The estimate (a) of C.11.1 on `S¹ × [0, ∞)`:
`|D^k ξ (t, s)| ≤ c_k e^{−μ δ s} ‖ξ (·, 0)‖_{L²}` for `s ≥ 1`. -/
def HasHalfLineDecay (ξ : ℝ × ℝ → V) (μ δ : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ t s : ℝ, 1 ≤ s → ‖iteratedFDeriv ℝ k ξ (t, s)‖ ≤
    c * Real.exp (-(μ * δ * s)) * cylinderL2Norm (fun t' => ξ (t', 0))

/-- The symmetric statement on `S¹ × (−∞, 0]`. -/
def HasNegativeHalfLineDecay (ξ : ℝ × ℝ → V) (μ δ : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ t s : ℝ, s ≤ -1 → ‖iteratedFDeriv ℝ k ξ (t, s)‖ ≤
    c * Real.exp (-(μ * δ * |s|)) * cylinderL2Norm (fun t' => ξ (t', 0))

/-- The estimate (b) of C.11.1 on `S¹ × [0, N]`:
`|D^k ξ (t, s)| ≤ c_k [e^{−μ δ s} ‖ξ (·, 0)‖_{L²} + e^{−μ δ (N − s)} ‖ξ (·, N)‖_{L²}]` for `1 ≤ s ≤ N − 1`. -/
def HasIntervalDecay (ξ : ℝ × ℝ → V) (μ δ : ℝ) (k : ℕ) (c : ℝ) (N : ℝ) : Prop :=
  ∀ t s : ℝ, 1 ≤ s → s ≤ N - 1 → ‖iteratedFDeriv ℝ k ξ (t, s)‖ ≤
    c * cylinderBound μ δ s N (cylinderL2Norm (fun t' => ξ (t', 0))) (cylinderL2Norm (fun t' => ξ (t', N)))

/-- **Proposition C.11.1** (a priori estimate on decay of connecting cylinders; statement to be proved),
in the equivalent form (C.11.4). The asymptotic operator `A_γ ξ = J (t) (∂_t ξ + Γ (t) ξ)` (C.11.1)–(C.11.2)
is self-adjoint on `L² (S¹, V)` (here a hypothesis, in the paper a consequence of the symplectic connection
and of `g = ω (·, J ·)`), and `δ > 0` is the smallest magnitude of its eigenvalues (positive since the orbit
is non-degenerate). For all `μ < 1` there is `ε > 0` — depending on `J, Γ, A, Q, μ`, as in the paper where
`A, Q` are fixed by the geometric data — such that every partially defined solution `ξ` of (C.11.4) with
`|ξ| < ε` satisfies (a) on `S¹ × [0, ∞)` and symmetrically on `S¹ × (−∞, 0]`, and (b) on `S¹ × [0, N]`. -/
def ConnectingCylinderDecay (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V] :
    Prop :=
  ∀ J Γ : ℝ → (V →L[ℝ] V), (∀ t, J (t + 1) = J t) → (∀ t, Γ (t + 1) = Γ t) →
    ContDiff ℝ ⊤ J → ContDiff ℝ ⊤ Γ →
    (∀ ξ η : ℝ → V, PeriodicSmooth ξ → PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (asymptoticOperator J Γ η t)) →
    0 < asymptoticGap J Γ →
    ∀ A : ℝ → ℝ → V → (V →L[ℝ] V), ∀ Q : ℝ → ℝ → V → V, ConnectingCylinderData A Q →
      ∀ μ < 1, ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℕ → ℝ,
        (∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, 0 ≤ s → ‖ξ (t, s)‖ < ε) → ConnectingCylinderEquation J Γ A Q ξ →
            ∀ k : ℕ, HasHalfLineDecay ξ μ (asymptoticGap J Γ) k (c k)) ∧
        (∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, s ≤ 0 → ‖ξ (t, s)‖ < ε) → ConnectingCylinderEquation J Γ A Q ξ →
            ∀ k : ℕ, HasNegativeHalfLineDecay ξ μ (asymptoticGap J Γ) k (c k)) ∧
        (∀ N : ℝ, ∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, 0 ≤ s → s ≤ N → ‖ξ (t, s)‖ < ε) → ConnectingCylinderEquation J Γ A Q ξ →
            ∀ k : ℕ, HasIntervalDecay ξ μ (asymptoticGap J Γ) k (c k) N)

/-- **Statement** (C.11.1: "`δ` is positive since the orbit is non-degenerate"; to be proved): if `J`,
`Γ` are smooth and periodic, `J (t)² = −1`, and the asymptotic operator is self-adjoint on `L²(S¹, V)`,
then a non-degenerate orbit on a nontrivial finite-dimensional inner product space `V` has positive
spectral gap. -/
def AsymptoticGapPositive : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    (J Γ : ℝ → (V →L[ℝ] V)), (∀ t v, J t (J t v) = -v) → ContDiff ℝ ⊤ J → ContDiff ℝ ⊤ Γ →
    (∀ t, J (t + 1) = J t) → (∀ t, Γ (t + 1) = Γ t) →
    (∀ ξ η : ℝ → V, PeriodicSmooth ξ → PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (asymptoticOperator J Γ η t)) →
    NonDegenerate J Γ → 0 < asymptoticGap J Γ

/-! ### Graph convergence versus weighted-norm convergence (B.11.5 / C.11.3) -/

/-- The squared weighted `W^{k,2,δ}`-norm of a correction `ξ (t, s)` on the bubble neck `[0, 6S] × S¹`
(AN03 `neckDistance 0 S` and `weightedIntegrand`): `∫ ∑_{j ≤ k} |D^j ξ|² e^{2δ min (s, 6S − s)}`. -/
def neckWeightedNormSq (k : ℕ) (δ S : ℝ) (ξ : ℝ × ℝ → V) : ℝ :=
  ∫ t in Set.Icc 0 1, ∫ s in Set.Icc 0 (6 * S),
    weightedIntegrand k δ (fun x : ℝ × ℝ => neckDistance 0 S x.2)
      (fun x j => ‖iteratedFDeriv ℝ j ξ x‖) (t, s)

/-- Convergence `‖ξ_i‖_{k',2,δ} → 0` for all `k' ≤ k` in the weighted norm on the necks `[0, 6 S_i] × S¹`
(B.11.5 / C.11.3). -/
def WeightedNormConvergence (ξ : ℕ → ℝ × ℝ → V) (S : ℕ → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  Tendsto S atTop atTop ∧
    ∀ k' ≤ k, Tendsto (fun i => neckWeightedNormSq k' δ (S i) (ξ i)) atTop (𝓝 0)

/-- Convergence of the graphs: `ξ_i → 0` in the `C^∞` topology on compact sets away from the ends
`{0, 6 S_i} × S¹` of the necks (the Gromov convergence of B.11.5 / C.11.3). -/
def GraphConvergence (ξ : ℕ → ℝ × ℝ → V) (S : ℕ → ℝ) : Prop :=
  Tendsto S atTop atTop ∧
    ∀ k M : ℕ, Tendsto (fun i => sSup {r : ℝ | ∃ t s : ℝ, t ∈ Set.Icc 0 1 ∧
      s ∈ Set.Icc (M : ℝ) (6 * S i - M) ∧ r = ‖iteratedFDeriv ℝ k (ξ i) (t, s)‖}) atTop (𝓝 0)

end ConnectingCylinder

/-- **Statement** (B.11.5 / C.11.3: "we may apply Proposition B.11.1 to conclude that `‖ξ_i‖_{k,2,δ} → 0`,
here using the fact that `δ < 1`"; to be proved): given Proposition B.11.1, a sequence of `J`-holomorphic
necks `u_i` on `[−3 S_i, 3 S_i] × S¹` with `S_i → ∞` whose boundary energies tend to zero (which in
B.11.5 follows from the graph convergence and the decay of the limit on the ends) has corrections with
weighted norms tending to zero, for every weight `δ ≤ μ < 1`.

**This statement is false as written and nothing uses it**: `ξ_i` reads `u_i` at `(t + 3 S_i, s)` while
the weighted norm takes points as `(t, s)` in the other order, and no reference value is subtracted, so
the norm has a zeroth order term (a constant neck `u_i ≡ c ≠ 0` satisfies all hypotheses). The name is
kept because `Targets/AN07B` refers to it. What the paper needs, the centered correction tending to zero,
is demanded pointwise by `GraphToWeightedCorrection` (GluingGerm.lean). -/
def NeckDecayBridgesConvergence : Prop :=
  ∀ n : ℕ, NeckDecayStatement n →
    ∀ (ε : ℝ), 0 < ε → ∀ J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n), ACStructureNear n J ε →
      ∀ μ : ℝ, μ < 1 →
      ∀ u : ℕ → ℝ × ℝ → NeckTarget n, ∀ S : ℕ → ℝ, Tendsto S atTop atTop →
        (∀ i, IsHolomorphicNeck n J (u i)) →
        Tendsto (fun i => neckBoundaryEnergy n (u i) (3 * S i)) atTop (𝓝 0) →
        ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ μ →
          WeightedNormConvergence (fun i => fun p : ℝ × ℝ => u i (p.1 + 3 * S i, p.2)) S k δ

end ImplicitAtlas.Full.AN
end
