import ImplicitAtlas.Specs.Full.AN.NeckDecay
import ImplicitAtlas.Specs.Full.AN.BasedSection

/-! Pardon B.10–12 and C.10–12. The chart takes values in the moduli
space with its graph topology. No topology on a disjoint union of the
moving weighted spaces, equivariance or smooth transitions are used. -/
noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter Topology

/-- B.10.3. y is measured in a real chart of the stratum. -/
abbrev GWChartParameters (d m : ℕ) := (Fin d → ℂ) × (Fin m → ℝ)

/-- C.2.1, in the tuple order of C.10.4. The subspace topologies encode
both the forced breaks and the face conditions on the transverse slices.
The base w is the tuple of original slice intersections. -/
abbrev FloerChartParameters (d m : ℕ) {n k : ℕ} {Orbit : Fin (n+1) → Type}
    {path : FloerMorsePath n k} {γ : ∀ i : Fin (k+1), Orbit (path.vertex i)}
    {st : FloerStratum n Orbit} (D : FloerMorseDeformation Orbit path γ st) :=
  ((Fin d → ℂ) × ↥D.breakParams) ×
    ((i : path.Nonconstant) → ↥(D.sliceWithin i)) × (Fin m → ℝ)

section Charts
variable {P W Y U E M : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : P → GluingFiber) (F₀ : W → Y)
  (pre : ∀ p, BasedDirections F₀ → (f p).X)
  (T : ∀ p, (f p).H →L[ℝ] (f p).X) (r : GluingReadout f U E)
  (E' : Submodule ℝ E) (coef : W →L[ℝ] E)

/-- Only the germ where the exponential solves the equation and the marks
are determined is used. The output is in the moduli space, not the full
ambient product. An extension of the readout outside the germ is immaterial. -/
def gluingGerm (realize : P × U × E → M) : P × BasedDirections F₀ → M :=
  realize ∘ gluingMap f F₀ pre T r

/-- Both projections use absolute coefficient coordinates. Subtracting
the same class of e₀ on both sides gives the centered version. -/
def sourceGluingProjection (e₀ : E) (q : P × BasedDirections F₀) : P × (E ⧸ E') :=
  (q.1, E'.mkQ (e₀ + coef q.2.val))

def moduliGluingProjection (view : M → P × U × E) (x : M) : P × (E ⧸ E') :=
  ((view x).1, E'.mkQ (view x).2.2)

/-- AN04 regularity at the solution, using the local section and coefficient
component in the chart centered at each point, not the preglued derivative. -/
def gluingRegularSet [FiniteDimensional ℝ E] (atPoint : M → GluingFiber)
    (component : ∀ x, (atPoint x).X →L[ℝ] E) : Set M :=
  letI : IsClosed (E' : Set E) := E'.closed_of_finiteDimensional
  {x : M | jointRegular (Z := E ⧸ E') (atPoint x).F (perturbationProjection (component x) E')}

variable [TopologicalSpace P] [TopologicalSpace M]

/-- The geometric assertions B.10.2–4, B.11.5 / C.10.2–4, C.11.3
for a given graph-valued readout. These are obligations, not data of a
gluing family. The base point includes the original marked points. -/
def GluingMapAssertions (g : P × BasedDirections F₀ → M) (p₀ : P) (x₀ : M)
    (reg : Set M) : Prop :=
  g (p₀, 0) = x₀ ∧ MapsNeighborhoodInto g (p₀, 0) reg ∧
  InjectiveOnNeighborhood g (p₀, 0) ∧
  (∃ O : Set (P × BasedDirections F₀), IsOpen O ∧ (p₀, 0) ∈ O ∧ ContinuousOn g O) ∧
  CoversNeighborhoods g (p₀, 0)

/-- The conclusion to establish for each geometric realization, with
P = GWChartParameters or FloerChartParameters and the regular locus
computed at points of M. -/
def GluingGermStatement [FiniteDimensional ℝ E] (realize : P × U × E → M)
    (view : M → P × U × E) (p₀ : P) (x₀ : M) (atPoint : M → GluingFiber)
    (component : ∀ x, (atPoint x).X →L[ℝ] E) : Prop :=
  projectedChart (gluingGerm f F₀ pre T r realize) (p₀, 0) x₀
    (gluingRegularSet E' atPoint component)
    (sourceGluingProjection F₀ E' coef r.e₀) (moduliGluingProjection E' view)

/-- B.11.21–22 and C.11.3. The premise uses the graph topology of M.
The conclusion concerns the *difference* from the pregluing, represented
in exponential coordinates in the moving weighted spaces. It also records
the coefficient and local equation. No estimate for the uncentered maps
themselves in a growing weighted norm is implied. -/
def GraphToWeightedCorrection (view : M → P × U × E) (x₀ : M) : Prop :=
  ∀ x : ℕ → M, Tendsto x atTop (𝓝 x₀) →
    ∃ ξ : ∀ i, (f (view (x i)).1).X,
      Tendsto (fun i => ‖ξ i‖) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, let p := (view (x i)).1;
                      (view (x i)).2 = (r.exp p (ξ i), r.e₀ + r.proj p (ξ i)) ∧
                      (f p).F (ξ i) = 0
end Charts

/-! B.11.1. On the finite neck the equation is needed only there, and
the estimates are for derivatives of positive order. A nonzero constant
map has boundary energy zero. The k = 0 estimate is for a centered
difference in the argument of B.11.5, not for u without a subtraction. -/
def bubbleNeckDomain (R : ℝ) : Set (ℝ × ℝ) := {z | |z.1| ≤ R}

/-- Euclidean unit ball in the pair of real coordinate blocks. -/
def bubbleUnitBall (n : ℕ) : Set (NeckTarget n) :=
  {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < 1}

def BubbleStructureNear (n : ℕ) (J : NeckTarget n → NeckTarget n →L[ℝ] NeckTarget n)
    (ε : ℝ) : Prop :=
  ContDiffOn ℝ ⊤ J (bubbleUnitBall n) ∧
  ∀ x ∈ bubbleUnitBall n, (∀ v, J x (J x v) = -v) ∧
    ‖J x - Jstd n‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 1 J x‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 2 J x‖ ≤ ε

def HolomorphicOnBubbleNeck (n : ℕ) (J : NeckTarget n → NeckTarget n →L[ℝ] NeckTarget n)
    (R : ℝ) (u : ℝ × ℝ → NeckTarget n) : Prop :=
  (∀ z ∈ bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z) ∧
    ∀ s t : ℝ, |s| ≤ R → u (s,t+1) = u (s,t) ∧ u (s,t) ∈ bubbleUnitBall n ∧
      fderiv ℝ u (s,t) (0,1) = J (u (s,t)) (fderiv ℝ u (s,t) (1,0))

/-- B.11.1–2. The constants for order k+1 may depend on a C^(k+1)
bound for J. The circle coordinate is periodic as in neckBoundaryEnergy.
Use smooth extensions across the ends to evaluate the boundary energy. -/
def BubbleNeckEstimate (n : ℕ) : Prop :=
  ∀ μ < (1 : ℝ), ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∀ B : ℝ, 0 < B →
    ∃ c : ℝ, 0 < c ∧ ∀ J : NeckTarget n → NeckTarget n →L[ℝ] NeckTarget n,
      BubbleStructureNear n J ε →
      (∀ j ≤ k + 1, ∀ x ∈ bubbleUnitBall n, ‖iteratedFDeriv ℝ j J x‖ ≤ B) →
      ∀ R : ℝ, 1 ≤ R → ∀ u : ℝ × ℝ → NeckTarget n, HolomorphicOnBubbleNeck n J R u →
        neckBoundaryEnergy n u R < ε → ∀ s t : ℝ, |s| ≤ R - 1 →
          ‖iteratedFDeriv ℝ (k+1) u (s,t)‖ ≤
            c * Real.exp (μ * (|s| - R)) * Real.sqrt (neckBoundaryEnergy n u R)

section Cylinder
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- C.11.1–2 in a unitary frame. Record both the variational gap
and the fact that it is the magnitude of a genuine eigenvalue. -/
def LeastAbsoluteEigenvalue (J Γ : ℝ → V →L[ℝ] V) (δ : ℝ) : Prop :=
  let eigen := fun a : ℝ => ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ ξ ≠ 0 ∧
    asymptoticOperator J Γ ξ = a • ξ
  δ = asymptoticGap J Γ ∧ IsLeast (abs '' {a | eigen a}) δ

/-- C.11.4 for a section on precisely the specified interval. The
nonlinear bundle maps on γ*TM depend on t and the fiber, not on s. -/
def SmallCylinder (J Γ : ℝ → V →L[ℝ] V) (A : ℝ → V → V →L[ℝ] V)
    (Q : ℝ → V → V) (ε : ℝ) (I : Set ℝ) (ξ : ℝ × ℝ → V) : Prop :=
  (∀ t s : ℝ, s ∈ I → ContDiffAt ℝ ⊤ ξ (t,s)) ∧
  ∀ t s : ℝ, s ∈ I → ξ (t+1,s) = ξ (t,s) ∧ ‖ξ (t,s)‖ < ε ∧
    fderiv ℝ ξ (t,s) (0,1) + J t (covariantDerivative Γ ξ t s) +
      A t (ξ (t,s)) (covariantDerivative Γ ξ t s) + Q t (ξ (t,s)) = 0

/-- C.11.1 for the data supplied by a nondegenerate orbit and its
exponential equation. The single smallness threshold works in all orders. -/
def FloerEndEstimate (J Γ : ℝ → V →L[ℝ] V) (A : ℝ → V → V →L[ℝ] V)
    (Q : ℝ → V → V) : Prop :=
  NonDegenerate J Γ →
  (∀ ξ η : ℝ → V, PeriodicSmooth ξ → PeriodicSmooth η →
    (∫ t in Set.Icc 0 1, @inner ℝ _ _ (asymptoticOperator J Γ ξ t) (η t)) =
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (asymptoticOperator J Γ η t)) ∧
  (∀ t, A t 0 = 0 ∧ Q t 0 = 0 ∧ fderiv ℝ (Q t) 0 = 0) ∧
  ∃ δ : ℝ, 0 < δ ∧ LeastAbsoluteEigenvalue J Γ δ ∧
    ∀ μ < (1 : ℝ), ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℕ → ℝ,
      (∀ ξ, SmallCylinder J Γ A Q ε (Set.Ici 0) ξ → ∀ k, HasHalfLineDecay ξ μ δ k (c k)) ∧
      (∀ ξ, SmallCylinder J Γ A Q ε (Set.Iic 0) ξ → ∀ k, HasNegativeHalfLineDecay ξ μ δ k (c k)) ∧
      (∀ N : ℝ, 0 < N → ∀ ξ, SmallCylinder J Γ A Q ε (Set.Icc 0 N) ξ →
        ∀ k, HasIntervalDecay ξ μ δ k (c k) N)
end Cylinder
end ImplicitAtlas.Full.AN
end
