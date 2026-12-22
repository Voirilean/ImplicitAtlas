import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-! Pardon B.4–5, C.1.6, C.4 and C.11.1. Weighted operators in the local frames
of SobolevBundle and the real, densely defined asymptotic operator. -/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory Filter
open scoped RealInnerProductSpace Manifold ContDiff

/-- Multiplication on the target by the weight, on the source by its inverse. -/
def weightedConjugate {Ω V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : (Ω → V) → Ω → V) (ρ : Ω → ℝ) (δ : ℝ) (u : Ω → V) (x : Ω) : V :=
  Real.exp (δ * ρ x) • D (fun z => Real.exp (-δ * ρ z) • u z) x

/-- Longitudinal coordinate is component 1, as in endPeriod. -/
inductive CylinderRegion where
  | positive (left : ℝ)
  | negative (right : ℝ)
  | finite (left right : ℝ)

def CylinderRegion.period (r : CylinderRegion) : Set PlaneCoord :=
  {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ match r with
    | .positive a => a ≤ x 1
    | .negative b => x 1 ≤ b
    | .finite a b => a ≤ x 1 ∧ x 1 ≤ b}

def CylinderRegion.distance (r : CylinderRegion) (x : PlaneCoord) : ℝ :=
  match r with
  | .positive a => x 1 - a
  | .negative b => b - x 1
  | .finite a b => min (x 1 - a) (b - x 1)

theorem CylinderRegion.positive_period (N : ℝ) :
    (CylinderRegion.positive N).period = endPeriod N := rfl

/-- (C.4.4), with N = 0 also giving the bubble geometry. Allow S to vary. -/
def neckFamily {P : Type*} (N : ℝ) (S : P → ℝ) (p : P) : CylinderRegion :=
  .finite N (6 * S p - N)

def IsNeckFamily {P : Type*} (N : ℝ) (S : P → ℝ) : Prop :=
  0 ≤ N ∧ ∀ p, N < 3 * S p

/-- Boundary terms in (C.11.3) and the two-ended estimate that follows it.
L and R are the corresponding boundary L² norms. -/
def CylinderRegion.decayBound (r : CylinderRegion) (μ gap s L R : ℝ) : ℝ :=
  match r with
  | .positive a => Real.exp (-μ * gap * (s - a)) * L
  | .negative b => Real.exp (-μ * gap * (b - s)) * R
  | .finite a b =>
    Real.exp (-μ * gap * (s - a)) * L + Real.exp (-μ * gap * (b - s)) * R

section Local
variable {ι A κ : Type*} [Fintype ι]

/-- In (C.4.1–2) use the node value or the central circle average of the
continuous representative. The main ends and necks have no free mode. -/
inductive SourceMode (ι : Type*) where
  | main
  | bubbleEnd (nodeValue : ι → ℝ)
  | bubbleNeck (S : ℝ)

def SourceMode.valid (m : SourceMode ι) (u : PlaneCoord → ι → ℝ) : Prop :=
  match m with
  | .bubbleNeck S => 0 < S ∧ IntegrableOn
      (fun t : ℝ => u !₂[t, 3*S]) (Set.Ioc 0 1)
  | _ => True

def SourceMode.constant (m : SourceMode ι) (u : PlaneCoord → ι → ℝ) : ι → ℝ :=
  match m with
  | .main => 0
  | .bubbleEnd c => c
  | .bubbleNeck S => ∫ t in Set.Ioc (0 : ℝ) 1, u !₂[t, 3*S]

/-- Weight only the difference from the mode. Use on local representatives
satisfying SourceMode.valid. The constant coordinate is retained separately. -/
def splitWeightedSource (m : SourceMode ι) (r : CylinderRegion) (δ : ℝ)
    (u : PlaneCoord → ι → ℝ) : (ι → ℝ) × (PlaneCoord → ι → ℝ) :=
  let c := m.constant u
  (c, fun x => Real.exp (δ * r.distance x) • (u x - c))

theorem splitWeightedSource_recover (m : SourceMode ι) (r : CylinderRegion) (δ : ℝ)
    (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) :
    (splitWeightedSource m r δ u).1 +
      Real.exp (-δ * r.distance x) • (splitWeightedSource m r δ u).2 x = u x := by
  simp only [splitWeightedSource, smul_smul, ← Real.exp_add, neg_mul,
    neg_add_cancel, Real.exp_zero, one_smul, add_sub_cancel]

/-- The full source before conjugation is c plus the inverse-weighted remainder.
The target has no free mode, including on bubble ends. Set c = 0 on main ends.
There is no assertion of smoothness of the minimum at a neck midpoint. -/
def conjugateSection (D : (PlaneCoord → ι → ℝ) → PlaneCoord → κ → ℝ)
    (r : CylinderRegion) (δ : ℝ) (c : ι → ℝ) (u : SectionFamily A ι) (a : A)
    (x : PlaneCoord) : κ → ℝ :=
  Real.exp (δ * r.distance x) •
    D (fun z => c + Real.exp (-δ * r.distance z) • u a z) x

omit [Fintype ι] in
theorem conjugateSection_main (D : (PlaneCoord → ι → ℝ) → PlaneCoord → ι → ℝ)
    (r : CylinderRegion) (δ : ℝ) (u : SectionFamily A ι) (a : A) :
    conjugateSection D r δ 0 u a = weightedConjugate D r.distance δ (u a) := by
  funext x
  simp only [conjugateSection, weightedConjugate, zero_add]

end Local

section Spectrum
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
  (dom : Submodule ℝ H) (A : ↥dom →ₗ[ℝ] H)

/-- Real point spectrum, with the domain inclusion explicit. -/
def endEigenvalues : Set ℝ :=
  {a : ℝ | ∃ v : ↥dom, v.val ≠ 0 ∧ A v = a • v.val}

/-- C.1.6 and C.11.1. The minimum must be attained, and zero is not discarded. -/
def isEndGap (δ : ℝ) : Prop :=
  0 < δ ∧ IsLeast ((fun a : ℝ => |a|) '' endEigenvalues dom A) δ

theorem isEndGap.unique {δ ε : ℝ} (h : isEndGap dom A δ) (k : isEndGap dom A ε) :
    δ = ε := h.2.unique k.2

theorem isEndGap.excludes {δ a : ℝ} (h : isEndGap dom A δ) (ha : |a| < δ) :
    a ∉ endEigenvalues dom A :=
  fun he => (not_le_of_gt ha) (h.2.2 ⟨a, he, rfl⟩)

/-- Weights for C.1.6 with a separate bubble exponent as in C.4. -/
def AdmissibleEndWeights {I : Type*} (gap : I → ℝ) (bubble main : ℝ) : Prop :=
  bubble ∈ Set.Ioo (0 : ℝ) 1 ∧ main ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, main < gap i
end Spectrum

/-- Measure of one period in a periodic orthonormal trivialization. -/
def orbitMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

abbrev OrbitL2 (V : Type) [NormedAddCommGroup V] := Lp V 2 orbitMeasure

section Sobolev
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def orbitInner (u v : OrbitL2 V) : ℝ := ⟪u, v⟫

theorem orbitInner_integral (u v : OrbitL2 V) :
    orbitInner u v = ∫ t, ⟪u t, v t⟫ ∂orbitMeasure :=
  L2.inner_def u v

/-- Periodicity of the test functions enforces equality of endpoint traces. -/
def IsOrbitTest (φ dφ : OrbitL2 V) : Prop :=
  ∃ f : ℝ → V, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
    (∀ᵐ t ∂orbitMeasure, φ t = f t) ∧ (∀ᵐ t ∂orbitMeasure, dφ t = deriv f t)

def IsOrbitDerivative (u w : OrbitL2 V) : Prop :=
  ∀ φ dφ, IsOrbitTest φ dφ → orbitInner w φ = -orbitInner u dφ

/-- Actual first order domain in L², not a norm bound on A. -/
def orbitH1 (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Submodule ℝ (OrbitL2 V) where
  carrier := {u | ∃ w, IsOrbitDerivative u w}
  zero_mem' := by
    refine ⟨0, fun φ dφ _ => ?_⟩
    simp [orbitInner]
  add_mem' := by
    rintro u v ⟨w, hw⟩ ⟨z, hz⟩
    refine ⟨w + z, fun φ dφ h => ?_⟩
    have e := hw φ dφ h
    have f := hz φ dφ h
    simp only [orbitInner, inner_add_left] at e f ⊢
    rw [e, f, neg_add]
  smul_mem' := by
    rintro c u ⟨w, hw⟩
    refine ⟨c • w, fun φ dφ h => ?_⟩
    have e := hw φ dφ h
    simp only [orbitInner, real_inner_smul_left] at e ⊢
    rw [e, mul_neg]

/-- Density is a proof obligation, independent of spectral claims. -/
def OrbitDomainDense (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  Dense (↑(orbitH1 V) : Set (OrbitL2 V))

abbrev OrbitOperator (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  ↥(orbitH1 V) →ₗ[ℝ] OrbitL2 V

/-- Equality of the adjoint graph and the operator graph, including the domain. -/
def OrbitSelfAdjoint (A : OrbitOperator V) : Prop :=
  OrbitDomainDense V ∧ ∀ y z : OrbitL2 V,
    (∀ u : ↥(orbitH1 V), orbitInner (A u) y = orbitInner u.val z) ↔
    ∃ h : y ∈ orbitH1 V, A ⟨y, h⟩ = z

end Sobolev

section Flow
open ImplicitAtlas.Full.AN
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
    {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A periodic orthonormal frame of γ*TM and the germ of the Hamiltonian flow
from time zero. Only its values near ℝ × {γ(0)} are used. The germ can shrink
in space with time. No nondegeneracy or spectral condition is included. -/
structure OrbitFrame (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M)
    (H : ℝ → M → ℝ) (γ : ℝ → M)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  compatible : σ.IsCompatibleWith J
  hSmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H)
  hPeriodic : Function.Periodic H 1
  periodic : Function.Periodic γ 1
  frame : ∀ t, V ≃L[ℝ] TangentSpace I (γ t)
  framePeriodic : ∀ t v, (⟨γ (t+1), frame (t+1) v⟩ : TangentBundle I M) =
    ⟨γ t, frame t v⟩
  frameSmooth : letI := σ.manifold
                ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
                  (fun t => (⟨γ t, frame t v⟩ : TangentBundle I M))
  metric : ∀ t v w, ⟪v, w⟫ = σ.omega (γ t) (frame t v) (J.endo (γ t) (frame t w))
  flow : ℝ → M → M
  region : Set (ℝ × M)
  opened : IsOpen region
  along : ∀ t, (t, γ 0) ∈ region
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry flow) region
  start : ∀ x, (0, x) ∈ region → flow 0 x = x
  trajectory : ∀ t, flow t (γ 0) = γ t
  ode : ∀ t x, (t, x) ∈ region →
    mfderiv 𝓘(ℝ, ℝ) I (fun r => flow r x) t (1 : ℝ) =
      hamiltonianField σ (H t) (flow t x)
  /- Restrict to the flow germ reached from time zero. -/
  segment : ∀ t x, (t, x) ∈ region → ∀ r ∈ Set.uIcc 0 t, (r, x) ∈ region

variable {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
    {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V)

/-- Differential of the Hamiltonian flow, expressed in the moving frame. -/
def OrbitFrame.transport (t : ℝ) : V →L[ℝ] V :=
  (G.frame t).symm.toContinuousLinearMap.comp
    ((mfderiv I I (G.flow t) (γ 0)).comp (G.frame 0).toContinuousLinearMap)

/-- Return map at one period has no fixed nonzero vector. -/
def OrbitFrame.nonDegenerate : Prop :=
  ∀ v, G.transport 1 v = v → v = 0

def OrbitFrame.complex (t : ℝ) (v : V) : V :=
  (G.frame t).symm (J.endo (γ t) (G.frame t v))

/-- L_XH u = P d(P⁻¹ u)/dt = u' - P'P⁻¹ u.
Use a preimage under P, with invertibility an explicit part of the
realization to be proved, rather than presuming a derivative on every L² class. -/
def OrbitFrame.graph (u z : OrbitL2 V) : Prop :=
  ∃ w, IsOrbitDerivative u w ∧ ∀ᵐ t ∂orbitMeasure,
    ∃ v, G.transport t v = u t ∧
      z t = G.complex t (w t - deriv (fun r => G.transport r v) t)

/-- (C.11.1–2), as an exact graph on the weak periodic first-order domain. -/
def OrbitFrame.isAsymptoticOperator (A : OrbitOperator V) : Prop :=
  (∀ t, Function.Bijective (G.transport t)) ∧
  ∀ u : ↥(orbitH1 V), ∀ z, G.graph u.val z ↔ A u = z

theorem OrbitFrame.operator_unique {A B : OrbitOperator V}
    (h : G.isAsymptoticOperator A) (k : G.isAsymptoticOperator B) : A = B := by
  apply LinearMap.ext
  intro u
  exact (h.2 u (B u)).mp ((k.2 u (B u)).mpr rfl)

theorem OrbitFrame.inner_integral (u v : OrbitL2 V) :
    orbitInner u v = ∫ t, σ.omega (γ t) (G.frame t (u t))
      (J.endo (γ t) (G.frame t (v t))) ∂orbitMeasure := by
  rw [orbitInner_integral]
  exact integral_congr_ae (Eventually.of_forall fun t => G.metric t (u t) (v t))

/-- Separate analytic obligations for C.11.1. A rank-zero bundle has no
eigenvalues, so a least magnitude is only requested for positive rank. -/
def OrbitFrame.spectralClaim : Prop :=
  OrbitDomainDense V ∧ ∃ A, G.isAsymptoticOperator A ∧ OrbitSelfAdjoint A ∧
    (Nontrivial V → G.nonDegenerate →
      ∃ gap, isEndGap (orbitH1 V) A gap ∧
        ∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖)

end Flow

/-- B.5.2 states integer spectrum. Use angular period 2π here. In a period-one
coordinate the angular derivative is (2π)⁻¹ d/dt. The zero mode is included. -/
def BubbleSpectrumClaim {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (J : V →ₗ[ℝ] V) : Prop :=
  (∀ v, J (J v) = -v) →
  ∃ A : OrbitOperator V, (∀ u : ↥(orbitH1 V), ∀ z : OrbitL2 V, A u = z ↔
    ∃ w, IsOrbitDerivative u.val w ∧
      ∀ᵐ t ∂orbitMeasure, z t = (2 * Real.pi)⁻¹ • J (w t)) ∧
    endEigenvalues (orbitH1 V) A = Set.range (fun n : ℤ => (n : ℝ))

end ImplicitAtlas.Full.EL
end
