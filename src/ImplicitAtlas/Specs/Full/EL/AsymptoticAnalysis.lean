import ImplicitAtlas.Specs.Full.EL.EndSpectrum

/-! End spectra and the local estimates of Pardon, Lemma B.5.2, C.1.6 and
Proposition C.11.1 through Lemma C.11.2.  All analytic assertions below are
separate obligations on the geometric objects. -/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory ImplicitAtlas.Full.AN
open scoped ContDiff Manifold RealInnerProductSpace

section Bubbles
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Period-one realization of the angular operator from B.5.2. -/
def IsAngularOperator (J : V →ₗ[ℝ] V) (A : OrbitOperator V) : Prop :=
  ∀ u : ↥(orbitH1 V), ∀ z : OrbitL2 V, A u = z ↔
    ∃ w, IsOrbitDerivative u.val w ∧
      ∀ᵐ t ∂orbitMeasure, z t = (2 * Real.pi)⁻¹ • J (w t)

/-- The constant mode must be split off before weighting bubble sections.
A general complex structure need not be orthogonal for the chosen metric. -/
def AngularModes (J : V →ₗ[ℝ] V) : Prop :=
  (∀ v, J (J v) = -v) →
  ∃ A : OrbitOperator V, IsAngularOperator J A ∧
    endEigenvalues (orbitH1 V) A = Set.range (fun n : ℤ => (n : ℝ)) ∧
    (∀ u : ↥(orbitH1 V), A u = 0 ↔ ∃ c : V, ∀ᵐ t ∂orbitMeasure, u.val t = c) ∧
    ((∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) → OrbitSelfAdjoint A)

theorem angularModes_spectrum [FiniteDimensional ℝ V] [Nontrivial V]
    {J : V →ₗ[ℝ] V} (h : AngularModes J) : BubbleSpectrumClaim J := by
  intro hJ
  obtain ⟨A, hA, hz, _⟩ := h hJ
  exact ⟨A, hA, hz⟩

/-- Both signs of a nonzero subunit weight avoid the integer spectrum. -/
theorem angular_weight_exclusion {A : OrbitOperator V}
    (hA : endEigenvalues (orbitH1 V) A = Set.range (fun n : ℤ => (n : ℝ)))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    δ ∉ endEigenvalues (orbitH1 V) A ∧ -δ ∉ endEigenvalues (orbitH1 V) A := by
  rw [hA]
  have h : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    rintro ⟨n, rfl⟩
    change (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 at hδ
    have hp : 0 < n := by exact_mod_cast hδ.1
    have hl : n < 1 := by exact_mod_cast hδ.2
    omega
  refine ⟨h, ?_⟩
  rintro ⟨n, hn⟩
  exact h ⟨-n, by simp [hn]⟩

theorem main_weight_exclusion {H : Type} [AddCommGroup H] [Module ℝ H]
    {dom : Submodule ℝ H} {A : ↥dom →ₗ[ℝ] H} {gap δ : ℝ}
    (h : isEndGap dom A gap) (hd : 0 < δ) (hg : δ < gap) :
    δ ∉ endEigenvalues dom A ∧ -δ ∉ endEigenvalues dom A := by
  have h1 : |δ| < gap := by rwa [abs_of_pos hd]
  have h2 : |-δ| < gap := by rwa [abs_neg]
  exact ⟨isEndGap.excludes dom A h h1, isEndGap.excludes dom A h h2⟩

/-- C.1.6. A single weight works on every end of a finite list, even if
the list is empty. -/
theorem common_end_weight {ι : Type} [Fintype ι] (gap : ι → ℝ)
    (hg : ∀ i, 0 < gap i) : ∃ δ, AdmissibleEndWeights gap δ δ := by
  classical
  have aux (s : Finset ι) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i ∈ s, t < gap i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht, ht', hs⟩ := ih
      refine ⟨min t (gap i / 2), lt_min ht (half_pos (hg i)),
        lt_of_le_of_lt (min_le_left _ _) ht', ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hg _))
      · exact lt_of_le_of_lt (min_le_left _ _) (hs j h)
  obtain ⟨t, ht, ht', hs⟩ := aux Finset.univ
  exact ⟨t, ⟨ht, ht'⟩, ⟨ht, ht'⟩, fun i => hs i (Finset.mem_univ _)⟩
end Bubbles

/-- Closed strip on the universal cover, with no artificial cut at t = 0. -/
def cylinderDomain : CylinderRegion → Set PlaneCoord
  | .positive a => {x | a ≤ x 1}
  | .negative b => {x | x 1 ≤ b}
  | .finite a b => {x | a ≤ x 1 ∧ x 1 ≤ b}

section Floer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
    {M : Type} [TopologicalSpace M] [ChartedSpace F M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
    {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V)

/-- The properties of exp along the orbit used in C.11: a smooth periodic
family of exponential coordinates with vertical differential the given
frame at zero. Values outside the common ball play no role. -/
def OrbitFrame.IsExpChart (e : ℝ → V → M) (ρ : ℝ) : Prop :=
  0 < ρ ∧ Function.Periodic e 1 ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e)
    {p | ‖p.2‖ < ρ} ∧
  ∀ t, e t 0 = γ t ∧ Set.InjOn (e t) (Metric.ball 0 ρ) ∧
    ∀ v, (⟨e t 0, mfderiv 𝓘(ℝ, V) I (e t) 0 v⟩ : TangentBundle I M) =
      ⟨γ t, G.frame t v⟩

def cylinderMap (e : ℝ → V → M) (ξ : PlaneCoord → V) (x : PlaneCoord) : M :=
  e (x 0) (ξ x)

/-- The equation in the proof of C.11.1, p.188. Component 0 is time,
component 1 the longitudinal variable. -/
def FloerCylinderEquation (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M)
    (H : ℝ → M → ℝ) (u : PlaneCoord → M) (x : PlaneCoord) : Prop :=
  let du := mfderiv 𝓘(ℝ, PlaneCoord) I u x
  du (planeDir 1) + J.endo (u x) (du (planeDir 0) - hamiltonianField σ (H (x 0)) (u x)) = 0

def SmallFloerCylinder (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M)
    (H : ℝ → M → ℝ) (e : ℝ → V → M) (r : CylinderRegion) (ε : ℝ)
    (ξ : PlaneCoord → V) : Prop :=
  let U := cylinderDomain r
  ContinuousOn ξ U ∧ ContDiffOn ℝ ∞ ξ (interior U) ∧
    (∀ x ∈ U, ξ (x + planeDir 0) = ξ x ∧ ‖ξ x‖ < ε) ∧
    ∀ x ∈ interior U, FloerCylinderEquation σ J H (cylinderMap e ξ) x

/-- Square root of (C.11.5) in the orthonormal frame. -/
def circleNorm (ξ : PlaneCoord → V) (s : ℝ) : ℝ :=
  Real.sqrt (∫ t : ℝ, ‖ξ !₂[t,s]‖ ^ 2 ∂orbitMeasure)

def endpointNorms (r : CylinderRegion) (ξ : PlaneCoord → V) : ℝ × ℝ :=
  match r with
  | .positive a => (circleNorm ξ a, 0)
  | .negative b => (0, circleNorm ξ b)
  | .finite a b => (circleNorm ξ a, circleNorm ξ b)

def DecayOn (r : CylinderRegion) (ξ : PlaneCoord → V) (μ gap : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x → ∀ k : ℕ,
    ‖iteratedFDeriv ℝ k ξ x‖ ≤ C k *
      r.decayBound μ gap (x 1) (endpointNorms r ξ).1 (endpointNorms r ξ).2

/-- Proposition C.11.1. No asymptotic convergence is imposed on the half
cylinders. The same smallness threshold and constants work for every length. -/
def OrbitFrame.decayClaim : Prop :=
  G.nonDegenerate → ∀ (A : OrbitOperator V) (gap : ℝ),
    G.isAsymptoticOperator A → isEndGap (orbitH1 V) A gap →
    ∀ (e : ℝ → V → M) (ρ : ℝ), G.IsExpChart e ρ → ∀ μ : ℝ, μ < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
      ∀ ξ, SmallFloerCylinder σ J H e r ε ξ → DecayOn r ξ μ gap C

/-- The finite-cylinder case, with both boundary terms explicit. -/
theorem decayOn_finite {ξ : PlaneCoord → V} {μ gap N : ℝ} {C : ℕ → ℝ}
    (h : DecayOn (.finite 0 N) ξ μ gap C) {x : PlaneCoord}
    (hl : 1 ≤ x 1) (hr : x 1 ≤ N - 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k ξ x‖ ≤ C k *
      (Real.exp (-μ * gap * x 1) * circleNorm ξ 0 +
       Real.exp (-μ * gap * (N - x 1)) * circleNorm ξ N) := by
  have hd : 1 ≤ (CylinderRegion.finite 0 N).distance x :=
    le_min (by linarith) (by linarith)
  simpa [CylinderRegion.decayBound, endpointNorms] using
    h x ⟨by linarith, by linarith⟩ hd k
end Floer

/-! C.11.2. Evaluate at the centre of the square, as required by the
interior cutoffs used on p.191. A corner estimate would require additional
boundary conditions. -/
def localSquare : Set PlaneCoord :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

def localCentre : PlaneCoord := !₂[(1 : ℝ)/2, (1 : ℝ)/2]

theorem localCentre_interior : localCentre ∈ interior localSquare := by
  let U := {x : PlaneCoord | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  have hu : IsOpen U :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : PlaneCoord => x 0))).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : PlaneCoord => x 1)))
  have hsub : U ⊆ localSquare := fun _ hx =>
    ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩
  apply interior_maximal hsub hu
  norm_num [U, localCentre]

abbrev BallModel (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

section InteriorEstimate
variable {n : ℕ}
    (j : BallModel n → BallModel n →L[ℝ] BallModel n) (u : PlaneCoord → BallModel n)

def IsUnitBallStructure : Prop :=
  ContDiffOn ℝ ∞ j (Metric.ball 0 1) ∧
  ∀ z ∈ Metric.ball (0 : BallModel n) 1, ∀ v, j z (j z v) = -v

def IsLocalDisc : Prop :=
  (∀ x ∈ localSquare, ContDiffAt ℝ ∞ u x) ∧
  Set.MapsTo u localSquare (Metric.ball 0 1) ∧
  ∀ x ∈ interior localSquare,
    fderiv ℝ u x (planeDir 0) + j (u x) (fderiv ℝ u x (planeDir 1)) = 0

def LocalDiscBounds (l : ℕ) (B : ℝ) : Prop :=
  ∀ m ≤ l, (∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) ∧
    ∀ x ∈ localSquare, ‖iteratedFDeriv ℝ m u x‖ ≤ B

/-- Both maps are tested against the same J, as in (C.11.11–12).
Only the reference map and J enter the prescribed derivative bounds. -/
def DiscInteriorEstimate (ε C : ℝ) (k : ℕ) : Prop :=
  ∀ ξ : PlaneCoord → BallModel n, (∀ x ∈ localSquare, ‖ξ x‖ < ε) →
    IsLocalDisc j (u + ξ) →
    ‖iteratedFDeriv ℝ k ξ localCentre‖ ≤
      C * Real.sqrt (∫ x in localSquare, ‖ξ x‖ ^ 2)
end InteriorEstimate

/-- C.11.2. The smallness threshold uses only a fixed finite jet, even
when the estimate is subsequently applied to derivatives of arbitrary order.
The constants use the (possibly larger) indicated jet bounds. -/
def InteriorEstimateClaim : Prop :=
  ∃ l₀ : ℕ, ∃ l : ℕ → ℕ, (∀ k, l₀ ≤ l k) ∧
    ∀ n : ℕ, ∀ B₀ : ℝ, 0 < B₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∀ B : ℝ, B₀ ≤ B →
        ∃ C : ℝ, 0 < C ∧
          ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
            (u : PlaneCoord → BallModel n), IsUnitBallStructure j → IsLocalDisc j u →
            LocalDiscBounds j u l₀ B₀ → LocalDiscBounds j u (l k) B →
            DiscInteriorEstimate j u ε C k

/-- Smooth boundaryless geometry. The density, graph realization and
self-adjointness conclusions are required even at rank zero, whereas
spectral minima are requested only at positive rank, as in EndSpectrum.
The exponential coordinates are quantified after the geometry. -/
def MainEndAnalysis : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F),
    Set.range I = Set.univ →
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M]
      [SecondCountableTopology M]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
      {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V),
      G.spectralClaim ∧ (∃ e ρ, G.IsExpChart e ρ) ∧ (Nontrivial V → G.decayClaim)

/-- Analytic statements to be proved for the Fredholm package. -/
def AsymptoticAnalysis : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (J : V →ₗ[ℝ] V), AngularModes J) ∧
  MainEndAnalysis ∧ InteriorEstimateClaim

theorem bubbleSpectrum_of_analysis (h : AsymptoticAnalysis) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (J : V →ₗ[ℝ] V) : BubbleSpectrumClaim J :=
  angularModes_spectrum (h.1 J)

section Consequences

theorem decayOn_positive {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ξ : PlaneCoord → V} {μ gap : ℝ} {C : ℕ → ℝ}
    (h : DecayOn (.positive 0) ξ μ gap C) {x : PlaneCoord}
    (hl : 1 ≤ x 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k ξ x‖ ≤ C k * (Real.exp (-μ * gap * x 1) * circleNorm ξ 0) := by
  have hd : 1 ≤ (CylinderRegion.positive 0).distance x := by
    simpa [CylinderRegion.distance] using hl
  have hx : x ∈ cylinderDomain (.positive 0) := show 0 ≤ x 1 by linarith
  simpa [CylinderRegion.decayBound, endpointNorms] using h x hx hd k

theorem decayOn_negative {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ξ : PlaneCoord → V} {μ gap : ℝ} {C : ℕ → ℝ}
    (h : DecayOn (.negative 0) ξ μ gap C) {x : PlaneCoord}
    (hr : x 1 ≤ -1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k ξ x‖ ≤ C k * (Real.exp (-μ * gap * (-x 1)) * circleNorm ξ 0) := by
  have hd : 1 ≤ (CylinderRegion.negative 0).distance x := by
    change 1 ≤ 0 - x 1
    linarith
  have hx : x ∈ cylinderDomain (.negative 0) := show x 1 ≤ 0 by linarith
  simpa [CylinderRegion.decayBound, endpointNorms] using h x hx hd k

/-- The gap selected from the actual operator works simultaneously for
all three regions, without choosing any operator or eigenvalue as input. -/
theorem decay_of_analysis (h : AsymptoticAnalysis)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
    (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M]
    [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
    {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) :
    ∃ (A : OrbitOperator V) (gap : ℝ), G.isAsymptoticOperator A ∧
      OrbitSelfAdjoint A ∧ isEndGap (orbitH1 V) A gap ∧
      (∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖) ∧
      ∀ (e : ℝ → V → M) (ρ : ℝ), G.IsExpChart e ρ → ∀ μ : ℝ, μ < 1 →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
        ∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
        ∀ ξ, SmallFloerCylinder σ J H e r ε ξ → DecayOn r ξ μ gap C := by
  obtain ⟨⟨_, A, hA, hs, hmin⟩, _, hd⟩ := h.2.1 I hI G
  obtain ⟨gap, hg, hi⟩ := hmin inferInstance hG
  exact ⟨A, gap, hA, hs, hg, hi, hd inferInstance hG A gap hA hg⟩
end Consequences

end ImplicitAtlas.Full.EL
end
