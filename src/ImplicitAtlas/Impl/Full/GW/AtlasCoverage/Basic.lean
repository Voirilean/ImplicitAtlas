import ImplicitAtlas.Specs.Full.GW.VerticalRegularity

/-!
# Domain stabilization, the linearized operator and covering data (card GW07)

Pardon, arXiv:1309.2370v6, §9.2, pp.98–100: transverse slices (Lemma 9.2.7), domain
stabilization (Lemma 9.2.8), the linearized operator on node matched sections (9.2.7), the
finite dimensional perturbation (9.2.8) supported away from nodes and marks, its group ring
extension and the pointwise covering statement in the proof of Lemma 9.2.9.

Every `def … : Prop` below is a statement still to be proved. Nothing is assumed.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

universe u v w

/-! ### Surjectivity onto a cokernel -/

section Linear
variable {U E Y : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup Y] [Module ℝ Y]

/-- `L` is surjective onto the cokernel of `D`, as in (9.2.8). -/
def hitsCokernel (D : U →ₗ[ℝ] Y) (L : E →ₗ[ℝ] Y) : Prop :=
  Function.Surjective ((LinearMap.range D).mkQ ∘ₗ L)

theorem hitsCokernel_iff (D : U →ₗ[ℝ] Y) (L : E →ₗ[ℝ] Y) :
    hitsCokernel D L ↔ Function.Surjective (fun p : U × E => D p.1 + L p.2) := by
  constructor
  · intro h y
    obtain ⟨e, he⟩ := h (Submodule.Quotient.mk y)
    have hm : y - L e ∈ LinearMap.range D := by
      apply (Submodule.Quotient.eq _).mp
      exact he.symm
    obtain ⟨x, hx⟩ := hm
    refine ⟨(x, e), ?_⟩
    change D x + L e = y
    rw [hx, sub_add_cancel]
  · intro h q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range D) q
    obtain ⟨⟨x, e⟩, he⟩ := h y
    refine ⟨e, ?_⟩
    change Submodule.Quotient.mk (L e) = Submodule.Quotient.mk y
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-x, ?_⟩
    change D x + L e = y at he
    rw [map_neg, ← he]
    abel

end Linear

/-- The union of the images of the regular zeros, the right side of (9.2.6). The empty index
set is allowed. -/
def regularImage {A : Type u} {M : Type v} {Z : Finset A → Type w} (forget : ∀ I, Z I → M)
    (reg : ∀ I, Set (Z I)) : Set M :=
  ⋃ I : Finset A, forget I '' reg I

/-! ### Lemma 9.2.7: transverse slices -/

section Slices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type} [TopologicalSpace N] [ChartedSpace F N]

/-- An adapted chart at `x` for a codimension `k` submanifold `D` with boundary `bd`. -/
def IsSliceChart (k : ℕ) (D bd : Set M) (x : M) (c : PartialHomeomorph M E)
    (p : E →L[ℝ] (Fin k → ℝ)) : Prop :=
  c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ x ∈ c.source ∧ Function.Surjective p ∧
    ((x ∉ bd ∧ ∀ y ∈ c.source, (y ∈ D ↔ p (c y) = 0) ∧ y ∉ bd) ∨
      (x ∈ bd ∧ ∃ t : E →L[ℝ] ℝ, (∃ w, p w = 0 ∧ t w = 1) ∧
        ∀ y ∈ c.source, (y ∈ D ↔ p (c y) = 0 ∧ 0 ≤ t (c y)) ∧
          (y ∈ bd ↔ p (c y) = 0 ∧ t (c y) = 0)))

/-- A codimension `k` submanifold with boundary. -/
def IsSliceSubmanifold (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) (D bd : Set M) : Prop :=
  bd ⊆ D ∧ ∀ x ∈ D, ∃ (c : PartialHomeomorph M E) (p : E →L[ℝ] (Fin k → ℝ)),
    IsSliceChart k D bd x c p

/-- Transversality of `f` to the slice: the normal coordinates have surjective derivative. -/
def TransverseToSlice (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M N : Type} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : N → M) (k : ℕ) (D bd : Set M) : Prop :=
  ∀ y, f y ∈ D → ∃ (c : PartialHomeomorph M E) (p : E →L[ℝ] (Fin k → ℝ)),
    IsSliceChart k D bd (f y) c p ∧
      Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Fin k → ℝ) (fun z => p (c (f z))) y)

/-- **Lemma 9.2.7.** Through points arbitrarily close to an immersive point there is a
transverse codimension `a` slice inside any neighbourhood of the image point. -/
def TransverseSliceStatement : Prop :=
  ∀ (a b : ℕ) (N M : Type) [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin a)) N] [ChartedSpace (EuclideanSpace ℝ (Fin b)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ M] [T2Space N] [T2Space M]
    [SecondCountableTopology N], a ≤ b →
    ∀ f : N → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ f →
    ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) f q) →
    ∀ U ∈ nhds (f q), ∀ O ∈ nhds q, ∃ D bd : Set M,
      IsSliceSubmanifold (EuclideanSpace ℝ (Fin b)) a D bd ∧ D ⊆ U ∧
        TransverseToSlice (EuclideanSpace ℝ (Fin b)) (EuclideanSpace ℝ (Fin a)) f a D bd ∧
        ∃ y ∈ O, f y ∈ D

end Slices

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-! ### Lemma 9.2.8: domain stabilization -/

/-- **Lemma 9.2.8.** A compact codimension two divisor meets the stable map transversally and
adding the intersection points as marks makes the domain stable. -/
def DomainStabilization (a : StableMap J β g n) : Prop :=
  ∃ D : IncidenceDivisor V X, ∃ r : ℕ, MeetsExactly D a.domain a.u r ∧
    ∀ e : ↥(a.u ⁻¹' D.carrier) ≃ Fin r,
      ∃ h : legalMarks a.domain.curve.ν (Fin.append a.domain.mark fun i => (e.symm i).val),
        (MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
          (Fin.append a.domain.mark fun i => (e.symm i).val) h a.domain.genus_eq).IsStable

/-! ### (9.2.7)–(9.2.8): the linearized operator on node matched sections -/

/-- The empty family of thickening data. -/
def noData : Empty → ThickeningDatum g n atlas J := fun i => i.elim

/-- A stable map viewed as an `∅`-thickened map. -/
def unthickened (a : StableMap J β g n) :
    ThickenedMap J β (noData (g := g) (n := n) (atlas := atlas) (J := J)) :=
  (stableToEmpty a).1

section Operator
variable {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  (a : ThickenedMap J β α)

/-- Smooth sections of `u^*TX` over the curve. Matching at the nodes is built in, because a
direction is a function on `C` rather than on the normalization. -/
def SmoothDirection (v : Vertical.Directions a) : Prop :=
  ∃ H : Vertical.Cover a, ∀ i j, ContDiffOn ℝ ∞ (H.source v i j) (H.core i)

/-- Smooth anti linear one forms on the normalization with values in `u^*TX`. -/
def SmoothForm (η : NormalizedSections J a.domain a.u) : Prop :=
  Vertical.Form a η ∧
    ∃ H : Vertical.Cover a, ∀ l i j, ContDiffOn ℝ ∞ (H.target η l i j) (H.core i)

/-- The perturbation vanishes near the preimage of all nodes and marked points. -/
def SupportedAway {m : ℕ}
    (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u) : Prop :=
  ∃ O : Set a.domain.curve.N, IsOpen O ∧
    a.domain.curve.ν ⁻¹' specialPoints a.domain ⊆ O ∧ ∀ e, ∀ z ∈ O, lam e z = 0

/-- A finite dimensional perturbation `λ̃₀ : E₀ → C^∞` as in (9.2.8), with `E₀ = ℝ^m`. -/
def IsPerturbation {m : ℕ}
    (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u) : Prop :=
  (∀ e, SmoothForm a (lam e)) ∧ SupportedAway a lam

variable {a} {k : ℕ} {p : ℝ} {M : Vertical.Model a k p}

/-- The transported `∂̄` of the map moved along a direction. -/
def dbarAlong (c : Vertical.Coordinates M) (v : Vertical.Directions a) (t : ℝ) :
    NormalizedSections J a.domain a.u :=
  fun z w =>
    c.transport (a.u (a.domain.curve.ν z)) (t • v (a.domain.curve.ν z))
      (normalizedDbar J a.domain.curve.surface a.domain.curve.ν
        (fun x => c.exp (a.u x) (t • v x)) z w)

/-- `D∂̄(u, ·)` on sections, (9.2.7): the pointwise derivative at zero. -/
def linearizedDbar (c : Vertical.Coordinates M) (v : Vertical.Directions a) :
    NormalizedSections J a.domain a.u :=
  fun z w => deriv (fun t : ℝ => (show V from dbarAlong c v t z w)) 0

/-- Condition (i) after (9.2.8): surjectivity onto the cokernel on smooth sections. -/
def HitsSmoothCokernel {m : ℕ} (c : Vertical.Coordinates M)
    (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u) : Prop :=
  ∀ η, SmoothForm a η → ∃ v, SmoothDirection a v ∧ ∃ e, η = linearizedDbar c v + lam e

end Operator

/-- The range of Sobolev exponents used for the cokernel comparison. The chart models of GW06
need `(k - 1) p > 2` because of the moving identifications (9.2.3), which is not required for
the linear operator. -/
def AdmissibleExponents (k : ℕ) (p : ℝ) : Prop := 1 ≤ k ∧ 1 < p ∧ 2 < (k : ℝ) * p

section Sobolev
variable {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (H : Vertical.Cover a) (k : ℕ) (p : ℝ)

/-- Node matched sections of class `W^{k,p}`, with their continuous representative. -/
def SobolevDirection (v : Vertical.Directions a) : Prop :=
  ∀ i j, EL.IsChartSobolev (H.core i) k (ENNReal.ofReal p) (H.source v i j) ∧
    ContinuousOn (H.source v i j) (H.core i)

/-- Anti linear forms of class `W^{k-1,p}`; no continuity, since `k = 1` is allowed. -/
def SobolevForm (η : NormalizedSections J a.domain a.u) : Prop :=
  Vertical.Form a η ∧
    ∀ l i j, EL.IsChartSobolev (H.core i) (k - 1) (ENNReal.ofReal p) (H.target η l i j)

def directionNorm (v : Vertical.Directions a) : ℝ := H.norm k p (H.source v)

def formNorm (η : NormalizedSections J a.domain a.u) : ℝ :=
  ∑ l, H.norm (k - 1) p (H.target η l)

variable {k₀ : ℕ} {p₀ : ℝ} {M : Vertical.Model a k₀ p₀} (c : Vertical.Coordinates M)

/-- The graph of the bounded operator `D∂̄ : W^{k,p} → W^{k-1,p}`, as the closure of the
operator on smooth sections. -/
def IsSobolevValue (v : Vertical.Directions a) (ζ : NormalizedSections J a.domain a.u) :
    Prop :=
  ∃ w : ℕ → Vertical.Directions a, (∀ m, SmoothDirection a (w m)) ∧
    Filter.Tendsto (fun m => directionNorm H k p (w m - v)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => formNorm H k p (linearizedDbar c (w m) - ζ)) Filter.atTop
      (nhds 0)

/-- Surjectivity onto the cokernel for one pair `(k, p)`, conditions (ii), (iii). -/
def HitsSobolevCokernel {m : ℕ}
    (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u) : Prop :=
  ∀ ζ, SobolevForm H k p ζ → ∃ v, SobolevDirection H k p v ∧
    ∃ e, IsSobolevValue H k p c v (ζ - lam e)

/-- `D∂̄` is an everywhere defined bounded operator on `W^{k,p}` with finite dimensional
kernel and cokernel (so its range is closed). -/
def SobolevFredholm : Prop :=
  (∀ v, SobolevDirection H k p v → ∃ ζ, SobolevForm H k p ζ ∧ IsSobolevValue H k p c v ζ) ∧
  (∃ C : ℝ, ∀ v ζ, SobolevDirection H k p v → IsSobolevValue H k p c v ζ →
    formNorm H k p ζ ≤ C * directionNorm H k p v) ∧
  (∃ (r : ℕ) (κ : Fin r → Vertical.Directions a), ∀ v, SobolevDirection H k p v →
    IsSobolevValue H k p c v 0 → ∃ t : Fin r → ℝ, v = ∑ i, t i • κ i) ∧
  ∃ (r : ℕ) (χ : Fin r → NormalizedSections J a.domain a.u),
    (∀ i, SobolevForm H k p (χ i)) ∧
      ∀ ζ, SobolevForm H k p ζ → ∃ v, SobolevDirection H k p v ∧
        ∃ t : Fin r → ℝ, IsSobolevValue H k p c v (ζ - ∑ i, t i • χ i)

end Sobolev

section Statements
variable {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  (a : ThickenedMap J β α)

/-- The equivalences (i) ⇔ (ii) ⇔ (iii) after (9.2.8), with the Fredholm property. Existence
of chart coordinates is part of the statement, so the equivalences are not vacuous. -/
def CokernelComparison : Prop :=
  (∃ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model a k₀ p₀), Nonempty (Vertical.Chart M)) ∧
  ∀ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model a k₀ p₀) (c : Vertical.Coordinates M)
    (H : Vertical.Cover a) (k : ℕ) (p : ℝ), AdmissibleExponents k p →
      SobolevFredholm H k p c ∧
      ∀ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
        IsPerturbation a lam → (HitsSobolevCokernel H k p c lam ↔ HitsSmoothCokernel c lam)

/-- A perturbation surjecting onto the cokernel exists (smooth forms supported away from the
special points are dense in `L^p`). -/
def PerturbationExists : Prop :=
  ∃ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
    IsPerturbation a lam ∧
      ∀ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model a k₀ p₀) (c : Vertical.Coordinates M),
        HitsSmoothCokernel c lam

end Statements

/-! ### The group ring extension `E₀[Γ]` and Lemma 9.2.9 at one point -/

/-- `E₀[Γ]` for `E₀ = ℝ^m`. -/
def freeObstruction (Γ : Type) [Group Γ] (m : ℕ) : ObstructionModule Γ where
  E := Fin m → MonoidAlgebra ℝ Γ
  finite := inferInstanceAs (Module.Finite (MonoidAlgebra ℝ Γ) (Fin m → MonoidAlgebra ℝ Γ))

/-- The inclusion `E₀ → E₀[Γ]`. -/
def freeObstructionIncl (Γ : Type) [Group Γ] (m : ℕ) :
    (Fin m → ℝ) →ₗ[ℝ] (freeObstruction Γ m).E :=
  (LinearMap.pi fun i => (Algebra.linearMap ℝ (MonoidAlgebra ℝ Γ)).comp (LinearMap.proj i) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → MonoidAlgebra ℝ Γ))

/-- The thickening datum with obstruction space `E₀[Γ]` built from an equivariant extension. -/
def datumOfExtension (D : IncidenceDivisor V X) {r m : ℕ} (hr : markedRange g n r)
    (F : ThickeningFamily g n r)
    (hp : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
    (lamF : EquivariantPerturbation F J (freeObstruction F.Γ m)) :
    ThickeningDatum g n atlas J where
  D := D
  r := r
  range_ok := hr
  family := F
  presentation := hp
  obstruction := freeObstruction F.Γ m
  perturbation := lamF

/-- The one element family of thickening data. -/
abbrev singleData (d : ThickeningDatum g n atlas J) : Unit → ThickeningDatum g n atlas J :=
  fun _ => d

/-- The stable map with a fibre identification and zero obstruction parameter. The equation
holds because the map is holomorphic. -/
def thickenedAtZero (a : StableMap J β g n) (d : ThickeningDatum g n atlas J)
    (h : d.incident a.domain a.u) (φ : a.domain.curve.C → d.C)
    (hφ : d.IsFibreIdentification a.domain a.u h φ) :
    ThickenedMap J β (singleData d) where
  domain := a.domain
  u := a.u
  smooth := a.hol.1
  incident _ := h
  φ _ := φ
  identifies _ := hφ
  param _ := 0
  equation := by
    rw [residual_zero_param]
    funext z v
    exact a.hol.2 z v
  represents := a.represents

/-- The point of `M_{\{α\}}` given by `thickenedAtZero`. -/
def pointAtZero (a : StableMap J β g n) (d : ThickeningDatum g n atlas J)
    (h : d.incident a.domain a.u) (φ : a.domain.curve.C → d.C)
    (hφ : d.IsFibreIdentification a.domain a.u h φ) :
    ThickenedMapSpace J β (singleData d) :=
  StableThickened.classOf
    ⟨thickenedAtZero a d h φ hφ, ThickenedMap.isStable_of_nonempty _⟩

/-- **Lemma 9.2.9 at one point.** There are a perturbation `λ̃₀` surjecting onto the cokernel,
a divisor, a family and a `Γ`-equivariant extension to `E₀[Γ]` whose pull back along the
fibre identification is `λ̃₀`, such that the point with zero parameter is regular. -/
def CoveringPoint (a : StableMap J β g n) : Prop :=
  ∃ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
    IsPerturbation (unthickened (atlas := atlas) a) lam ∧
    (∀ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀)
      (c : Vertical.Coordinates M), HitsSmoothCokernel (a := unthickened a) c lam) ∧
    ∃ (D : IncidenceDivisor V X) (r : ℕ) (hr : markedRange g n r)
      (F : ThickeningFamily g n r)
      (hp : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
      (lamF : EquivariantPerturbation F J (freeObstruction F.Γ m))
      (h : (datumOfExtension D hr F hp lamF).incident a.domain a.u)
      (φ : a.domain.curve.C → (datumOfExtension D hr F hp lamF).C)
      (hφ : (datumOfExtension D hr F hp lamF).IsFibreIdentification a.domain a.u h φ),
      (∀ e, (datumOfExtension D hr F hp lamF).pulled a.domain a.u φ
        (freeObstructionIncl F.Γ m e) = lam e) ∧
      pointAtZero a (datumOfExtension D hr F hp lamF) h φ hφ ∈
        Vertical.locus J β (singleData (datumOfExtension D hr F hp lamF))

end ImplicitAtlas.Full.GW
end
