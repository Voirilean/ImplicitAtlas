import Mathlib

/-! Target-side geometry for Pardon (B.1.1)–(B.1.5), §§C.1.1–2 and Definitions 10.1.2–3. -/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Smoothness as a section of the tangent bundle. -/
def IsSmoothVectorField (h : IsManifold I ∞ X) (Y : ∀ x : X, TangentSpace I x) : Prop :=
  letI := h
  ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I X))

/-- The smooth almost complex target of (B.1.1). -/
structure AlmostComplexStructure where
  manifold : IsManifold I ∞ X
  finite : FiniteDimensional ℝ E
  endo : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x
  sq : ∀ x v, endo x (endo x v) = -v
  smooth : ∀ Y, IsSmoothVectorField I X manifold Y →
    IsSmoothVectorField I X manifold (fun x => endo x (Y x))

/-- An adapted chart in the smooth atlas. The surjection gives the two normal
coordinates. At a boundary point the third coordinate is independent of them.
The tangent space is the full plane even at a boundary point. -/
def HasCodimTwoChart (carrier bdry : Set X)
    (tangent : ∀ x : X, Submodule ℝ (TangentSpace I x)) (x : X) : Prop :=
  ∃ c ∈ IsManifold.maximalAtlas I ∞ X, x ∈ c.source ∧
    ∃ p : E →L[ℝ] ℝ × ℝ, Function.Surjective p ∧
      (let φ := fun y => I (c y)
       let normal := p.comp (mfderiv I 𝓘(ℝ, E) φ x)
       Function.Surjective normal ∧
       tangent x = LinearMap.ker normal.toLinearMap ∧
       ((x ∉ bdry ∧ ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0) ∧ y ∉ bdry) ∨
        (x ∈ bdry ∧ ∃ t : E →L[ℝ] ℝ, (∃ w, p w = 0 ∧ t w = 1) ∧
          ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0 ∧ 0 ≤ t (φ y)) ∧
            (y ∈ bdry ↔ p (φ y) = 0 ∧ t (φ y) = 0))))

/-- (B.1.2). No global closedness or compactness condition. -/
structure CodimTwoSubmanifold where
  manifold : IsManifold I ∞ X
  finite : FiniteDimensional ℝ E
  carrier : Set X
  bdry : Set X
  bdry_subset : bdry ⊆ carrier
  tangent : ∀ x : X, Submodule ℝ (TangentSpace I x)
  localModel : ∀ x ∈ carrier, HasCodimTwoChart I X carrier bdry tangent x

variable {I X}

def CodimTwoSubmanifold.interior (D : CodimTwoSubmanifold I X) : Set X :=
  D.carrier \ D.bdry

/-- Linear condition in (B.1.5) and §C.1.1. Incidence and choice of a smooth
(non-nodal) source point are separate conditions on the moduli problem. -/
def IsTransverseAt {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    {HS : Type} [TopologicalSpace HS] (IS : ModelWithCorners ℝ ES HS)
    {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
    (u : S → X) (z : S) (D : CodimTwoSubmanifold I X) : Prop :=
  LinearMap.range (mfderiv IS I u z).toLinearMap ⊔ D.tangent (u z) = ⊤

/-- Coordinate formula for the exterior derivative of a two-form, evaluated
on constant vectors. Restrict differentiation to the extended chart target. -/
def extDeriv (s : Set E) (a : E → E → E → ℝ) (y u v w : E) : ℝ :=
  fderivWithin ℝ (fun z => a z v w) s y u +
  fderivWithin ℝ (fun z => a z w u) s y v +
  fderivWithin ℝ (fun z => a z u v) s y w

variable (I X)

/-- Pullback by the inverse extended chart based at x. -/
def chartTwoForm (form : ∀ x : X, LinearMap.BilinForm ℝ (TangentSpace I x))
    (x : X) (y v w : E) : ℝ :=
  let ψ := (extChartAt I x).symm
  let dψ := mfderivWithin 𝓘(ℝ, E) I ψ (extChartAt I x).target y
  form (ψ y) (dψ v) (dψ w)

/-- Smoothness and closedness are tested in local coordinates. Since the
model is finite dimensional, one can test smoothness coefficient by coefficient. -/
structure SymplecticStructure where
  manifold : IsManifold I ∞ X
  finite : FiniteDimensional ℝ E
  omega : ∀ x : X, LinearMap.BilinForm ℝ (TangentSpace I x)
  skew : ∀ x v w, omega x v w = -omega x w v
  nondegenerate : ∀ x, (omega x).Nondegenerate
  smooth : ∀ x v w, ContDiffOn ℝ ∞ (fun y => chartTwoForm I X omega x y v w)
    (extChartAt I x).target
  closed : ∀ x, ∀ y ∈ (extChartAt I x).target, ∀ u v w,
    extDeriv (extChartAt I x).target (chartTwoForm I X omega x) y u v w = 0

variable {I X} (σ : SymplecticStructure I X)

def SymplecticStructure.IsTamedBy (J : AlmostComplexStructure I X) : Prop :=
  ∀ x v, v ≠ 0 → 0 < σ.omega x v (J.endo x v)

def SymplecticStructure.IsCompatibleWith (J : AlmostComplexStructure I X) : Prop :=
  σ.IsTamedBy J ∧ ∀ x v w, σ.omega x (J.endo x v) (J.endo x w) = σ.omega x v w

/-- Contraction in the first slot is invertible by nondegeneracy in finite dimension. -/
def SymplecticStructure.flat (x : X) : TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
  letI : FiniteDimensional ℝ (TangentSpace I x) := σ.finite
  (σ.omega x).toDual (σ.nondegenerate x)

/-- Definition 10.1.2 at a fixed time, with the convention ι(X_H)ω = dH. -/
def hamiltonianField (H : X → ℝ) (x : X) : TangentSpace I x :=
  (σ.flat x).symm (mfderiv I 𝓘(ℝ, ℝ) H x).toLinearMap

theorem hamiltonianField_spec (H : X → ℝ) (x : X) (w : TangentSpace I x) :
    σ.omega x (hamiltonianField σ H x) w = (mfderiv I 𝓘(ℝ, ℝ) H x w : ℝ) :=
  DFunLike.congr_fun ((σ.flat x).apply_symm_apply (mfderiv I 𝓘(ℝ, ℝ) H x).toLinearMap) w

end ImplicitAtlas.Full.AN
end
