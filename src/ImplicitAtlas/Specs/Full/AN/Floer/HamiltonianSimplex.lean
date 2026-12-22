import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-! Pardon, Definitions 10.1.1–3, 10.2.1 and Appendix C.1. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace ImplicitAtlas.Full.AN

/-- Time in turns. Smoothness and velocities are tested on the real lift. -/
abbrev FloerTime := AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M]

/-- A closed triangular disk. Its oriented boundary runs through vertices
0, 1, 2, 0, taking a third of a turn on each edge. -/
structure FloerCap (γ : FloerTime → M) where
  disk : C(FloerSimplex 2, M)
  edge01 : ∀ p, p.val 0 = 0 → disk p = γ ((p.val 1 / 3 : ℝ) : FloerTime)
  edge12 : ∀ p, p.val 1 = 1 → disk p = γ (((1 + p.val 0) / 3 : ℝ) : FloerTime)
  edge20 : ∀ p, p.val 0 = p.val 1 → disk p = γ ((1 - p.val 0 / 3 : ℝ) : FloerTime)

namespace FloerCap
variable {γ : FloerTime → M}

/-- The ambient group uses underlying functions for generators. Only continuous
triangles are used as caps and only continuous tetrahedra generate relations. -/
abbrev Chains (X : Type) := FreeAbelianGroup (FloerSimplex 2 → X)

def chain (D : FloerCap γ) : Chains M := FreeAbelianGroup.of D.disk.toFun

def tetraBoundary (u : C(FloerSimplex 3, M)) : Chains M :=
  let face := fun i : Fin 4 => FreeAbelianGroup.of
    (fun q : FloerSimplex 2 =>
      u (FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) q))
  face 0 - face 1 + face 2 - face 3

def boundaries (X : Type) [TopologicalSpace X] : AddSubgroup (Chains X) :=
  AddSubgroup.closure (Set.range (tetraBoundary (M := X)))

/-- A fixed boundary lets us compare two relative disk chains by subtraction. -/
def homologous (γ : FloerTime → M) : Setoid (FloerCap γ) :=
  Setoid.ker (fun D => QuotientAddGroup.mk' (boundaries M) D.chain)

abbrev Class (γ : FloerTime → M) := Quotient (homologous γ)

def toClass (D : FloerCap γ) : Class γ := Quotient.mk _ D

theorem toClass_eq_iff (D D' : FloerCap γ) :
    D.toClass = D'.toClass ↔ D.chain - D'.chain ∈ boundaries M := by
  rw [toClass, toClass, Quotient.eq]
  exact QuotientAddGroup.eq_iff_sub_mem

end FloerCap

variable [ChartedSpace B M] (symp : SymplecticStructure I M)

/-- The time-dependent ODE, with time in ℝ/ℤ and the convention of TargetGeometry. -/
def IsFloerSolutionAt (H : M → FloerTime → ℝ) (u : ℝ → M) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ) I u t ∧
    mfderiv 𝓘(ℝ, ℝ) I u t (1 : ℝ) =
      hamiltonianField symp (fun x => H x (t : FloerTime)) (u t)

/-- Initial-time-zero evolution through time one. Only the closed time interval
is constrained by the equation. The path is differentiated on the real line. -/
structure FloerVertexFlow (H : M → FloerTime → ℝ) where
  evolution : ℝ → M → M
  initial : ∀ x, evolution 0 x = x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
    (fun p : ℝ × M => evolution p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ)
  solves : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
    IsFloerSolutionAt symp H (fun s => evolution s x) t
  timeOne_smooth : ContMDiff I I ∞ (evolution 1)
  nondegenerate : ∀ x (h : evolution 1 x = x) (v : TangentSpace I x),
    (h ▸ mfderiv I I (evolution 1) x v : TangentSpace I x) = v → v = 0

/-- Joint smoothness up to the faces, using an ambient representative whose
values outside the closed simplex do not enter the condition. -/
def FloerHamiltonianSmooth (I : ModelWithCorners ℝ E B) {n : ℕ}
    (H : FloerSimplex n → M → FloerTime → ℝ) : Prop :=
  ∃ F : (Fin n → ℝ) × M × ℝ → ℝ,
    ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (floerSimplex n ×ˢ Set.univ) ∧
    ∀ (p : FloerSimplex n) x (t : ℝ), F (p.val, x, t) = H p x (t : FloerTime)

def FloerComplexSmooth {n : ℕ} (J : FloerSimplex n → AlmostComplexStructure I M) : Prop :=
  letI := symp.manifold
  ∃ F : (Fin n → ℝ) × TangentBundle I M → TangentBundle I M,
    ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I.tangent) I.tangent ∞ F
      (floerSimplex n ×ˢ Set.univ) ∧
    ∀ (p : FloerSimplex n) x (v : TangentSpace I x),
      F (p.val, ⟨x, v⟩) = ⟨x, (J p).endo x v⟩

/-- The simplex σ of Appendix C.1, with regularity imposed only at vertices. -/
structure FloerHamiltonianSimplex (n : ℕ) where
  hamiltonian : FloerSimplex n → M → FloerTime → ℝ
  almostComplex : FloerSimplex n → AlmostComplexStructure I M
  hamiltonian_smooth : FloerHamiltonianSmooth I hamiltonian
  complex_smooth : FloerComplexSmooth symp almostComplex
  tame : ∀ p, symp.IsTamedBy (almostComplex p)
  constantNear : ∀ i : Fin (n+1), ∀ᶠ p in 𝓝 (FloerSimplex.vertex i),
    hamiltonian p = hamiltonian (FloerSimplex.vertex i) ∧
    almostComplex p = almostComplex (FloerSimplex.vertex i)
  compatible : ∀ i, symp.IsCompatibleWith (almostComplex (FloerSimplex.vertex i))
  flow : ∀ i, FloerVertexFlow symp (hamiltonian (FloerSimplex.vertex i))

/-- Membership in P_H. A disk class also witnesses null-homotopy. -/
structure FloerCappedOrbit (H : M → FloerTime → ℝ) where
  loop : FloerTime → M
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => loop (t : FloerTime))
  ode : ∀ t, IsFloerSolutionAt symp H (fun s : ℝ => loop (s : FloerTime)) t
  cap : FloerCap.Class loop

variable {symp} {n : ℕ} {H : M → FloerTime → ℝ}

theorem FloerCappedOrbit.boundsDisk (γ : FloerCappedOrbit symp H) :
    ∃ D : FloerCap γ.loop, D.toClass = γ.cap :=
  Quotient.exists_rep γ.cap

/-- The orbit type over vertex v, including at intermediate breaks. -/
abbrev FloerHamiltonianSimplex.Orbit (σ : FloerHamiltonianSimplex symp n) (v : Fin (n+1)) :=
  FloerCappedOrbit symp (σ.hamiltonian (FloerSimplex.vertex v))

end ImplicitAtlas.Full.AN
end
