import Mathlib
import ImplicitAtlas.Specs.Full.AN.LocalEquations

/-! Pardon §§9.1, 9.3, 10.1 and Appendix B.1. The closed target with its
symplectic form is kept separate from any choice of tame almost complex structure. -/

noncomputable section
namespace ImplicitAtlas.Full.GW

section Fiber
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def symplecticFiber (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ v : V, ω v v = 0) ∧ (∀ v : V, (∀ w : V, ω v w = 0) → v = 0)

def tameFiber (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) : Prop :=
  (∀ v : V, J (J v) = -v) ∧ ∀ v : V, v ≠ 0 → 0 < ω v (J v)

def curveDbar {U : Type} (j : U → U) (J : V →ₗ[ℝ] V) (du : U → V) : U → V :=
  AN.antilinearPart j (⇑J) du

/-- The complex scalar action on a real vector space with complex structure.
It is a local choice of module, never a global instance on the underlying type. -/
def complexModule (J : V →ₗ[ℝ] V) (sq : ∀ v, J (J v) = -v) : Module ℂ V where
  smul a v := a.re • v + a.im • J v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul a b v := by
    change (a * b).re • v + (a * b).im • J v =
      a.re • (b.re • v + b.im • J v) + a.im • J (b.re • v + b.im • J v)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, sq]
    module
  smul_zero a := by
    change a.re • (0 : V) + a.im • J 0 = 0
    simp
  smul_add a v w := by
    change a.re • (v + w) + a.im • J (v + w) =
      (a.re • v + a.im • J v) + (a.re • w + a.im • J w)
    simp only [map_add, smul_add]
    abel
  add_smul a b v := by
    change (a + b).re • v + (a + b).im • J v =
      (a.re • v + a.im • J v) + (b.re • v + b.im • J v)
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp
end Fiber

open scoped Manifold ContDiff
open AN.SingHom

/-- Integral singular homology, with the same cycles and boundaries as Appendix B. -/
abbrev H₂ (Y : Type) [TopologicalSpace Y] := Homology 2 Y

def pushH₂ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (u : C(Y, Z)) :
    H₂ Y →ₗ[ℤ] H₂ Z := homologyMap u 2

/-- Definition 9.1.3. Supply the normalization map of the nodal curve.
The orientation on each component is its complex orientation. -/
def PushesCurveClass {C X : Type} [TopologicalSpace X] (S : AN.NormalizingSurface)
    (ν : S.carrier → C) (u : C → X) (β : H₂ X) : Prop :=
  S.PushesFundamentalClass (u ∘ ν) β

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X]

/-- Closed = compact, Hausdorff and boundaryless (the model is all of E).
The AN structure includes finite dimension, smoothness, nondegeneracy,
skew symmetry and the cyclic identity for the exterior derivative. -/
structure ClosedSymplectic where
  compact : CompactSpace X
  hausdorff : T2Space X
  symp : AN.SymplecticStructure 𝓘(ℝ, E) X

variable {E X} (M : ClosedSymplectic E X)

/-- Smooth bundle map on the actual total space, in addition to AN's smooth
action on sections. -/
def SmoothOnTangent (A : AN.AlmostComplexStructure 𝓘(ℝ, E) X) : Prop :=
  letI := A.manifold
  ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
    (fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, A.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))

/-- §9.1. No invariance of the form under J is required. -/
structure TameJ where
  ac : AN.AlmostComplexStructure 𝓘(ℝ, E) X
  smooth : SmoothOnTangent ac
  tame : M.symp.IsTamedBy ac

/-- Smooth up to both ends of the interval, jointly in the parameter and
the vector. Off the interval the representative is immaterial. -/
structure TamePath where
  value : Set.Icc (0 : ℝ) 1 → TameJ M
  smooth :
    letI := M.symp.manifold
    ∃ F : ℝ × TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞ F
        (Set.Icc 0 1 ×ˢ Set.univ) ∧
      ∀ t x (v : TangentSpace 𝓘(ℝ, E) x),
        F (t.val, ⟨x, v⟩) = ⟨x, (value t).ac.endo x v⟩

/-- Path existence used in Lemma 9.3.2 is an obligation, not an input. -/
def TamePathStatement : Prop :=
  ∀ J₀ J₁ : TameJ M, ∃ p : TamePath M, p.value ⟨0, by simp⟩ = J₀ ∧ p.value ⟨1, by simp⟩ = J₁

variable {M} (J : TameJ M)

/-- The complex structure on the fibres of the ordinary tangent bundle. -/
def TameJ.fiberModule (x : X) : Module ℂ (TangentSpace 𝓘(ℝ, E) x) :=
  complexModule (J.ac.endo x).toLinearMap (J.ac.sq x)

/-- A complex frame of the tangent bundle, evaluated at x. -/
def TameJ.Frame (n : ℕ) (x : X) : Type :=
  letI := J.fiberModule x
  (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x

def TameJ.frameEval {n : ℕ} {x : X} (f : J.Frame n x) (v : Fin n → ℂ) :
    TangentSpace 𝓘(ℝ, E) x :=
  letI := J.fiberModule x
  (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from f) v

/-- Determinant of frame f in coordinates of frame g. -/
def TameJ.detRatio {n : ℕ} {x : X} (f g : J.Frame n x) : ℂ :=
  letI := J.fiberModule x
  let F : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
  let G : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := g
  LinearMap.det (F.trans G.symm).toLinearMap

/-- Definition 9.1.2 and (B.1.1): differentiate after normalization, including
at each branch separately over a node. -/
def normalizedDbar {C : Type} (S : AN.NormalizingSurface) (ν : S.carrier → C)
    (u : C → X) (z : S.carrier) :
    TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, E) (u (ν z)) :=
  curveDbar (S.j z) (J.ac.endo (u (ν z))).toLinearMap
    (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ν) z))

def IsHolomorphicOnNormalization {C : Type} (S : AN.NormalizingSurface)
    (ν : S.carrier → C) (u : C → X) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u ∘ ν) ∧ ∀ z v, normalizedDbar J S ν u z v = 0

/-! ### The pairing with the first Chern class

Pardon (9.2.4), Definition 10.2.3(ii). We specify the evaluation of the
Euler obstruction of the determinant line on integral two-cycles. This
uses the usual degree obstruction on the boundary of each oriented triangle.
Neither a choice of frames nor a homology functional is part of the target. -/

namespace Chern
abbrev Delta (k : ℕ) := stdSimplex ℝ (Fin (k + 1))

def endpoint (i : Fin 2) : Delta 1 :=
  ⟨Pi.single i (1 : ℝ), by
    constructor
    · intro j
      simp [Pi.single_apply]
      split <;> norm_num
    · simp [Pi.single_apply]⟩

/-- Continuous family of frames along a singular simplex. Continuity
uses the tangent bundle topology, not the product of unrelated charts. -/
def ContinuousFrame {n k : ℕ} (σ : Simplex k X) (f : ∀ p, J.Frame n (σ p)) : Prop :=
  letI := J.ac.manifold
  ∀ v : Fin n → ℂ, Continuous (fun p : Delta k =>
    (⟨σ p, J.frameEval (f p) v⟩ : TangentBundle 𝓘(ℝ, E) X))

/-- Choose one frame per point, then one extension per singular edge,
used on every occurrence of that edge. The trivializations on triangles
are independent. Each determinant has a continuous logarithm on the edge. -/
structure Frames where
  n : ℕ
  rank : Nonempty X → Module.finrank ℝ E = 2 * n
  point : ∀ x : X, J.Frame n x
  edge : ∀ (e : Simplex 1 X) t, J.Frame n (e t)
  edge_cont : ∀ e, ContinuousFrame J e (edge e)
  end_agree : ∀ e i, edge e (endpoint i) = point (e (endpoint i))
  triangle : ∀ (σ : Simplex 2 X) p, J.Frame n (σ p)
  triangle_cont : ∀ σ, ContinuousFrame J σ (triangle σ)
  logDet : Simplex 2 X → Fin 3 → C(Delta 1, ℂ)
  exp_logDet : ∀ σ i t, Complex.exp (logDet σ i t) =
    J.detRatio (edge (σ.comp (faceMap 1 i)) t) (triangle σ (faceMap 1 i t))

variable {J}

/-- Signed boundary sum of changes of argument, in turns.
The coordinate is the edge frame expressed in the filling frame. -/
def obstruction (F : Frames J) (σ : Simplex 2 X) : ℝ :=
  (∑ i : Fin 3, (-1 : ℝ) ^ i.val *
     ((F.logDet σ i (endpoint 1)).im - (F.logDet σ i (endpoint 0)).im)) / (2 * Real.pi)

def onChain (F : Frames J) (c : Chain 2 X) : ℝ :=
  c.sum (fun σ m => (m : ℝ) * obstruction F σ)

end Chern

/-- Characterization of the integral functional by the determinant winding
on every cycle, for every frame choice. Nonemptiness prevents vacuity. -/
def IsFirstChernPairing (φ : H₂ X →ₗ[ℤ] ℤ) : Prop :=
  Nonempty (Chern.Frames J) ∧ ∀ (F : Chern.Frames J) (c : Chain 2 X)
    (hc : c ∈ relCycles (∅ : Set X) 2),
      (φ (relClass c hc) : ℝ) = Chern.onChain F c

def FirstChernNumber (β : H₂ X) (m : ℤ) : Prop :=
  ∃ φ, IsFirstChernPairing J φ ∧ φ β = m

/-- Standard background results to establish separately: the obstruction
descends integrally and is independent of the tame structure. -/
def FirstChernStatement (M : ClosedSymplectic E X) : Prop :=
  (∀ A : TameJ M, ∃! φ, IsFirstChernPairing A φ) ∧
  ∀ (A B : TameJ M) φ ψ, IsFirstChernPairing A φ → IsFirstChernPairing B ψ → φ = ψ

end ImplicitAtlas.Full.GW
end
