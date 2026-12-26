import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies

/-!
Pardon, Definition 10.1.4, (10.1.2)–(10.1.4) (pp. 101–102) and §C.13.1 (pp. 191–192): the space
F(Δⁿ) of broken Morse flow lines of f(x) = Σᵢ cos(πxᵢ) from vertex 0 to vertex n, its
translation equivalence, its cube coordinates and topology, and the product and face maps
(10.1.3), (10.1.4). The ordered simplex, the potential, the velocity (10.1.2, positive sign)
and the parametrized broken trajectories are those of `ImplicitAtlas.Full.AN.FloerSimplex` and
`ImplicitAtlas.Full.AN.FloerMorsePath`; the vertices and barycentric coordinates are those of
`ImplicitAtlas.Full.HF.ContinuationFamilies`.
-/

noncomputable section
open Filter Topology
namespace ImplicitAtlas.Full.HF

/-! ### The travelling wave (§C.13.1) -/

/-- (2/π)·arctan(e^{πt}): the solution of f'(x) = sin(πf(x)), f(0) = 1/2. Its formula is locked
by `Targets/HF02B`; the flow lines use `flowWave`. -/
def wave (t : ℝ) : ℝ := (2 / Real.pi) * Real.arctan (Real.exp (Real.pi * t))

/-- The travelling wave of §C.13.1 for the velocity `AN.FloerSimplex.velocity`:
`flowWave t = (2/π)·arctan(e^{π²t})`, the solution of f'(x) = π sin(πf(x)), f(0) = 1/2. -/
def flowWave (t : ℝ) : ℝ := wave (Real.pi * t)

/-- The laws of the travelling wave of §C.13.1. -/
def WaveLaws : Prop :=
  flowWave 0 = 1 / 2 ∧
    (∀ t, HasDerivAt flowWave (Real.pi * Real.sin (Real.pi * flowWave t)) t) ∧
    (Tendsto flowWave atBot (𝓝 0) ∧ Tendsto flowWave atTop (𝓝 1)) ∧
    (∀ t, 0 < flowWave t ∧ flowWave t < 1) ∧ StrictMono flowWave

/-! ### Shift lines and unbroken flow lines -/

/-- A shift vector a₁ ≤ ⋯ ≤ aₘ (§C.13.1). -/
structure ShiftLine (n : ℕ) where
  shift : Fin n → ℝ
  mono : Monotone shift

/-- The flow line 𝓁(t) = (f(t + a₁), …, f(t + aₙ)), `f = flowWave`, from vertex 0 to vertex n. -/
def ShiftLine.line (a : ShiftLine n) (t : ℝ) : Fin n → ℝ := fun i => flowWave (t + a.shift i)

/-- The flow line in the ordered face [v, w] (v ≤ w) with shift vector a: the coordinates
below the face are 0, those above it are 1, and the w − v coordinates of the face itself are
flowWave(t + aᵢ). (Lean index j is the coordinate j+1 of the paper, and `vertexPt v j = 1` iff
`n - v ≤ j`.) -/
def faceWave (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val)) (t : ℝ) (j : Fin n) : ℝ :=
  if hv : j.val < n - w.val then 0
  else if hw : n - v.val ≤ j.val then 1
  else flowWave (t + a.shift ⟨j.val - (n - w.val), by
    have := j.isLt; have := v.isLt; have := w.isLt; omega⟩)

/-- Shift lines and face waves are the unbroken flow lines of (10.1.2): they lie in the ordered
simplex, solve the flow equation with the velocity (10.1.2), and run from vertex v to vertex w. -/
def ShiftLineLaws (n : ℕ) : Prop :=
  (∀ (a : ShiftLine n) (t : ℝ), a.line t ∈ AN.floerSimplex n) ∧
    (∀ (a : ShiftLine n) (t : ℝ) (i : Fin n),
      HasDerivAt (fun s => a.line s i) (AN.FloerSimplex.velocity (a.line t) i) t) ∧
    (∀ (a : ShiftLine n) (i : Fin n),
      Tendsto (fun t => a.line t i) atBot (𝓝 0) ∧ Tendsto (fun t => a.line t i) atTop (𝓝 1)) ∧
    (∀ (v w : Fin (n + 1)), v.val ≤ w.val → ∀ (a : ShiftLine (w.val - v.val)) (t : ℝ),
      faceWave v w a t ∈ AN.floerSimplex n) ∧
    (∀ (v w : Fin (n + 1)), v.val ≤ w.val → ∀ (a : ShiftLine (w.val - v.val)) (t : ℝ) (j : Fin n),
      HasDerivAt (fun s => faceWave v w a s j) (AN.FloerSimplex.velocity (faceWave v w a t) j) t) ∧
    (∀ (v w : Fin (n + 1)), v.val ≤ w.val → ∀ (a : ShiftLine (w.val - v.val)) (j : Fin n),
      Tendsto (fun t => faceWave v w a t j) atBot (𝓝 (vertexPt v j)) ∧
      Tendsto (fun t => faceWave v w a t j) atTop (𝓝 (vertexPt w j)))

/-- §C.13.1: every flow line ℓ : ℝ → Δⁿ running from vertex v (at −∞) to vertex w (at +∞)
lies in the face [v, w] and is a shift line there, ℓ(t) = (…, f(t + aᵢ), …), with
a₁ ≤ ⋯ ≤ a_{w−v} unique up to the addition of an overall constant. -/
def LineClassificationStatement (n : ℕ) : Prop :=
  ∀ v w : Fin (n + 1), ∀ ℓ : ℝ → AN.FloerSimplex n,
    (∀ (t : ℝ) (j : Fin n),
        HasDerivAt (fun s => (ℓ s).val j) (AN.FloerSimplex.velocity (ℓ t).val j) t) →
    (∀ j : Fin n, Tendsto (fun t => (ℓ t).val j) atBot (𝓝 (vertexPt v j))) →
    (∀ j : Fin n, Tendsto (fun t => (ℓ t).val j) atTop (𝓝 (vertexPt w j))) →
    ((∃ a : ShiftLine (w.val - v.val), ∀ (t : ℝ) (j : Fin n), (ℓ t).val j = faceWave v w a t j) ∧
      ∀ a b : ShiftLine (w.val - v.val),
        (∀ (t : ℝ) (j : Fin n), faceWave v w a t j = faceWave v w b t j) →
        ∃ c : ℝ, ∀ i, a.shift i = b.shift i + c)

/-! ### Broken trajectories -/

/-- F(Δⁿ): broken flow lines from vertex 0 to vertex n with any positive number of pieces;
constant pieces are allowed (Definition 10.2.2 (ii)). -/
def BrokenTrajectory (n : ℕ) : Type := Σ k : ℕ, AN.FloerMorsePath n (k + 1)

/-- Translation of each piece by its own constant (the action of ι₂ on ℓ, Definition 10.2.2). -/
def translateLine (line : Fin k → ℝ → AN.FloerSimplex n) (c : Fin k → ℝ) :
    Fin k → ℝ → AN.FloerSimplex n :=
  fun i t => line i (t + c i)

/-- Translation equivalence: the same number of pieces, each piece a translate of the other
(ℓ = ℓ′ ∘ ι₂, Definition 10.2.2). -/
def TranslationEquiv (p q : BrokenTrajectory n) : Prop :=
  ∃ (h : p.1 = q.1) (c : Fin (p.1 + 1) → ℝ), ∀ (i : Fin (p.1 + 1)) (t : ℝ),
    q.2.line (Fin.cast (congrArg (fun k => k + 1) h) i) t = p.2.line i (t + c i)

/-- Translation equivalence is an equivalence relation. -/
def TranslationEquivIsEquivalence (n : ℕ) : Prop := Equivalence (TranslationEquiv (n := n))

/-- The non-constant pieces of a broken trajectory (which has `p.1 + 1` pieces): their two end
vertices differ. -/
def nonconstantPieces (p : BrokenTrajectory n) : Set (Fin (p.1 + 1)) :=
  {i | p.2.vertex i.castSucc ≠ p.2.vertex i.succ}

/-- Equivalence of broken lines modulo translation and constant pieces: the non-constant pieces
correspond in order and differ by translation. The space F(Δⁿ) of p. 102 and §C.13.1 is the
space of broken lines modulo this equivalence. -/
def BrokenEquiv (p q : BrokenTrajectory n) : Prop :=
  ∃ (e : ↥(nonconstantPieces p) ≃o ↥(nonconstantPieces q)) (c : Fin (p.1 + 1) → ℝ),
    ∀ (i : Fin (p.1 + 1)) (h : i ∈ nonconstantPieces p) (t : ℝ),
      q.2.line (e ⟨i, h⟩).val t = p.2.line i (t + c i)

/-- Equivalence of broken lines is an equivalence relation. -/
def BrokenEquivIsEquivalence (n : ℕ) : Prop := Equivalence (BrokenEquiv (n := n))

/-- The trajectory is broken at the vertex k: k occurs in its vertex sequence. -/
def BrokenAt (p : BrokenTrajectory n) (k : Fin (n + 1)) : Prop := k ∈ Set.range p.2.vertex

/-- The trajectory factors through the face of Δⁿ opposite k: the k-th barycentric
coordinate of every piece vanishes. -/
def FactorsThrough (p : BrokenTrajectory n) (k : Fin (n + 1)) : Prop :=
  ∀ (i : Fin (p.1 + 1)) (t : ℝ), simplexBary (p.2.line i t).val k = 0

/-- Translation equivalence refines equivalence of broken lines, and being broken at a middle
vertex, or factoring through the face opposite it, depends only on the class of a broken line. -/
def BrokenEquivLaws (n : ℕ) : Prop :=
  (∀ p q : BrokenTrajectory n, TranslationEquiv p q → BrokenEquiv p q) ∧
    (∀ p q : BrokenTrajectory n, BrokenEquiv p q → ∀ k : Fin (n + 1),
      1 ≤ k.val → k.val + 1 ≤ n → (BrokenAt p k ↔ BrokenAt q k)) ∧
    (∀ p q : BrokenTrajectory n, BrokenEquiv p q → ∀ k : Fin (n + 1),
      1 ≤ k.val → k.val + 1 ≤ n → (FactorsThrough p k ↔ FactorsThrough q k))

/-! ### Cube coordinates (p. 102) -/

/-- [0,1]^{n−1}; the factor i is indexed by the middle vertex i+1 and is 1 when the line is
broken at that vertex and 0 when the line goes through the opposite face. For n = 0 it is a
point (Fin 0 → ℝ). -/
def cube (n : ℕ) : Set (Fin (n - 1) → ℝ) := {b | ∀ i, b i ∈ Set.Icc 0 1}

/-- The topology on broken lines induced by the cube coordinates ψ. -/
def fDeltaTopology (n : ℕ) (ψ : BrokenTrajectory n → (Fin (n - 1) → ℝ)) :
    TopologicalSpace (BrokenTrajectory n) :=
  TopologicalSpace.induced ψ (inferInstance : TopologicalSpace (Fin (n - 1) → ℝ))

/-- (10.1.3) in cube coordinates: the product of the cubes of the faces [0..k] and [k..n],
with the factor of the vertex k (where the lines are concatenated) equal to 1. -/
def cubeProduct (k : Fin (n + 1)) (b : Fin (k.val - 1) → ℝ) (b' : Fin (n - k.val - 1) → ℝ) :
    Fin (n - 1) → ℝ :=
  fun j => if hj : j.val + 1 < k.val then b ⟨j.val, by have := j.isLt; omega⟩
    else if hj' : j.val + 1 = k.val then 1
    else b' ⟨j.val - k.val, by have := j.isLt; omega⟩

/-- (10.1.4) in cube coordinates, at a middle vertex k: the face of the cube where the factor
of k is 0, F(Δⁿ⁻¹) × {0} ↪ F(Δⁿ), opposite to the boundary face where the line is broken at k. -/
def cubeFace (k : Fin (n + 1)) (hk : 1 ≤ k.val) (hk' : k.val + 1 ≤ n) (b : Fin (n - 1 - 1) → ℝ) :
    Fin (n - 1) → ℝ :=
  fun j => if hj : j.val + 1 < k.val then b ⟨j.val, by have := j.isLt; omega⟩
    else if hj' : j.val + 1 = k.val then 0
    else b ⟨j.val - 1, by have := j.isLt; omega⟩

/-- A cube parametrization of F(Δⁿ) (p. 102 and §C.13.1): broken lines modulo `BrokenEquiv`,
with coordinates in the cube; the factor of a middle vertex is 1 exactly when the line is broken
there and 0 exactly when it goes through the opposite face. -/
structure CubeParametrization (n : ℕ) where
  /-- Equivalence of broken lines is an equivalence relation. -/
  equiv : Equivalence (BrokenEquiv (n := n))
  /-- The broken line with cube coordinates b. -/
  ofCube : ↥(cube n) → BrokenTrajectory n
  /-- The cube coordinates of a broken line. -/
  coord : BrokenTrajectory n → ↥(cube n)
  coord_ofCube : ∀ b, coord (ofCube b) = b
  ofCube_coord : ∀ p, BrokenEquiv (ofCube (coord p)) p
  coord_const : ∀ p q, BrokenEquiv p q → coord p = coord q
  /-- Broken at a middle vertex k exactly when the factor of k is 1. -/
  broken_iff : ∀ (b : ↥(cube n)) (k : Fin (n + 1)) (hk : 1 ≤ k.val) (hk' : k.val + 1 ≤ n),
    BrokenAt (ofCube b) k ↔ (b : Fin (n - 1) → ℝ) ⟨k.val - 1, by omega⟩ = 1
  /-- Through the face opposite k exactly when the factor of k is 0. -/
  through_iff : ∀ (b : ↥(cube n)) (k : Fin (n + 1)) (hk : 1 ≤ k.val) (hk' : k.val + 1 ≤ n),
    FactorsThrough (ofCube b) k ↔ (b : Fin (n - 1) → ℝ) ⟨k.val - 1, by omega⟩ = 0
  /-- With the topology induced by the cube coordinates, F(Δⁿ) modulo `BrokenEquiv` is
  homeomorphic to the cube. -/
  homeo : letI := fDeltaTopology n (fun p => (coord p : Fin (n - 1) → ℝ))
    letI s : Setoid (BrokenTrajectory n) := ⟨_, equiv⟩
    ∃ e : Quotient s ≃ₜ ↥(cube n), ∀ p, e (Quotient.mk s p) = coord p

/-- (10.1.3), (10.1.4): for every cube parametrization, the product map
F(Δᵏ) × F(Δⁿ⁻ᵏ) → F(Δⁿ) (concatenation at the vertex k) and, at a middle vertex k, the face
map F(Δⁿ⁻¹) → F(Δⁿ) (through the face opposite k) exist, respect equivalence of broken lines,
and are the cube product and the cube face in coordinates. -/
def FaceMapsStatement (n : ℕ) : Prop :=
  (∀ k : Fin (n + 1), ∀ P : CubeParametrization n, ∀ P₀ : CubeParametrization k.val,
    ∀ P₁ : CubeParametrization (n - k.val),
    ∃ prod : BrokenTrajectory k.val × BrokenTrajectory (n - k.val) → BrokenTrajectory n,
      (∀ b₀ : ↥(cube k.val), ∀ b₁ : ↥(cube (n - k.val)),
          (P.coord (prod (P₀.ofCube b₀, P₁.ofCube b₁)) : Fin (n - 1) → ℝ) =
            cubeProduct k (b₀ : Fin (k.val - 1) → ℝ) (b₁ : Fin (n - k.val - 1) → ℝ)) ∧
      (∀ p₀ q₀ p₁ q₁, BrokenEquiv p₀ q₀ → BrokenEquiv p₁ q₁ →
        BrokenEquiv (prod (p₀, p₁)) (prod (q₀, q₁)))) ∧
  (∀ k : Fin (n + 1), ∀ (hk : 1 ≤ k.val) (hk' : k.val + 1 ≤ n),
    ∀ P : CubeParametrization n, ∀ Q : CubeParametrization (n - 1),
    ∃ face : BrokenTrajectory (n - 1) → BrokenTrajectory n,
      (∀ b : ↥(cube (n - 1)),
          (P.coord (face (Q.ofCube b)) : Fin (n - 1) → ℝ) =
            cubeFace k hk hk' (b : Fin (n - 1 - 1) → ℝ)) ∧
      (∀ p q, BrokenEquiv p q → BrokenEquiv (face p) (face q)))

/-- p. 102: F(Δⁿ) is parametrized by the cube for every n ≥ 0 (for n = 0 it is a point). -/
def CubeParametrizationStatement (n : ℕ) : Prop := Nonempty (CubeParametrization n)

end ImplicitAtlas.Full.HF
end
