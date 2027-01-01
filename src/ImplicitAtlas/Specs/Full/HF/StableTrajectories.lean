import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.SmoothBuilding
import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum
import ImplicitAtlas.Specs.Full.GW.StableMaps

/-!
# Pardon Def. 10.2.2–3, (10.2.1) · stable Floer trajectories and the `π`-equivariant flow
category diagram `M/JH•(M)` (card HF03)

Pardon, arXiv:1309.2370v6, Definition 10.2.2 (Floer trajectory), (10.2.1), Definition 10.2.3
(pp. 102–103), the broken Morse flow lines of Definition 10.1.4 (HF02) and the flow category
diagram of Definition 7.2.1 (FA).

* **Broken vertices** (`BrokenVertices`): `0 = v₀ ≤ ⋯ ≤ v_k = n`, `k ≥ 1`, constant pieces allowed
  (Definition 10.2.2 (ii)); every `AN.FloerMorsePath` has them (`brokenVertices`).
* **The almost complex structure (10.2.1)** (`cylinderJ`, `cylinderA`, `cylinderTangentJ`): upper
  triangular `J = [[J^σ(ℓ(s)), A], [0, j]]`, `A(∂ₛ) = X_H` extended antiholomorphically
  (`cylinderA_antiholomorphic`), `J² = -1` (`floerComplexStructure_sq`, proved).
* **Floer trajectories** (`FloerTrajectory`): a nodal curve of type `(0,2)` written as a chain of
  `k` pieces (`AN.FloerCylinderTree`, with the holomorphic coordinates `A₀ⁱ` onto `S¹ × ℝ`), a
  broken flow line (`AN.FloerMorsePath`), a smooth building of finite energy, asymptotic with
  multiplicity one to orbits `γ₀ = p, …, γ_k = q` and with the null-homologous glued caps
  (`AN.FloerSmoothBuilding`), and the pseudo-holomorphic equation for (10.2.1)
  (`FloerEquation`, the literal equation `J ∘ du = du ∘ j`, not a reformulation of `(C.1.1)`).
* **Isomorphisms** (`FloerTrajectory.Match`, `FloerTrajectory.Iso`): `ι₁` a biholomorphic
  isomorphism of the curves (branches, Möbius maps of the spheres, marked points and nodes, a node
  being an unordered pair of points of the normalization, `SameNode`),
  `ι₂` an order preserving translation of each factor `ℝ`; `u = (id × ι₂⁻¹) ∘ u' ∘ ι₁`,
  `ℓ = ℓ' ∘ ι₂`.  `IsStable`: the automorphism group (`Aut`) is finite.  `FloerModuli σ p q`
  (`M(σ,p,q)`) is the set of isomorphism classes of stable trajectories (`Quot`).
* **Gromov topology** (`gromovTopology`): the forgotten rigidified graph neighbourhoods in
  `M × S¹ × Δⁿ × C̄_{0,2+r}`, following the actual universal curve construction of
  Def. 9.1.3; raw compactified images alone are only observations.  The graph is an isomorphism invariant (`graphIsIsoInvariant`, proved in
  `Impl/Full/HF/StableTrajectories/Isomorphism.lean`, as is `trajectoryIsoEquivalence`).
  Compactness and Hausdorffness are *conclusions* (`FloerModuliCompactHausdorff`), never
  hypotheses.
* **Faces, products, `π`** (`FaceMapStatement`, `ProductMapStatement`, `ActionStatement`) and the
  finiteness conditions of Definition 7.2.1 (`FlowFinitenessStatement`) are stated as
  propositions; `CellsGiveSimplices` compares the cells of HF02 with the simplex data used here.

The conventions: the cylinder coordinates are those of `AN.Cylinder` (`z = exp (s + i t)`,
`t ∈ ℝ/2πℤ`, Hamiltonian time `τ = t/2π`), so `A(∂ₛ) = X_H` of the paper (unit period) becomes
`A(∂ₛ) = X_H / 2π`; the energy density of `AN.floerEnergyDensity` has the same normalization.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-! ### Broken vertex sequences (Definition 10.2.2 (ii)) -/

/-- The vertex sequence `0 = v₀ ≤ ⋯ ≤ v_k = n` of a broken Morse flow line from vertex `0` to
vertex `n` with `k ≥ 1` pieces; constant pieces (`vᵢ = vᵢ₊₁`) are allowed. -/
structure BrokenVertices (n k : ℕ) where
  positive : 0 < k
  vertex : Fin (k + 1) → Fin (n + 1)
  ordered : Monotone vertex
  start : vertex 0 = 0
  finish : vertex (Fin.last k) = Fin.last n

/-- The vertex sequence of a parametrized broken Morse flow line. -/
def brokenVertices {n k : ℕ} (p : AN.FloerMorsePath n k) : BrokenVertices n k :=
  ⟨p.positive, p.vertex, p.ordered, p.first, p.last⟩

/-! ### The almost complex structure (10.2.1) -/

/-- The upper triangular almost complex structure `J = [[J^σ, A], [0, j]]` of (10.2.1) on
`V × W` (`V` the tangent space of `M`, `W` that of `S¹ × ⨿ R`). -/
def cylinderJ {V W : Type} [Add V] (J : V → V) (A : W → V) (j : W → W) : V × W → V × W :=
  fun p => (J p.1 + A p.2, j p.2)

/-- `J² = -1` for the upper triangular structure, provided `J` and `j` square to `-1`, `J` is
additive and `A` is antiholomorphic: `J ∘ A + A ∘ j = 0`. -/
theorem cylinderJ_sq {V W : Type} [AddCommGroup V] [Neg W] (J : V → V)
    (hadd : ∀ a b, J (a + b) = J a + J b) (A : W → V) (j : W → W)
    (hJ : ∀ v, J (J v) = -v) (hj : ∀ w, j (j w) = -w) (hA : ∀ w, J (A w) + A (j w) = 0)
    (p : V × W) : cylinderJ J A j (cylinderJ J A j p) = (-p.1, -p.2) := by
  refine Prod.ext ?_ ?_
  · show J (J p.1 + A p.2) + A (j p.2) = -p.1
    rw [hadd, hJ, add_assoc, hA, add_zero]
  · exact hj p.2

/-- The tangent action `j` of the complex structure of `S¹ × ℝ`, in the coordinates `(dt, ds)`:
`j ∂ₛ = ∂ₜ`, hence `j ∂ₜ = -∂ₛ`. -/
def cylinderTangentJ (w : ℝ × ℝ) : ℝ × ℝ := (w.2, -w.1)

/-- The off-diagonal term `A` of (10.2.1) at a point of `M × S¹ × R`:
`A(∂ₛ) = X_H` extended anti-holomorphically, `A(∂ₜ) = A(j ∂ₛ) = -J X_H`.  In the coordinates
`z = exp (s + i t)` of `AN.Cylinder` (angular period `2π`; the Hamiltonian time is the turn
`τ = t / 2π`) the unit speed of the paper's `s ∈ ℝ` is `2π` times that of `s`, whence the factor
`1 / 2π`; so `A (dt, ds) = (ds • X - dt • J X) / (2π)`. -/
def cylinderA {V : Type} [AddCommGroup V] [Module ℝ V] (J : V → V) (X : V) (w : ℝ × ℝ) : V :=
  (1 / (2 * Real.pi)) • (w.2 • X - w.1 • J X)

/-- `A` is antiholomorphic: `J ∘ A + A ∘ j = 0` (for a linear `J` with `J² = -1`). -/
theorem cylinderA_antiholomorphic {V : Type} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ : ∀ v, J (J v) = -v) (X : V) (w : ℝ × ℝ) :
    J (cylinderA (⇑J) X w) + cylinderA (⇑J) X (cylinderTangentJ w) = 0 := by
  simp only [cylinderA, cylinderTangentJ, map_smul, map_sub, hJ]
  module

/-- **(10.2.1) is an almost complex structure**: for an almost complex structure `J` on `M`,
`J² = -1` on `T_xM × T(S¹ × ℝ)` for `J = cylinderJ J (cylinderA J X) j`. -/
theorem floerComplexStructure_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    {M : Type} [TopologicalSpace M] [ChartedSpace B M] (J : AN.AlmostComplexStructure I M)
    (x : M) (X : TangentSpace I x) (p : TangentSpace I x × (ℝ × ℝ)) :
    cylinderJ (J.endo x) (cylinderA (J.endo x) X) cylinderTangentJ
      (cylinderJ (J.endo x) (cylinderA (J.endo x) X) cylinderTangentJ p) = (-p.1, -p.2) :=
  cylinderJ_sq _ (fun a b => map_add _ a b) _ _ (J.sq x)
    (fun w => Prod.ext (by simp [cylinderTangentJ]) (by simp [cylinderTangentJ]))
    (fun w => cylinderA_antiholomorphic (J.endo x).toLinearMap (J.sq x) X w) p

/-! ### Floer trajectories (Definition 10.2.2) -/

section Trajectories

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : AN.SymplecticStructure I M}
  {n : ℕ}

/-- The almost complex structure (10.2.1) of `M × S¹ × ℝ` at a point of `M` over the simplex point
`sx = ℓ(s)` and the time `τ`: `J = [[J^σ(ℓ(s)), A], [0, j]]` with `A(∂ₛ) = X_{H^σ(ℓ(s), τ, ·)}`,
on `T_mM × T(S¹ × ℝ)` (coordinates `(dt, ds)`). -/
def floerJ (σ : AN.FloerHamiltonianSimplex symp n) (sx : AN.FloerSimplex n) (τ : AN.FloerTime)
    (m : M) : TangentSpace I m × (ℝ × ℝ) → TangentSpace I m × (ℝ × ℝ) :=
  cylinderJ ((σ.almostComplex sx).endo m)
    (cylinderA ((σ.almostComplex sx).endo m)
      (AN.hamiltonianField symp (fun y => σ.hamiltonian sx y τ) m)) cylinderTangentJ

/-- `(10.2.1)` is an almost complex structure: `J² = -1`. -/
theorem floerJ_sq (σ : AN.FloerHamiltonianSimplex symp n) (sx : AN.FloerSimplex n)
    (τ : AN.FloerTime) (m : M) (p : TangentSpace I m × (ℝ × ℝ)) :
    floerJ σ sx τ m (floerJ σ sx τ m p) = (-p.1, -p.2) :=
  floerComplexStructure_sq (σ.almostComplex sx) m _ p

/-- The differential `(dt, ds)` of the coordinate `A₀ⁱ : C → S¹ × ℝ` of the cylinder tree at the
point `x` of the branch `c` of the `i`-th piece, in the coordinates of `z = exp (s + i t)`:
`d log Z = ds + i dt`. -/
def cylinderDifferential {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (x : AN.RiemannSphere) (v : ℂ) : ℝ × ℝ :=
  let Z : AN.RiemannSphere → ℂ := fun y => (T.cylinder i c y).coord
  let dZ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z x v
  ((dZ / Z x).im, (dZ / Z x).re)

/-- **Definition 10.2.2 (iv)**: `u = (u_M, A₀)` is pseudo-holomorphic for the almost complex
structure `J` of (10.2.1) on `M × S¹ × ⨿ R`: `J ∘ du = du ∘ j_C` at every smooth point of every
branch.  The second component of `u` is the holomorphic coordinate `A₀ⁱ` of the cylinder tree
(`T.cylinder`), the almost complex structure is `floerJ` at `ℓᵢ(s)`, with `j_C = i·` on the
spheres.  On the bubble branches `A₀ⁱ` is constant and the equation is the `J^σ`-holomorphy of the
bubble map. -/
def FloerEquation {k : ℕ} (σ : AN.FloerHamiltonianSimplex symp n) (T : AN.FloerCylinderTree k)
    (p : AN.FloerMorsePath n k) {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (u : AN.FloerSmoothBuilding σ T p γm γp) : Prop :=
  ∀ (i : Fin k) (c : T.Branch), T.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c, ∀ v : ℂ,
      floerJ σ (p.line i (T.cylinder i c x).2) (AN.unitCircleToAngle.symm (T.cylinder i c x).1)
        (u.map i c x)
        (mfderiv 𝓘(ℝ, ℂ) I (u.map i c) x v, cylinderDifferential T i c x v) =
      (mfderiv 𝓘(ℝ, ℂ) I (u.map i c) x (Complex.I * v), cylinderDifferential T i c x (Complex.I * v))

variable (σ : AN.FloerHamiltonianSimplex symp n) (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))


/-- The geometric data of Definition 10.2.2(i)-(iii), before imposing
the Floer equation (iv). In particular smooth buildings in (10.3.1)
may have nonzero unperturbed residual. -/
structure FloerTrajectoryData (k : ℕ) where
  tree : AN.FloerCylinderTree k
  line : AN.FloerMorsePath n k
  building : AN.FloerSmoothBuilding σ tree line γm γp

/-- **Definition 10.2.2**: a Floer trajectory of type `(σ, p, q)` with `k` pieces, `p = γm`,
`q = γp`: a nodal curve of type `(0,2)` written as a chain of `k` pieces (`tree`, with the
holomorphic coordinates `A₀ⁱ`), a broken Morse flow line `line` from vertex `0` to vertex `n`
(constant pieces allowed), and a smooth building `building` of finite energy asymptotic to
periodic orbits `γ₀ = p, …, γ_k = q` with multiplicity one and the homology condition on the
caps, which is pseudo-holomorphic for (10.2.1). -/
structure FloerTrajectory (k : ℕ) where
  tree : AN.FloerCylinderTree k
  line : AN.FloerMorsePath n k
  building : AN.FloerSmoothBuilding σ tree line γm γp
  equation : FloerEquation σ tree line building

variable {σ γm γp}


/-- Forget precisely the unperturbed equation. The solved trajectory's
original fields and constructor remain unchanged. -/
def FloerTrajectory.toData {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    FloerTrajectoryData σ γm γp k := ⟨a.tree, a.line, a.building⟩

/-- Recover a solved trajectory only from a proof of the actual equation. -/
def FloerTrajectoryData.solve {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (h : FloerEquation σ a.tree a.line a.building) : FloerTrajectory σ γm γp k :=
  ⟨a.tree, a.line, a.building, h⟩

@[simp] theorem FloerTrajectoryData.solve_toData {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (h : FloerEquation σ a.tree a.line a.building) :
    (a.solve h).toData = a := by cases a; rfl

@[simp] theorem FloerTrajectory.toData_solve {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    a.toData.solve a.equation = a := by cases a; rfl

def FloerTrajectoryData.vertices {k : ℕ} (a : FloerTrajectoryData σ γm γp k) : BrokenVertices n k :=
  brokenVertices a.line

/-- The sequence of vertices `0 = v₀ ≤ ⋯ ≤ v_k = n`. -/
def FloerTrajectory.vertices {k : ℕ} (a : FloerTrajectory σ γm γp k) : BrokenVertices n k :=
  brokenVertices a.line

/-- The map `φ : a.tree.Preimage → b.tree.Preimage` induced on the normalizations by branch
bijection and Möbius maps. -/
def preimageMap {k : ℕ} {T T' : AN.FloerCylinderTree k} (br : T.Branch ≃ T'.Branch)
    (mob : T.Branch → AN.RiemannSphere ≃ AN.RiemannSphere) : T.Preimage → T'.Preimage :=
  fun q => (br q.1, mob q.1 q.2)

/-- `x` and `y` are the two sides of one elementary node of the glued curve, in either order.  A
node of a nodal curve is an unordered pair of points of the normalization (Pardon, Definition 9.1.1,
used in Definition 10.2.2), while `AN.FloerCylinderTree.GlueRel` lists the sides of a bubble node
only as `bubbleNode n 0`, `bubbleNode n 1`.  Isomorphisms of trajectories preserve this unordered
relation, so they may interchange the two sides of a bubble node. -/
def SameNode {k : ℕ} (T : AN.FloerCylinderTree k) (x y : T.Preimage) : Prop :=
  T.GlueRel x y ∨ T.GlueRel y x

theorem SameNode.symm {k : ℕ} {T : AN.FloerCylinderTree k} {x y : T.Preimage}
    (h : SameNode T x y) : SameNode T y x :=
  Or.symm h

/-- A **match** of Floer trajectories `a`, `b` with the same number `k` of pieces, possibly over
different simplices and with different asymptotics: a biholomorphic isomorphism `ι₁` of the
nodal curves of type `(0,2)` (a bijection of the branches with a biholomorphism of each sphere,
compatible with the marked points and the unordered nodes `SameNode`), an order preserving
translation `ι₂`
(`shift i` on the `i`-th factor `ℝ`), `u' ∘ ι₁ = (id × ι₂) ∘ u` on the building, and the three
relations `Rl` (on the points `ℓ(s)` of the simplices), `Rv` (on the vertices `vⱼ`) and `Ro` (on
the capped orbits) with `ℓ' ∘ ι₂ ~ ℓ`.  For `Rl, Rv, Ro` the equalities this is an isomorphism. -/
structure FloerTrajectoryData.Match {m n k : ℕ} {σ : AN.FloerHamiltonianSimplex symp m}
    {σ' : AN.FloerHamiltonianSimplex symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last m)} {γm' : σ'.Orbit 0} {γp' : σ'.Orbit (Fin.last n)}
    (Rl : AN.FloerSimplex m → AN.FloerSimplex n → Prop) (Rv : Fin (m + 1) → Fin (n + 1) → Prop)
    (Ro : (Σ v, σ.Orbit v) → (Σ v, σ'.Orbit v) → Prop)
    (a : FloerTrajectoryData σ γm γp k) (b : FloerTrajectoryData σ' γm' γp' k) where
  branch : a.tree.Branch ≃ b.tree.Branch
  mob : a.tree.Branch → AN.RiemannSphere ≃ AN.RiemannSphere
  shift : Fin k → ℝ
  piece_eq : ∀ c, b.tree.pieceOf (branch c) = a.tree.pieceOf c
  main_eq : ∀ i, branch (a.tree.main i) = b.tree.main i
  mob_holomorphic : ∀ c, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mob c)
  mob_symm_holomorphic : ∀ c, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mob c).symm
  negEnd_eq : ∀ i, mob (a.tree.main i) (a.tree.negEnd i) = b.tree.negEnd i
  posEnd_eq : ∀ i, mob (a.tree.main i) (a.tree.posEnd i) = b.tree.posEnd i
  glue : ∀ x y : a.tree.Preimage, SameNode a.tree x y →
    SameNode b.tree (preimageMap branch mob x) (preimageMap branch mob y)
  glue_symm : ∀ x y : a.tree.Preimage,
    SameNode b.tree (preimageMap branch mob x) (preimageMap branch mob y) → SameNode a.tree x y
  cylinder_eq : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.tree.cylinder i (branch c) (mob c x) =
        ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + shift i)
  line_rel : ∀ (i : Fin k) (s : ℝ), Rl (a.line.line i s) (b.line.line i (s + shift i))
  vertex_rel : ∀ j, Rv (a.line.vertex j) (b.line.vertex j)
  map_eq : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.building.map i (branch c) (mob c x) = a.building.map i c x
  orbit_rel : ∀ j, Ro ⟨_, a.building.orbit j⟩ ⟨_, b.building.orbit j⟩

/-- A match carries the two sides `q_{i+1}` of the `i`-th breaking node of `a` to the two sides of
the `i`-th breaking node of `b`, preserving the index `i` and which piece each side lies on. -/
theorem FloerTrajectoryData.Match.preimageMap_breakingNode {m n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex symp m} {σ' : AN.FloerHamiltonianSimplex symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last m)} {γm' : σ'.Orbit 0} {γp' : σ'.Orbit (Fin.last n)}
    {Rl : AN.FloerSimplex m → AN.FloerSimplex n → Prop} {Rv : Fin (m + 1) → Fin (n + 1) → Prop}
    {Ro : (Σ v, σ.Orbit v) → (Σ v, σ'.Orbit v) → Prop}
    {a : FloerTrajectoryData σ γm γp k} {b : FloerTrajectoryData σ' γm' γp' k}
    (e : FloerTrajectoryData.Match Rl Rv Ro a b) (i : Fin k) (h : i.val + 1 < k) :
    preimageMap e.branch e.mob (a.tree.posPoint i) = b.tree.posPoint i ∧
      preimageMap e.branch e.mob (a.tree.negPoint ⟨i.val + 1, h⟩) =
        b.tree.negPoint ⟨i.val + 1, h⟩ :=
  ⟨Prod.ext (e.main_eq _) (e.posEnd_eq _), Prod.ext (e.main_eq _) (e.negEnd_eq _)⟩

/-- The original solved Match constructor and projections are retained;
their geometric fields agree exactly with the raw Match. -/
structure FloerTrajectory.Match {m n k : ℕ} {σ : AN.FloerHamiltonianSimplex symp m}
    {σ' : AN.FloerHamiltonianSimplex symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last m)} {γm' : σ'.Orbit 0} {γp' : σ'.Orbit (Fin.last n)}
    (Rl : AN.FloerSimplex m → AN.FloerSimplex n → Prop) (Rv : Fin (m + 1) → Fin (n + 1) → Prop)
    (Ro : (Σ v, σ.Orbit v) → (Σ v, σ'.Orbit v) → Prop)
    (a : FloerTrajectory σ γm γp k) (b : FloerTrajectory σ' γm' γp' k) where
  branch : a.tree.Branch ≃ b.tree.Branch
  mob : a.tree.Branch → AN.RiemannSphere ≃ AN.RiemannSphere
  shift : Fin k → ℝ
  piece_eq : ∀ c, b.tree.pieceOf (branch c) = a.tree.pieceOf c
  main_eq : ∀ i, branch (a.tree.main i) = b.tree.main i
  mob_holomorphic : ∀ c, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mob c)
  mob_symm_holomorphic : ∀ c, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (mob c).symm
  negEnd_eq : ∀ i, mob (a.tree.main i) (a.tree.negEnd i) = b.tree.negEnd i
  posEnd_eq : ∀ i, mob (a.tree.main i) (a.tree.posEnd i) = b.tree.posEnd i
  glue : ∀ x y : a.tree.Preimage, SameNode a.tree x y →
    SameNode b.tree (preimageMap branch mob x) (preimageMap branch mob y)
  glue_symm : ∀ x y : a.tree.Preimage,
    SameNode b.tree (preimageMap branch mob x) (preimageMap branch mob y) → SameNode a.tree x y
  cylinder_eq : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.tree.cylinder i (branch c) (mob c x) =
        ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + shift i)
  line_rel : ∀ (i : Fin k) (s : ℝ), Rl (a.line.line i s) (b.line.line i (s + shift i))
  vertex_rel : ∀ j, Rv (a.line.vertex j) (b.line.vertex j)
  map_eq : ∀ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.building.map i (branch c) (mob c x) = a.building.map i c x
  orbit_rel : ∀ j, Ro ⟨_, a.building.orbit j⟩ ⟨_, b.building.orbit j⟩

/-- Passage from a solved match to the underlying raw match is an
equivalence. This verifies that raw matching does not discard or invent
any geometric fields, while preserving the existing solved public API. -/
def FloerTrajectory.Match.rawEquiv {m n k : ℕ} {σ : AN.FloerHamiltonianSimplex symp m}
    {σ' : AN.FloerHamiltonianSimplex symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last m)} {γm' : σ'.Orbit 0} {γp' : σ'.Orbit (Fin.last n)}
    (Rl : AN.FloerSimplex m → AN.FloerSimplex n → Prop) (Rv : Fin (m + 1) → Fin (n + 1) → Prop)
    (Ro : (Σ v, σ.Orbit v) → (Σ v, σ'.Orbit v) → Prop)
    (a : FloerTrajectory σ γm γp k) (b : FloerTrajectory σ' γm' γp' k) :
    FloerTrajectory.Match Rl Rv Ro a b ≃ FloerTrajectoryData.Match Rl Rv Ro a.toData b.toData where
  toFun e := {
    branch := e.branch
    mob := e.mob
    shift := e.shift
    piece_eq := e.piece_eq
    main_eq := e.main_eq
    mob_holomorphic := e.mob_holomorphic
    mob_symm_holomorphic := e.mob_symm_holomorphic
    negEnd_eq := e.negEnd_eq
    posEnd_eq := e.posEnd_eq
    glue := e.glue
    glue_symm := e.glue_symm
    cylinder_eq := e.cylinder_eq
    line_rel := e.line_rel
    vertex_rel := e.vertex_rel
    map_eq := e.map_eq
    orbit_rel := e.orbit_rel
  }
  invFun e := {
    branch := e.branch
    mob := e.mob
    shift := e.shift
    piece_eq := e.piece_eq
    main_eq := e.main_eq
    mob_holomorphic := e.mob_holomorphic
    mob_symm_holomorphic := e.mob_symm_holomorphic
    negEnd_eq := e.negEnd_eq
    posEnd_eq := e.posEnd_eq
    glue := e.glue
    glue_symm := e.glue_symm
    cylinder_eq := e.cylinder_eq
    line_rel := e.line_rel
    vertex_rel := e.vertex_rel
    map_eq := e.map_eq
    orbit_rel := e.orbit_rel
  }
  left_inv := by intro e; cases e; rfl
  right_inv := by intro e; cases e; rfl

/-- Geometry-only self-isomorphism, without assuming an equation. -/
abbrev FloerTrajectoryData.Iso {k : ℕ} (a b : FloerTrajectoryData σ γm γp k) :=
  FloerTrajectoryData.Match (σ := σ) (σ' := σ) (· = ·) (· = ·) (fun x y => HEq x.2 y.2) a b

/-- **An isomorphism of Floer trajectories** (end of Definition 10.2.2): `ι₁` an isomorphism of
nodal curves of type `(0,2)`, `ι₂` an order preserving translation with `u = (id × ι₂⁻¹) ∘ u' ∘ ι₁`
and `ℓ = ℓ' ∘ ι₂`.  (The existence of `ι₁` and the matching of the pieces give `k = k'`.) -/
abbrev FloerTrajectory.Iso {k : ℕ} (a b : FloerTrajectory σ γm γp k) :=
  FloerTrajectory.Match (σ := σ) (σ' := σ) (· = ·) (· = ·) (fun x y => HEq x.2 y.2) a b

/-! ### The identity isomorphism, stability, and the moduli set -/

/-- The identity isomorphism of a Floer trajectory. -/
def FloerTrajectoryData.Iso.refl {k : ℕ} (a : FloerTrajectoryData σ γm γp k) : FloerTrajectoryData.Iso a a where
  branch := Equiv.refl _
  mob := fun _ => Equiv.refl _
  shift := fun _ => 0
  piece_eq := fun _ => rfl
  main_eq := fun _ => rfl
  mob_holomorphic := fun _ => mdifferentiable_id
  mob_symm_holomorphic := fun _ => mdifferentiable_id
  negEnd_eq := fun _ => rfl
  posEnd_eq := fun _ => rfl
  glue := fun _ _ h => h
  glue_symm := fun _ _ h => h
  cylinder_eq := fun i c _ x _ => by simp
  line_rel := fun i s => by simp
  vertex_rel := fun _ => rfl
  map_eq := fun _ _ _ _ _ => rfl
  orbit_rel := fun _ => HEq.rfl

def FloerTrajectory.Iso.refl {k : ℕ} (a : FloerTrajectory σ γm γp k) : FloerTrajectory.Iso a a where
  branch := Equiv.refl _
  mob := fun _ => Equiv.refl _
  shift := fun _ => 0
  piece_eq := fun _ => rfl
  main_eq := fun _ => rfl
  mob_holomorphic := fun _ => mdifferentiable_id
  mob_symm_holomorphic := fun _ => mdifferentiable_id
  negEnd_eq := fun _ => rfl
  posEnd_eq := fun _ => rfl
  glue := fun _ _ h => h
  glue_symm := fun _ _ h => h
  cylinder_eq := fun i c _ x _ => by simp
  line_rel := fun i s => by simp
  vertex_rel := fun _ => rfl
  map_eq := fun _ _ _ _ _ => rfl
  orbit_rel := fun _ => HEq.rfl

/-- The automorphism group of a Floer trajectory: its self-isomorphisms `(ι₁, ι₂)`. -/
abbrev FloerTrajectory.Aut {k : ℕ} (a : FloerTrajectory σ γm γp k) := FloerTrajectory.Iso a a

/-- A Floer trajectory is **stable** iff its automorphism group is finite
(end of Definition 10.2.2). -/
def FloerTrajectory.IsStable {k : ℕ} (a : FloerTrajectory σ γm γp k) : Prop :=
  Finite (FloerTrajectory.Aut a)

variable (σ γm γp)

/-- Floer trajectories of type `(σ, p, q)` with any number of pieces `k ≥ 1`. -/
abbrev AnyTrajectory : Type := Σ k : ℕ, FloerTrajectory σ γm γp k

/-- The stable Floer trajectories of type `(σ, p, q)`. -/
abbrev StableTrajectory : Type := {a : AnyTrajectory σ γm γp // FloerTrajectory.IsStable a.2}

/-- Isomorphism of Floer trajectories of possibly different declared length. -/
def TrajectoryIso (a b : AnyTrajectory σ γm γp) : Prop :=
  ∃ h : a.1 = b.1, Nonempty (FloerTrajectory.Iso a.2 (h ▸ b.2))

/-- **The set `M(σ, p, q)` of stable Floer trajectories** (Definition 10.2.3 (iv)): isomorphism
classes of stable Floer trajectories of type `(σ, p, q)`. -/
def FloerModuli : Type := Quot fun a b : StableTrajectory σ γm γp => TrajectoryIso σ γm γp a.1 b.1

/-- Isomorphism of Floer trajectories is an equivalence relation, so `FloerModuli` is the set of
isomorphism classes.  Proved in `Impl/Full/HF/StableTrajectories/Isomorphism.lean`
(`trajectoryIsoEquivalence`). -/
def TrajectoryIsoEquivalence : Prop := Equivalence (TrajectoryIso σ γm γp)

variable {σ γm γp}

/-- Every Floer trajectory is isomorphic to itself. -/
theorem trajectoryIso_refl (a : AnyTrajectory σ γm γp) : TrajectoryIso σ γm γp a a :=
  ⟨rfl, ⟨FloerTrajectory.Iso.refl a.2⟩⟩

/-- The class of a stable Floer trajectory. -/
def StableTrajectory.mk {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (h : FloerTrajectory.IsStable a) : FloerModuli σ γm γp :=
  Quot.mk _ ⟨⟨k, a⟩, h⟩

/-! ### The compactified graph and the Gromov topology -/

/-- The ambient space `M × S¹ × Δⁿ` of the compactified graphs. -/
abbrev GraphSpace (M : Type) [TopologicalSpace M] (n : ℕ) : Type :=
  M × AN.AngleCircle × AN.FloerSimplex n

/-- The graph of `(u_M, t, ℓ(s))` over the punctured pieces of `C` (the main cylinders and all
bubble branches), where `(t, s)` is the cylinder coordinate `A₀ⁱ`.  It is invariant under the
translations `ι₂` and under reparametrization `ι₁`, since `ℓ` is composed with `s`. -/
def FloerTrajectoryData.graphPoints {k : ℕ} (a : FloerTrajectoryData σ γm γp k) :
    Set (GraphSpace M n) :=
  {y | ∃ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i ∧
    ∃ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      y = (a.building.map i c x, (a.tree.cylinder i c x).1,
        a.line.line i (a.tree.cylinder i c x).2)}

/-- The compactified graph: the closure, which contains the asymptotic loops
`(γⱼ(t), t, vertex vⱼ)`. -/
def FloerTrajectoryData.graph {k : ℕ} (a : FloerTrajectoryData σ γm γp k) : Set (GraphSpace M n) :=
  closure a.graphPoints

def FloerTrajectory.graphPoints {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    Set (GraphSpace M n) :=
  {y | ∃ (i : Fin k) (c : a.tree.Branch), a.tree.pieceOf c = i ∧
    ∃ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      y = (a.building.map i c x, (a.tree.cylinder i c x).1,
        a.line.line i (a.tree.cylinder i c x).2)}

/-- The compactified graph: the closure, which contains the asymptotic loops
`(γⱼ(t), t, vertex vⱼ)`. -/
def FloerTrajectory.graph {k : ℕ} (a : FloerTrajectory σ γm γp k) : Set (GraphSpace M n) :=
  closure a.graphPoints

@[simp] theorem FloerTrajectory.toData_graphPoints {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    a.toData.graphPoints = a.graphPoints := rfl

@[simp] theorem FloerTrajectory.toData_graph {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    a.toData.graph = a.graph := rfl

/-- Isomorphic trajectories have the same compactified graph.  Proved in
`Impl/Full/HF/StableTrajectories/Isomorphism.lean` (`graphIsIsoInvariant`). -/
def GraphIsIsoInvariant : Prop :=
  ∀ {k : ℕ} (a b : FloerTrajectory σ γm γp k), Nonempty (FloerTrajectory.Iso a b) →
    a.graph = b.graph

/-- Compatible metric on the observation space, and metrics of the actual
Deligne--Mumford universal families. The latter are shared by all the
whole-curve auxiliary graphs, not arbitrary metrics on a discrete code for
the number of components. Their geometric atlas comparison is separate. -/
structure GraphMetric (Y : Type) [t : TopologicalSpace Y] where
  metric : MetricSpace Y
  compatible : @UniformSpace.toTopologicalSpace Y metric.toPseudoMetricSpace.toUniformSpace = t
  curves : DM.CurveMetrics

/-- The same actual coarse Deligne--Mumford charts must present the chosen
curve metrics. This is a geometric obligation, not a claim of Floer
compactness nor an assumption about separation of Floer trajectories. -/
def GraphMetric.HasUniversalTopology {Y : Type} [TopologicalSpace Y] (D : GraphMetric Y) : Prop :=
  ∃ A : DM.CurveCharts, (∀ (r : ℕ) (h : DM.stableRange 0 (2+r)),
    DM.atlasComparison D.curves (A 0 (2+r) h)) ∧ GW.ContinuousFibres D.curves

/-- `ε`-closeness of two subsets of a metric space: each point of one is `ε`-close to a point of
 the other. -/
def metricGraphClose {Y : Type*} (D : MetricSpace Y) (K L : Set Y) (ε : ℝ) : Prop :=
  letI := D
  (∀ y ∈ K, ∃ z ∈ L, dist y z < ε) ∧ (∀ z ∈ L, ∃ y ∈ K, dist z y < ε)

def GraphClose {Y : Type} [TopologicalSpace Y] (D : GraphMetric Y) (K L : Set Y) (ε : ℝ) : Prop :=
  metricGraphClose D.metric K L ε

/-- A genuine presentation of the entire two-ended nodal domain, including
its normalization. Both the analytic branch coordinates and the quotient
map to the nodal curve are matched, not just the abstract topology of C. -/
structure FloerCurvePresentation {k : ℕ} (T : AN.FloerCylinderTree k) where
  marked : GW.MarkedCurve 0 2
  normal : marked.curve.N ≃ₜ T.Preimage
  curve : marked.curve.C ≃ₜ T.Curve
  commute : ∀ x, curve (marked.curve.ν x) = T.curveMk (normal x)
  minus : curve (marked.mark 0) = T.markPoint 0
  plus : curve (marked.mark 1) = T.markPoint (Fin.last k)
  inverseHolomorphic : ∀ c : T.Branch,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : AN.RiemannSphere => normal.symm (c,x))
  forwardHolomorphic : ∀ c : T.Branch,
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : marked.curve.N => (normal x).2)
      {x | (normal x).1 = c}

/-- Legal additional ordered, distinct smooth marks on the whole actual
curve. No component of the Floer trajectory is contracted when forgetting
these labels. Nearby marked domains are stable, not necessarily rigid. -/
structure FloerAuxMarks {k : ℕ} (T : AN.FloerCylinderTree k) (r : ℕ) where
  positive : 0 < r
  presentation : FloerCurvePresentation T
  y : Fin r → presentation.marked.curve.C
  legal : GW.legalMarks presentation.marked.curve.ν
    (Sum.elim presentation.marked.mark y ∘ finSumFinEquiv.symm)
  stable : DM.IsStable (DM.markedRelation 0 (2+r))
    (DM.addMarks presentation.marked r y legal)

namespace FloerAuxMarks
variable {k r : ℕ} {T : AN.FloerCylinderTree k}

def markedCurve (L : FloerAuxMarks T r) : DM.StableMarked 0 (2+r) :=
  ⟨DM.addMarks L.presentation.marked r L.y L.legal,L.stable⟩

def Rigid (L : FloerAuxMarks T r) : Prop :=
  Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2+r)) L.markedCurve.val)

/-- The true point of the coarse universal curve: the actual point of the
whole curve presented by the normalisation, with the added labels. The
centre is rigid, whereas nearby curves may have finite automorphisms. -/
def point (L : FloerAuxMarks T r) (q : T.Preimage) : DM.PointedClasses 0 (2+r) :=
  GW.intoUniversal L.markedCurve (L.presentation.curve.symm (T.curveMk q))

/-- Product metric with the shared coarse universal curve coordinates. -/
def productMetric {Y : Type} (D : MetricSpace Y) (C : DM.CurveMetrics) (r : ℕ) :
    MetricSpace (Y × DM.PointedClasses 0 (2+r)) := by
  letI := D
  letI := C.points 0 (2+r)
  infer_instance

/-- Closure of the graph of the actual pointwise observation on the
punctured building in the product with the universal curve. The closures
retain the asymptotic end data; branch counts are not coordinates. -/
def graph {Y : Type} (D : MetricSpace Y) (C : DM.CurveMetrics)
    (L : FloerAuxMarks T r) (f : T.Preimage → Y) (P : T.Preimage → Prop) :
    Set (Y × DM.PointedClasses 0 (2+r)) :=
  letI : TopologicalSpace Y := D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (DM.PointedClasses 0 (2+r)) :=
    (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  @closure _ (@instTopologicalSpaceProd Y (DM.PointedClasses 0 (2+r)) inferInstance inferInstance)
    {z | ∃ q : T.Preimage, P q ∧ z = (f q,L.point q)}

end FloerAuxMarks

/-- The punctured raw graph with its parameterized domain; the last
coordinate is not determined by the unparameterized image of the map. -/
def FloerTrajectoryData.wholeGraph {k r : ℕ} (D : GraphMetric (GraphSpace M n))
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    Set (GraphSpace M n × DM.PointedClasses 0 (2+r)) :=
  L.graph D.metric D.curves (fun q => (a.building.value q,
    (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2))
    (fun q => q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf q.1) q.1)

/-- Old image-only balls, retained as observations and for the regression.
These no longer define the stable-map topology. -/
def floerObservationBall (D : GraphMetric (GraphSpace M n)) (a : StableTrajectory σ γm γp) (ε : ℝ) :
    Set (FloerModuli σ γm γp) :=
  {x | ∃ b : StableTrajectory σ γm γp, Quot.mk _ b = x ∧
    GraphClose D b.1.2.graph a.1.2.graph ε}

/-- Compare in the same universal curve and then forget all auxiliary
labels. Nearby representatives and their legal additional marks are
existentially quantified. The centre must be rigid in the basis below. -/
def floerBall (D : GraphMetric (GraphSpace M n)) (a : StableTrajectory σ γm γp)
    {r : ℕ} (L : FloerAuxMarks a.1.2.tree r) (ε : ℝ) : Set (FloerModuli σ γm γp) :=
  {x | ∃ b : StableTrajectory σ γm γp, Quot.mk _ b = x ∧
    ∃ K : FloerAuxMarks b.1.2.tree r,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
        (b.1.2.toData.wholeGraph D K) (a.1.2.toData.wholeGraph D L) ε}

/-- Local openness uses neighbourhood tests at every point and every
rigidification of every representative. It is not the topology freely
generated by all forgotten balls, which need not themselves be open. -/
def FloerGromovOpen (D : GraphMetric (GraphSpace M n)) (V : Set (FloerModuli σ γm γp)) : Prop :=
  ∀ (a : StableTrajectory σ γm γp), Quot.mk _ a ∈ V →
    ∀ (r : ℕ) (L : FloerAuxMarks a.1.2.tree r), L.Rigid →
      ∃ ε : ℝ, 0 < ε ∧ floerBall D a L ε ⊆ V

/-- Gromov topology on the ordinary stable Floer quotient. The local
neighbourhood law and the existence of actual rigidifications are proved
separately; they are not consequences of this topology constructor. -/
@[irreducible] def gromovTopology (D : GraphMetric (GraphSpace M n)) :
    TopologicalSpace (FloerModuli σ γm γp) :=
  TopologicalSpace.generateFrom {V | FloerGromovOpen D V}

/-- Each rigidification gives the *same* local neighbourhood filter.
The existence of rigidified actual domains and the genuineness of the
coarse universal family are required explicitly, preventing vacuity. -/
structure BallsPresentGromov (D : GraphMetric (GraphSpace M n)) : Prop where
  universal : D.HasUniversalTopology
  rigid : ∀ a : StableTrajectory σ γm γp, ∃ (r : ℕ) (L : FloerAuxMarks a.1.2.tree r), L.Rigid
  presents : letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
    ∀ (a : StableTrajectory σ γm γp) (r : ℕ) (L : FloerAuxMarks a.1.2.tree r), L.Rigid →
    ∀ U : Set (FloerModuli σ γm γp),
      Quot.mk _ a ∈ interior U ↔ ∃ ε : ℝ, 0 < ε ∧ floerBall D a L ε ⊆ U

/-- **To be proved (Definition 10.2.3 (iv), Gromov compactness)**: a genuine
universal curve metric presents the forgotten neighbourhoods independently
of the metric, and the actual trajectory quotient is compact Hausdorff. -/
def FloerModuliCompactHausdorff (σ : AN.FloerHamiltonianSimplex symp n) (γm : σ.Orbit 0)
    (γp : σ.Orbit (Fin.last n)) : Prop :=
  ∃ D : GraphMetric (GraphSpace M n),
    BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D ∧
    (∀ D' : GraphMetric (GraphSpace M n), BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D' →
      gromovTopology (σ := σ) (γm := γm) (γp := γp) D' =
        gromovTopology (σ := σ) (γm := γm) (γp := γp) D) ∧
    @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) ∧
    @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-! ### Faces, products and the action of `π` (Definition 10.2.3 (iv), (v)) -/

/-- `τ` is the restriction `σ|[e 0 … e m]` of `σ` to the face `e`. -/
def IsFaceOf {m : ℕ} (e : AN.FloerSimplex.Face m n) (τ : AN.FloerHamiltonianSimplex symp m)
    (σ : AN.FloerHamiltonianSimplex symp n) : Prop :=
  (∀ x, τ.hamiltonian x = σ.hamiltonian (AN.FloerSimplex.faceInclusion e x)) ∧
    ∀ x, τ.almostComplex x = σ.almostComplex (AN.FloerSimplex.faceInclusion e x)

/-- The face `[0 … j]` of `Δⁿ`. -/
def initialFace (n : ℕ) (j : Fin (n + 1)) : AN.FloerSimplex.Face j.val n :=
  OrderEmbedding.ofStrictMono (fun r : Fin (j.val + 1) => (⟨r.val, by have := r.isLt; have := j.isLt; omega⟩ : Fin (n + 1)))
    (fun _ _ h => h)

/-- The face `[j … n]` of `Δⁿ`. -/
def finalFace (n : ℕ) (j : Fin (n + 1)) : AN.FloerSimplex.Face (n - j.val) n :=
  OrderEmbedding.ofStrictMono
    (fun r : Fin (n - j.val + 1) => (⟨j.val + r.val, by have := r.isLt; have := j.isLt; omega⟩ : Fin (n + 1)))
    (fun a b h => Nat.add_lt_add_left h _)

/-- **To be proved: the face maps** of Definition 10.2.3 (iv).  For an end point preserving face
`e : Δᵐ → Δⁿ` with `τ = σ|e` and orbits `γ` of `τ` which are the orbits `γ'` of `σ`, the trajectories
of type `(τ, γm', γp')` are carried to trajectories of type `(σ, γm, γp)` through the match
`ℓ ↦ e ∘ ℓ` (same curve and map), by a continuous closed injective map for the Gromov
topologies. -/
def FaceMapStatement {m : ℕ} (e : AN.FloerSimplex.Face m n) (τ : AN.FloerHamiltonianSimplex symp m)
    (σ : AN.FloerHamiltonianSimplex symp n) (_h : IsFaceOf e τ σ) (_he0 : e 0 = 0)
    (_hel : e (Fin.last m) = Fin.last n) (γm' : τ.Orbit 0) (γp' : τ.Orbit (Fin.last m))
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) (_hm : HEq γm' γm) (_hp : HEq γp' γp) : Prop :=
  ∃ face : FloerModuli τ γm' γp' → FloerModuli σ γm γp,
    (∀ (k : ℕ) (a : FloerTrajectory τ γm' γp' k) (ha : a.IsStable),
      ∃ (b : FloerTrajectory σ γm γp k) (hb : b.IsStable),
        face (StableTrajectory.mk a ha) = StableTrajectory.mk b hb ∧
          Nonempty (FloerTrajectory.Match (fun x y => y = AN.FloerSimplex.faceInclusion e x)
            (fun v w => w = e v) (fun x y => HEq x.2 y.2) a b)) ∧
    Function.Injective face ∧
    ∀ (D₀ : GraphMetric (GraphSpace M m)) (D₁ : GraphMetric (GraphSpace M n)),
      BallsPresentGromov (σ := τ) (γm := γm') (γp := γp') D₀ →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D₁ →
      @Continuous _ _ (gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀)
        (gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁) face ∧
      @IsClosedMap _ _ (gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀)
        (gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁) face

/-- **The product of two trajectories** as a trajectory of the glued curve: the curve of `c` is
the union of the curves of `a` and `b`, with the marked point `x⁺` of `a` identified with the
point `x⁻` of `b` (the new node `q_{k₀}`), the pieces and the maps of `a` and `b` are those of `c`,
and the flow lines are pushed forward by the faces `e₀`, `e₁`. -/
structure FloerTrajectory.ProductMatch {m₀ m₁ k₀ k₁ : ℕ} {τ₀ : AN.FloerHamiltonianSimplex symp m₀}
    {τ₁ : AN.FloerHamiltonianSimplex symp m₁} {σ : AN.FloerHamiltonianSimplex symp n}
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)} {r₁ : τ₁.Orbit 0}
    {γp₁ : τ₁.Orbit (Fin.last m₁)} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (b : FloerTrajectory τ₁ r₁ γp₁ k₁)
    (c : FloerTrajectory σ γm γp (k₀ + k₁)) where
  embA : a.tree.Branch → c.tree.Branch
  embB : b.tree.Branch → c.tree.Branch
  embA_injective : Function.Injective embA
  embB_injective : Function.Injective embB
  disjoint : ∀ x y, embA x ≠ embB y
  covers : ∀ d, (∃ x, embA x = d) ∨ ∃ y, embB y = d
  pieceA : ∀ x, c.tree.pieceOf (embA x) = Fin.castAdd k₁ (a.tree.pieceOf x)
  pieceB : ∀ y, c.tree.pieceOf (embB y) = Fin.natAdd k₀ (b.tree.pieceOf y)
  mainA : ∀ i, c.tree.main (Fin.castAdd k₁ i) = embA (a.tree.main i)
  mainB : ∀ i, c.tree.main (Fin.natAdd k₀ i) = embB (b.tree.main i)
  endsA : ∀ i, c.tree.negEnd (Fin.castAdd k₁ i) = a.tree.negEnd i ∧
    c.tree.posEnd (Fin.castAdd k₁ i) = a.tree.posEnd i
  endsB : ∀ i, c.tree.negEnd (Fin.natAdd k₀ i) = b.tree.negEnd i ∧
    c.tree.posEnd (Fin.natAdd k₀ i) = b.tree.posEnd i
  glueA : ∀ x y : a.tree.Preimage, a.tree.GlueRel x y ↔
    c.tree.GlueRel (embA x.1, x.2) (embA y.1, y.2)
  glueB : ∀ x y : b.tree.Preimage, b.tree.GlueRel x y ↔
    c.tree.GlueRel (embB x.1, x.2) (embB y.1, y.2)
  cylinderA : ∀ (i : Fin k₀) (x : a.tree.Branch), a.tree.pieceOf x = i →
    ∀ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i x,
      c.tree.cylinder (Fin.castAdd k₁ i) (embA x) z = a.tree.cylinder i x z
  cylinderB : ∀ (i : Fin k₁) (y : b.tree.Branch), b.tree.pieceOf y = i →
    ∀ z ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i y,
      c.tree.cylinder (Fin.natAdd k₀ i) (embB y) z = b.tree.cylinder i y z
  lineA : ∀ (i : Fin k₀) (s : ℝ),
    c.line.line (Fin.castAdd k₁ i) s = AN.FloerSimplex.faceInclusion e₀ (a.line.line i s)
  lineB : ∀ (i : Fin k₁) (s : ℝ),
    c.line.line (Fin.natAdd k₀ i) s = AN.FloerSimplex.faceInclusion e₁ (b.line.line i s)
  mapA : ∀ (i : Fin k₀) (x : a.tree.Branch), a.tree.pieceOf x = i →
    ∀ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i x,
      c.building.map (Fin.castAdd k₁ i) (embA x) z = a.building.map i x z
  mapB : ∀ (i : Fin k₁) (y : b.tree.Branch), b.tree.pieceOf y = i →
    ∀ z ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i y,
      c.building.map (Fin.natAdd k₀ i) (embB y) z = b.building.map i y z
  orbitA : ∀ j : Fin (k₀ + 1), HEq (c.building.orbit (Fin.castLE (by omega) j))
    (a.building.orbit j)
  orbitB : ∀ j : Fin (k₁ + 1), HEq (c.building.orbit ⟨k₀ + j.val, by have := j.isLt; omega⟩)
    (b.building.orbit j)

/-- **To be proved: the product maps** `M(σ|[0…j], p, r) × M(σ|[j…n], r, q) → M(σ, p, q)` of
Definition 10.2.3 (iv) (the concatenation at the middle orbit `r`), continuous for the Gromov
topologies and defined by `ProductMatch`. -/
def ProductMapStatement {m₀ m₁ : ℕ} (e₀ : AN.FloerSimplex.Face m₀ n)
    (e₁ : AN.FloerSimplex.Face m₁ n) (τ₀ : AN.FloerHamiltonianSimplex symp m₀)
    (τ₁ : AN.FloerHamiltonianSimplex symp m₁) (σ : AN.FloerHamiltonianSimplex symp n)
    (_h₀ : IsFaceOf e₀ τ₀ σ) (_h₁ : IsFaceOf e₁ τ₁ σ) (_he₀ : e₀ 0 = 0)
    (_he₁ : e₁ (Fin.last m₁) = Fin.last n) (_hmid : e₀ (Fin.last m₀) = e₁ 0)
    (γm₀ : τ₀.Orbit 0) (r₀ : τ₀.Orbit (Fin.last m₀)) (r₁ : τ₁.Orbit 0)
    (γp₁ : τ₁.Orbit (Fin.last m₁)) (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (_hr : HEq r₀ r₁) (_hm : HEq γm₀ γm) (_hp : HEq γp₁ γp) : Prop :=
  ∃ prod : FloerModuli τ₀ γm₀ r₀ × FloerModuli τ₁ r₁ γp₁ → FloerModuli σ γm γp,
    (∀ (k₀ k₁ : ℕ) (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (ha : a.IsStable)
        (b : FloerTrajectory τ₁ r₁ γp₁ k₁) (hb : b.IsStable),
      ∃ (c : FloerTrajectory σ γm γp (k₀ + k₁)) (hc : c.IsStable),
        prod (StableTrajectory.mk a ha, StableTrajectory.mk b hb) = StableTrajectory.mk c hc ∧
          Nonempty (FloerTrajectory.ProductMatch e₀ e₁ a b c)) ∧
    ∀ (D₀ : GraphMetric (GraphSpace M m₀)) (D₁ : GraphMetric (GraphSpace M m₁))
      (D : GraphMetric (GraphSpace M n)),
      BallsPresentGromov (σ := τ₀) (γm := γm₀) (γp := r₀) D₀ →
      BallsPresentGromov (σ := τ₁) (γm := r₁) (γp := γp₁) D₁ →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      @Continuous _ _
        (@instTopologicalSpaceProd _ _ (gromovTopology (σ := τ₀) (γm := γm₀) (γp := r₀) D₀)
          (gromovTopology (σ := τ₁) (γm := r₁) (γp := γp₁) D₁))
        (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) prod

/-! ### The group `π` and the recapping of orbits -/

/-- The group `π = im (π₂(M) → H₂(M; ℤ))`, as the subgroup of `C₂ / B₂` (chains of singular
triangles modulo boundaries of tetrahedra) generated by the classes of the cycles `f_*[S²]` of
continuous maps of the Riemann sphere. -/
def capChangeGroup (M : Type) [TopologicalSpace M] :
    AddSubgroup (AN.FloerCap.Chains M ⧸ AN.FloerCap.boundaries M) :=
  AddSubgroup.closure {c | ∃ f : AN.RiemannSphere → M, Continuous f ∧
    c = QuotientAddGroup.mk (AN.sphereChain f)}

/-- `γ'` is `γ` recapped by `a ∈ π`: the same loop and caps differing by the sphere class `a`,
`D' - D = a` in the chains modulo boundaries. -/
def Recapped {H : M → AN.FloerTime → ℝ} (a : capChangeGroup M) (γ γ' : AN.FloerCappedOrbit symp H) :
    Prop :=
  γ'.loop = γ.loop ∧ ∃ (D : AN.FloerCap γ.loop) (D' : AN.FloerCap γ'.loop),
    D.toClass = γ.cap ∧ D'.toClass = γ'.cap ∧
      (QuotientAddGroup.mk D'.chain - QuotientAddGroup.mk D.chain :
        AN.FloerCap.Chains M ⧸ AN.FloerCap.boundaries M) = a.val

/-- **To be proved: the action of `π`** (Definition 10.2.3 (v)).  Recapping all the orbits of a
trajectory by `a` gives a trajectory of type `(σ, a p, a q)` with the same curve, the same flow
line and the same map; this gives a continuous map `M(σ,p,q) → M(σ,a p,a q)`. -/
def ActionStatement (σ : AN.FloerHamiltonianSimplex symp n) (a : capChangeGroup M)
    (γm γm' : σ.Orbit 0) (γp γp' : σ.Orbit (Fin.last n)) (_hm : Recapped a γm γm')
    (_hp : Recapped a γp γp') : Prop :=
  ∃ act : FloerModuli σ γm γp → FloerModuli σ γm' γp',
    (∀ (k : ℕ) (t : FloerTrajectory σ γm γp k) (ht : t.IsStable),
      ∃ (t' : FloerTrajectory σ γm' γp' k) (ht' : t'.IsStable),
        act (StableTrajectory.mk t ht) = StableTrajectory.mk t' ht' ∧
          Nonempty (FloerTrajectory.Match (σ := σ) (σ' := σ) (· = ·) (· = ·)
            (fun x y => ∃ h : x.1 = y.1, Recapped a x.2 (h ▸ y.2)) t t')) ∧
    ∀ (D D' : GraphMetric (GraphSpace M n)),
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      BallsPresentGromov (σ := σ) (γm := γm') (γp := γp') D' →
      @Continuous _ _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)
        (gromovTopology (σ := σ) (γm := γm') (γp := γp') D') act

/-! ### Finiteness (Definition 7.2.1 (iv), (v)) -/

/-- **To be proved (Gromov compactness, Definition 10.2.3 (iv) and 7.2.1 (iv), (v))**: for the
action `a` of the orbits (`action v : σ.Orbit v → ℝ`), the finiteness conditions of
Definition 7.2.1 hold: for each orbit `p` and each `A` only finitely many `q` with
`M(σ, p, q) ≠ ∅` and `a(q) < a(p) + A`, and `inf {a(q) - a(p) : M(σ, p, q) ≠ ∅} > -∞`. -/
def FlowFinitenessStatement (σ : AN.FloerHamiltonianSimplex symp n)
    (action : ∀ v : Fin (n + 1), σ.Orbit v → ℝ) : Prop :=
  (∀ (γm : σ.Orbit 0) (A : ℝ),
    {γp : σ.Orbit (Fin.last n) | Nonempty (FloerModuli σ γm γp) ∧
      action (Fin.last n) γp < action 0 γm + A}.Finite) ∧
  ∃ c : ℝ, ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)), Nonempty (FloerModuli σ γm γp) →
    c ≤ action (Fin.last n) γp - action 0 γm

/-- **To be proved**: the curve of a cylinder tree is a nodal curve of type `(0, 2)` in the sense of
GW02 (Definition 9.1.1), with marked points `x⁻ = q₀`, `x⁺ = q_k`; its normalization is the
disjoint union of the spheres.  This is the compatibility of the AN presentation of the domain
with the marked curves of GW. -/
def TreeIsMarkedCurve {k : ℕ} (T : AN.FloerCylinderTree k) : Prop :=
  ∃ Γ : GW.MarkedCurve 0 2, ∃ h : Γ.curve.C ≃ₜ T.Curve,
    h (Γ.mark 0) = T.markPoint 0 ∧ h (Γ.mark 1) = T.markPoint (Fin.last k)

end Trajectories

/-! ### Comparison with the cells of `JH•(M)` (HF02) -/

section Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- The simplex datum `τ` (Hamiltonians and almost complex structures at all points of `Δⁿ`) is
the cell `σ ∈ J_n(M) × H_n(M)` of HF02. -/
def SimplexOfCell (σ : JHCell M n) (τ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  (∀ x : AN.FloerSimplex n, τ.hamiltonian x = (σ.2.val x.val).value) ∧
    ∀ x : AN.FloerSimplex n, τ.almostComplex x = (σ.1.val x.val).ac

/-- **To be proved**: every cell of `JH•(M)` is a simplex datum for the Floer trajectories (the
flows at the vertices exist by HF01 and the regularity of the vertices). -/
def CellsGiveSimplices (M : GW.ClosedSymplectic E X) (n : ℕ) : Prop :=
  ∀ σ : JHCell M n, ∃ τ : AN.FloerHamiltonianSimplex M.symp n, SimplexOfCell σ τ

end Cells

end ImplicitAtlas.Full.HF
end

