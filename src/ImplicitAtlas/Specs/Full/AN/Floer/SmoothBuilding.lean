import ImplicitAtlas.Specs.Full.AN.Floer.HamiltonianSimplex
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-! Pardon, arXiv:1309.2370v6, Definition 10.2.2 (iii) (pp. 102–103) and §C.1 (iii), (iv)
(p. 165): the smooth building `u₀ = {u₀ⁱ}` of finite energy, asymptotic to the capped orbits
`γᵢ ∈ P_{H(vᵢ)}`, over a genus-zero nodal curve `C₀` (`FloerCylinderTree`), a Hamiltonian
simplex `σ = (H, J)` (`FloerHamiltonianSimplex`) and a broken Morse flow line
(`FloerMorsePath`), all with the same `n` and `k`.

Conventions.
* `u₀ⁱ` is given along the normalization: `map i c x` is the value at the point `x` of the
  sphere of branch `c` (of piece `i`) of `uⁱ₀ ∘ ν`.  It is smooth for the real structure of the
  Riemann sphere (`ContMDiffOn`, `∞`), takes the same value on the two sides of every bubble
  node, and is only constrained on `cylinderDomain` (the main branch minus `qᵢ₋₁, qᵢ`).
* On the main branch, the coordinate `(t, s) ∈ S¹ × ℝ` is that of `A₀ⁱ` (`mainEquiv`); the angular
  coordinate has period `2π` (`z = exp (s + i t)`), the time of the Hamiltonian is a turn
  `τ = t / 2π`, so the orbit `γ` is read as `γ ∘ unitCircleToAngle.symm`
  (`FloerCappedOrbit.angleLoop`).  The convergence `uⁱ₀(t, s) → γ(t)` is uniform in `t`
  (`TendstoLoopUniformly`); "multiplicity one" is the fact that `t` runs once around `S¹`.
* Finite energy is the finiteness of the integral `floerEnergy` of the Hamiltonian-corrected
  energy density.  The paper does not spell out the energy; the uncorrected Dirichlet energy
  `½ ∫ |du|²` of a cylinder asymptotic to a non-constant orbit is infinite, so the density is
  `½ (|∂ₛu|² + |∂ₜu − X_H/2π|²)` with `|v|² = ω(v, J v)` for the `J` and `H` at `ℓ(s)`.  No
  equation is imposed on `u`: the Floer equation (C.1.1) is assembled by the parent.
* The matching of the caps of Definition 10.2.2 (iii) is formulated with the chains of
  `FloerCap`: the closed surface `D₀ ∪ (compactified piece) ∪ D₁` (nodes resolved, i.e. the
  sum over the normalization) is homologous to zero.  Chains and orientations are explicit
  (`annulusChain`, `sphereChain`, `pieceChain`). -/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter MeasureTheory
namespace ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ}

/-- Uniform convergence of the slices `t ↦ U (t, s)` of a map on the cylinder to a loop `γ`,
as `s` tends along `l`. Since `S¹` is compact this is the usual uniform convergence, and it is
phrased by neighbourhoods of the graph of `γ` so that no uniform structure on `M` is needed. -/
def TendstoLoopUniformly (U : Cylinder → M) (γ : AngleCircle → M) (l : Filter ℝ) : Prop :=
  ∀ W : Set (M × AngleCircle), IsOpen W → (∀ t, (γ t, t) ∈ W) →
    ∀ᶠ s in l, ∀ t, (U (t, s), t) ∈ W

namespace FloerCylinderTree

variable (T : FloerCylinderTree k)

/-- The coordinate `A₀ⁱ` of the main branch of piece `i` as an equivalence between the main
sphere minus its two ends and the cylinder `S¹ × ℝ`. -/
def mainEquiv (i : Fin k) :
    {x : RiemannSphere // x ≠ T.negEnd i ∧ x ≠ T.posEnd i} ≃ Cylinder :=
  Equiv.ofBijective _ (T.cylinder_main_bijective i)

/-- A map given along the normalization, read on the main cylinder in `(t, s)`-coordinates. -/
def mainCylinderMap {X : Type} (u : Fin k → T.Branch → RiemannSphere → X) (i : Fin k) :
    Cylinder → X :=
  fun q => u i (T.main i) ((T.mainEquiv i).symm q).1

end FloerCylinderTree

/-- The energy density of a map `u(t, s)` on a cylinder piece. With the paper's conventions left
implicit, we use `E = ½ ∫ (|∂ₛu|² + |∂ₜu − X_H/2π|²_J) dt ds` where `|v|²_J = ω(v, J v)`,
the Hamiltonian and `J` are the ones at the point `ℓ(s)` of the simplex, and the angular
coordinate `t ∈ ℝ/2πℤ` corresponds to the time `t / 2π ∈ ℝ/ℤ`. The correction by `X_H` makes
the density of a Floer trajectory decay at the ends (the uncorrected Dirichlet energy of a
cylinder asymptotic to a non-constant orbit diverges). -/
def floerEnergyDensity (σ : FloerHamiltonianSimplex symp n) (ℓ : ℝ → FloerSimplex n)
    (u : ℝ × ℝ → M) (t s : ℝ) : ℝ :=
  let x := u (t, s)
  let J := (σ.almostComplex (ℓ s)).endo x
  let vs : TangentSpace I x := mfderiv 𝓘(ℝ, ℝ) I (fun s' => u (t, s')) s (1 : ℝ)
  let vt : TangentSpace I x := mfderiv 𝓘(ℝ, ℝ) I (fun t' => u (t', s)) t (1 : ℝ) -
    (1 / (2 * Real.pi)) • hamiltonianField symp
      (fun y => σ.hamiltonian (ℓ s) y ((t / (2 * Real.pi) : ℝ) : FloerTime)) x
  (symp.omega x vs (J vs) + symp.omega x vt (J vt)) / 2

/-- The energy over one period of `t` and all `s`. -/
def floerEnergy (σ : FloerHamiltonianSimplex symp n) (ℓ : ℝ → FloerSimplex n)
    (u : ℝ × ℝ → M) : ENNReal :=
  ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (floerEnergyDensity σ ℓ u q.1 q.2)


/-- The loop of a capped orbit read in the angular coordinate `t = 2π τ` of the cylinder. -/
def FloerCappedOrbit.angleLoop {H : M → FloerTime → ℝ} (γ : FloerCappedOrbit symp H) :
    AngleCircle → M :=
  fun t => γ.loop (unitCircleToAngle.symm t)

/-! ### The chain of a piece, for the matching of caps (Definition 10.2.2 (iii))

All chains are chains of singular `2`-simplices with the standard ordered simplex
`FloerSimplex 2` with vertices `v₀ = (0,0)`, `v₁ = (0,1)`, `v₂ = (1,1)` (coordinates
`(x₀, x₁)`), whose barycentric weights are `(1 - x₁, x₁ - x₀, x₀)`. -/

/-- The point of the plane with the vertices `a, b, c` at the three vertices of the simplex. -/
def affinePoint (a b c : ℝ × ℝ) (p : FloerSimplex 2) : ℝ × ℝ :=
  ((1 - p.val 1) * a.1 + (p.val 1 - p.val 0) * b.1 + p.val 0 * c.1,
   (1 - p.val 1) * a.2 + (p.val 1 - p.val 0) * b.2 + p.val 0 * c.2)

/-- `+1` if the plane triangle `(a, b, c)`, with points written as `(t, ρ)`, is positively
oriented for the orientation `(∂ρ, ∂t)` (that of the complex coordinate `exp (s + i t)`, `ρ`
increasing with `s`), and `-1` otherwise. -/
def orientSign (a b c : ℝ × ℝ) : ℤ :=
  if 0 < (b.2 - a.2) * (c.1 - a.1) - (b.1 - a.1) * (c.2 - a.2) then 1 else -1

/-- The singular simplex `U ∘ affine`, oriented positively. -/
def triTerm (U : ℝ × ℝ → M) (a b c : ℝ × ℝ) : FloerCap.Chains M :=
  orientSign a b c • FreeAbelianGroup.of (fun p => U (affinePoint a b c p))

/-- The fundamental chain of `S¹ × [-1, 1]` (`t` in thirds of the circle, `ρ ∈ [-1,1]`) pushed
forward by `U`: six triangles, with vertices ordered by `Q₀ < Q₁ < Q₂ < P₀ < P₁ < P₂` where
`Qⱼ = (2πj/3, -1)` and `Pⱼ = (2πj/3, 1)`, so that interior edges cancel and the boundary arcs
are the three arcs of the cap parametrization (the third one traversed backwards, as in
`FloerCap`). -/
def annulusChain (U : ℝ × ℝ → M) : FloerCap.Chains M :=
  let t₁ := 2 * Real.pi / 3
  let t₂ := 4 * Real.pi / 3
  let t₃ := 2 * Real.pi
  triTerm U (0, -1) (t₁, -1) (0, 1) + triTerm U (t₁, -1) (0, 1) (t₁, 1) +
  triTerm U (t₁, -1) (t₂, -1) (t₁, 1) + triTerm U (t₂, -1) (t₁, 1) (t₂, 1) +
  triTerm U (t₃, -1) (t₂, -1) (t₂, 1) + triTerm U (t₃, -1) (t₃, 1) (t₂, 1)

/-- The cylinder compactified by its two asymptotic loops: `ρ ∈ (-1, 1)` corresponds to the
cylinder coordinate `s = ρ / (1 - ρ²)`, and the loops `γ₀`, `γ₁` sit at `ρ = -1`, `ρ = 1`. -/
def compactifiedCylinderMap (U : Cylinder → M) (γ₀ γ₁ : AngleCircle → M) (q : ℝ × ℝ) : M :=
  if q.2 ≤ -1 then γ₀ (q.1 : AngleCircle)
  else if 1 ≤ q.2 then γ₁ (q.1 : AngleCircle)
  else U ((q.1 : AngleCircle), q.2 / (1 - q.2 ^ 2))

/-- A `2`-simplex that collapses the boundary of the triangle to `∞` and is a
degree-one orientation preserving homeomorphism from the open triangle onto `ℂ`
(`z = (q₁ + i q₀) / (1 - λ)`, `q` the position relative to the barycentre `(1/3, 2/3)` and
`λ` the gauge of the triangle). -/
def sphereParam (p : FloerSimplex 2) : RiemannSphere :=
  let q₀ : ℝ := p.val 0 - 1 / 3
  let q₁ : ℝ := p.val 1 - 2 / 3
  let l : ℝ := max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁)))
  if l < 1 then OnePoint.some (((q₁ : ℂ) + (q₀ : ℂ) * Complex.I) / ((1 - l : ℝ) : ℂ))
  else OnePoint.infty

/-- The class `f_*[S²]` of a map of the Riemann sphere (positive complex orientation): the
cycle `f ∘ sphereParam - const_{f ∞}`. -/
def sphereChain (f : RiemannSphere → M) : FloerCap.Chains M :=
  FreeAbelianGroup.of (f ∘ sphereParam) - FreeAbelianGroup.of (fun _ => f OnePoint.infty)


/-- The signs of the six triangles of `annulusChain`; they make the interior edges cancel and
leave `[P₀P₁] + [P₁P₂] − [P₀'P₂]` on the top circle (the boundary pattern of a cap) and its
negative on the bottom circle. -/
theorem annulus_orientSigns :
    orientSign (0, -1) (2 * Real.pi / 3, -1) (0, 1) = -1 ∧
    orientSign (2 * Real.pi / 3, -1) (0, 1) (2 * Real.pi / 3, 1) = 1 ∧
    orientSign (2 * Real.pi / 3, -1) (4 * Real.pi / 3, -1) (2 * Real.pi / 3, 1) = -1 ∧
    orientSign (4 * Real.pi / 3, -1) (2 * Real.pi / 3, 1) (4 * Real.pi / 3, 1) = 1 ∧
    orientSign (2 * Real.pi, -1) (4 * Real.pi / 3, -1) (4 * Real.pi / 3, 1) = 1 ∧
    orientSign (2 * Real.pi, -1) (2 * Real.pi, 1) (4 * Real.pi / 3, 1) = -1 := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold orientSign
  · rw [if_neg (by nlinarith)]
  · rw [if_pos (by nlinarith)]
  · rw [if_neg (by nlinarith)]
  · rw [if_pos (by nlinarith)]
  · rw [if_pos (by nlinarith)]
  · rw [if_neg (by nlinarith)]

namespace FloerCylinderTree

variable (T : FloerCylinderTree k)

/-- The chain of the compactified piece `i` of `C₀`: the fundamental chain of the
compactified main cylinder together with the fundamental classes of all bubble spheres of the
piece (the nodes are resolved by taking the sum over the normalization). -/
def pieceChain {X : Type} [TopologicalSpace X] (u : Fin k → T.Branch → RiemannSphere → X)
    (γ₀ γ₁ : AngleCircle → X) (i : Fin k) : FloerCap.Chains X :=
  annulusChain (compactifiedCylinderMap (T.mainCylinderMap u i) γ₀ γ₁) +
    ∑ c ∈ Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i ∧ c ≠ T.main i),
      sphereChain (u i c)

end FloerCylinderTree

/-- The data `u₀ = {u₀ⁱ}` of §C.1 (iv) / Definition 10.2.2 (iii) over the same `σ`, `C₀`, `ℓ₀`.
`γminus ∈ P_{H(0)}` and `γplus ∈ P_{H(n)}` are the fixed asymptotic orbits `γ⁻`, `γ⁺`. -/
structure FloerSmoothBuilding (σ : FloerHamiltonianSimplex symp n) (T : FloerCylinderTree k)
    (p : FloerMorsePath n k) (γminus : σ.Orbit 0) (γplus : σ.Orbit (Fin.last n)) where
  /-- The capped orbits `γ₀, …, γ_k`, `γⱼ ∈ P_{H(vⱼ)}` for the vertices `vⱼ` of `p`. -/
  orbit : ∀ j : Fin (k + 1), σ.Orbit (p.vertex j)
  /-- `γ₀ = γ⁻` (with the cast along `v₀ = 0`). -/
  orbit_first : cast (congrArg σ.Orbit p.first) (orbit 0) = γminus
  /-- `γ_k = γ⁺` (with the cast along `v_k = n`). -/
  orbit_last : cast (congrArg σ.Orbit p.last) (orbit (Fin.last k)) = γplus
  /-- `u₀ⁱ` along the normalization. -/
  map : Fin k → T.Branch → RiemannSphere → M
  /-- Smoothness of `u₀ⁱ` on every branch of the piece, away from the two ends. -/
  map_smooth : ∀ i c, T.pieceOf c = i →
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map i c) (cylinderDomain T.main T.negEnd T.posEnd i c)
  /-- `u₀ⁱ` agrees on the two sides of each bubble node (nodes are not smooth points, but the
  map on the nodal curve is continuous). -/
  map_node : ∀ nd,
    map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2
  /-- `uⁱ₀(t, s) → γ_{i-1}(t)` as `s → -∞`, uniformly in `t`, in the coordinate of `A₀ⁱ`. -/
  asymptotic_neg : ∀ i : Fin k,
    TendstoLoopUniformly (T.mainCylinderMap map i) (orbit i.castSucc).angleLoop atBot
  /-- `uⁱ₀(t, s) → γ_i(t)` as `s → +∞`, uniformly in `t`. -/
  asymptotic_pos : ∀ i : Fin k,
    TendstoLoopUniformly (T.mainCylinderMap map i) (orbit i.succ).angleLoop atTop
  /-- Finite energy of each main cylinder. -/
  finite_energy : ∀ i : Fin k,
    floerEnergy σ (p.line i)
      (fun q : ℝ × ℝ => T.mainCylinderMap map i ((q.1 : AngleCircle), q.2)) < ⊤
  /-- The class condition of Definition 10.2.2 (iii): gluing `u|C_i°` (nodes resolved) with the
  given disks bounding `γ_{i-1}` and `γ_i` gives a null-homologous sphere.  For any
  representatives `D₀`, `D₁` of the caps of `γ_{i-1}`, `γ_i`, the cycle `D₁ − D₀ − [piece]` is
  a boundary. -/
  homology : ∀ i : Fin k,
    ∀ (D₀ : FloerCap (orbit i.castSucc).loop) (D₁ : FloerCap (orbit i.succ).loop),
      D₀.toClass = (orbit i.castSucc).cap → D₁.toClass = (orbit i.succ).cap →
      D₁.chain - D₀.chain -
        T.pieceChain map (orbit i.castSucc).angleLoop (orbit i.succ).angleLoop i ∈
          FloerCap.boundaries M

end ImplicitAtlas.Full.AN
