import Mathlib
import ImplicitAtlas.Specs.Full.AN.PointwiseEquations
import ImplicitAtlas.Specs.Full.AN.TargetGeometry
import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-!
# Local Gromov–Witten input and the moduli space `M̄(X)`

Pardon, arXiv:1309.2370v6, Appendix B.1, (B.1.1)–(B.1.5), pp. 136–137.

* `SingHom`: **integral singular homology**, constructed here because the pinned Mathlib has no
  integral singular homology functor.  Singular chains are finitely supported `ℤ`-valued functions
  on `C(stdSimplex ℝ (Fin (n+1)), Y)`; `∂σ = ∑ᵢ (-1)ⁱ σ ∘ δᵢ`.  The relative group
  `relHomology k Y A = H_k(Y, A; ℤ)` is `{c | ∂c ∈ C(A)} / (∂C_{k+1} + C_k(A))` (restricted to the
  cycles), `Homology k Y = H_k(Y; ℤ)` is the case `A = ∅`, with pushforward `homologyMap`.
  (The identity `∂∂ = 0`, which makes the quotient the usual homology group, is the classical one and
  is not used below; boundaries are intersected with the cycles in the definition.)
* `localOrientationClasses`, `IsFundamentalClass`, `NormalizingSurface.PushesFundamentalClass`: the
  fundamental class `[C̃_s] ∈ H₂(C̃_s; ℤ)` of the normalization is *defined* as a class whose image in
  every local homology group `H₂(C̃_s, C̃_s ∖ {z}; ℤ)` is the orientation generator of the complex
  structure, and `u_*[C_s] = β` means `(u ∘ ν)_*[C̃_s] = β` (Pardon: `[C_s] = ν_*[C̃_s]`).
* `GraphMetric`, `GraphMetric.hausdorffTopology`: the metric on `C̄ × X` is an *input*, required to
  induce the product topology; subsets of `C̄ × X` get the Hausdorff-distance topology.
* `GWLocalInput`: the data (B.1.1)–(B.1.4) assembled from `AlmostComplexStructure`,
  `CodimTwoSubmanifold`, `NodalCurveFamily`, `NodalGeometry`, `NodalPerturbation` and the class `β`.
* `GWTuple`, `GWTuple.IsModuliPoint`, `GWLocalModuli`: the set `M̄(X)` of (B.1.5) with its topology
  (product topology on `s`, `{x_i}`, `e`; Hausdorff distance between graphs for `u`).

Nothing here assumes compactness of `M̄(X)`, and no regularity (`M̄(X)^reg`), Fredholm property or
transversality of the operator is built into the definitions.  The étale map `M̄ → M̄_{g,n+ℓ}` of
(B.1.3) is not part of the input; as in the nodal family it is the separate input that produces the
family.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

namespace SingHom

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Singular `n`-simplices of `Y`: continuous maps from the standard simplex on `n+1` vertices. -/
abbrev Simplex (n : ℕ) (Y : Type) [TopologicalSpace Y] := C(stdSimplex ℝ (Fin (n + 1)), Y)

/-- Singular `n`-chains with integer coefficients: finitely supported functions on simplices. -/
abbrev Chain (n : ℕ) (Y : Type) [TopologicalSpace Y] := Simplex n Y →₀ ℤ

/-- The `i`-th face inclusion `Δⁿ → Δⁿ⁺¹`, inserting a zero barycentric coordinate at `i`. -/
def faceMap (n : ℕ) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) where
  toFun x := ⟨Fin.insertNth (α := fun _ => ℝ) i 0 (x : Fin (n + 1) → ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.succAboveCases (α := fun j => 0 ≤ Fin.insertNth (α := fun _ => ℝ) i 0
        (x : Fin (n + 1) → ℝ) j) i ?_ (fun l => ?_) j
      · simp
      · simpa using x.2.1 l
    · rw [Fin.sum_univ_succAbove _ i]
      simpa using x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.finInsertNth i continuous_const continuous_subtype_val

/-- The singular boundary in positive degree: `∂σ = ∑ᵢ (-1)ⁱ σ ∘ faceMap i`. -/
def boundaryPos (n : ℕ) : Chain (n + 1) Y →ₗ[ℤ] Chain n Y :=
  Finsupp.lift (Chain n Y) ℤ (Simplex (n + 1) Y)
    (fun σ => ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (σ.comp (faceMap n i)) (1 : ℤ))

/-- The singular boundary `∂ : C_k → C_{k-1}`; it is zero in degree `0`. -/
def boundary : (k : ℕ) → Chain k Y →ₗ[ℤ] Chain (k - 1) Y
  | 0 => 0
  | n + 1 => boundaryPos n

/-- Push a singular chain forward along a continuous map. -/
def pushChain (f : C(Y, Z)) (k : ℕ) : Chain k Y →ₗ[ℤ] Chain k Z :=
  Finsupp.lmapDomain ℤ ℤ (fun σ => f.comp σ)

theorem pushChain_single (f : C(Y, Z)) (k : ℕ) (σ : Simplex k Y) (m : ℤ) :
    pushChain f k (Finsupp.single σ m) = Finsupp.single (f.comp σ) m := by
  simp [pushChain, Finsupp.mapDomain_single]

theorem boundaryPos_single (n : ℕ) (σ : Simplex (n + 1) Y) (m : ℤ) :
    boundaryPos n (Finsupp.single σ m) =
      ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap n i)) (((-1 : ℤ) ^ (i : ℕ)) * m) := by
  simp only [boundaryPos, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]

theorem boundary_pushChain (f : C(Y, Z)) (k : ℕ) (c : Chain k Y) :
    boundary k (pushChain f k c) = pushChain f (k - 1) (boundary k c) := by
  cases k with
  | zero => simp [boundary]
  | succ n =>
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsingle σ m =>
      show boundaryPos n (pushChain f (n + 1) (Finsupp.single σ m)) =
        pushChain f n (boundaryPos n (Finsupp.single σ m))
      rw [pushChain_single, boundaryPos_single, boundaryPos_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pushChain_single, ContinuousMap.comp_assoc]

/-- Chains carried by the subspace `A`: all simplices have image in `A`. -/
def relChains (A : Set Y) (k : ℕ) : Submodule ℤ (Chain k Y) :=
  Finsupp.supported ℤ ℤ {σ : Simplex k Y | Set.range σ ⊆ A}

/-- Relative cycles of the pair `(Y, A)`: chains whose boundary lies in `A`. -/
def relCycles (A : Set Y) (k : ℕ) : Submodule ℤ (Chain k Y) :=
  (relChains A (k - 1)).comap (boundary k)

/-- Relative boundaries: boundaries of `(k+1)`-chains plus chains carried by `A`. -/
def relBoundaries (A : Set Y) (k : ℕ) : Submodule ℤ (Chain k Y) :=
  LinearMap.range (boundary (k + 1)) ⊔ relChains A k

/-- **Relative singular homology** `H_k(Y, A; ℤ)`. -/
def relHomology (k : ℕ) (Y : Type) [TopologicalSpace Y] (A : Set Y) : Type :=
  ↥(relCycles A k) ⧸ (relBoundaries A k).comap (relCycles A k).subtype

instance (k : ℕ) (A : Set Y) : AddCommGroup (relHomology k Y A) :=
  inferInstanceAs (AddCommGroup (↥(relCycles A k) ⧸ (relBoundaries A k).comap (relCycles A k).subtype))

instance (k : ℕ) (A : Set Y) : Module ℤ (relHomology k Y A) :=
  inferInstanceAs (Module ℤ (↥(relCycles A k) ⧸ (relBoundaries A k).comap (relCycles A k).subtype))

/-- **Absolute integral singular homology** `H_k(Y; ℤ)`: the case `A = ∅`. -/
abbrev Homology (k : ℕ) (Y : Type) [TopologicalSpace Y] : Type := relHomology k Y (∅ : Set Y)

/-- The class of a relative cycle. -/
def relClass {A : Set Y} {k : ℕ} (c : Chain k Y) (h : c ∈ relCycles A k) : relHomology k Y A :=
  Submodule.Quotient.mk (p := (relBoundaries A k).comap (relCycles A k).subtype) ⟨c, h⟩

theorem pushChain_relChains (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B) (k : ℕ) :
    (relChains A k).map (pushChain f k) ≤ relChains B k := by
  unfold relChains pushChain
  rw [Finsupp.lmapDomain_supported]
  refine Finsupp.supported_mono ?_
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨p, rfl⟩
  exact hf _ (hσ ⟨p, rfl⟩)

theorem pushChain_relCycles (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B)
    (k : ℕ) {c : Chain k Y} (hc : c ∈ relCycles A k) : pushChain f k c ∈ relCycles B k := by
  show boundary k (pushChain f k c) ∈ relChains B (k - 1)
  rw [boundary_pushChain]
  exact pushChain_relChains f hf (k - 1) ⟨_, hc, rfl⟩

theorem pushChain_boundary_mem (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B)
    (k : ℕ) {c : Chain k Y} (hc : c ∈ relBoundaries A k) :
    pushChain f k c ∈ relBoundaries B k := by
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨d, rfl⟩ := hb
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (pushChain_relChains f hf k ⟨a, ha, rfl⟩)
  exact ⟨pushChain f (k + 1) d, boundary_pushChain f (k + 1) d⟩

/-- The homomorphism `H_k(Y, A) → H_k(Z, B)` induced by a map of pairs. -/
def relMap (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B) (k : ℕ) :
    relHomology k Y A →ₗ[ℤ] relHomology k Z B :=
  Submodule.mapQ _ _ ((pushChain f k).restrict (fun _ hc => pushChain_relCycles f hf k hc))
    (fun _ hc => pushChain_boundary_mem f hf k hc)

theorem relMap_relClass (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : ∀ y ∈ A, f y ∈ B) (k : ℕ)
    {c : Chain k Y} (hc : c ∈ relCycles A k) :
    relMap f hf k (relClass c hc) = relClass (pushChain f k c) (pushChain_relCycles f hf k hc) :=
  rfl

/-- The pushforward `f_* : H_k(Y; ℤ) → H_k(Z; ℤ)` on absolute homology. -/
def homologyMap (f : C(Y, Z)) (k : ℕ) : Homology k Y →ₗ[ℤ] Homology k Z :=
  relMap f (fun _ h => h.elim) k

/-- The map `H_k(Y) → H_k(Y, A)` induced by the identity of `Y`. -/
def absToRel (A : Set Y) (k : ℕ) : Homology k Y →ₗ[ℤ] relHomology k Y A :=
  relMap (ContinuousMap.id Y) (fun _ h => h.elim) k

theorem pushChain_id (k : ℕ) (c : Chain k Y) : pushChain (ContinuousMap.id Y) k c = c := by
  have h : (fun σ : Simplex k Y => (ContinuousMap.id Y).comp σ) = id :=
    funext fun σ => ContinuousMap.id_comp σ
  simp only [pushChain, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

theorem absToRel_class (A : Set Y) (k : ℕ) {c : Chain k Y} (hc : c ∈ relCycles (∅ : Set Y) k)
    (hA : c ∈ relCycles A k) : absToRel A k (relClass c hc) = relClass c hA := by
  show relClass (pushChain (ContinuousMap.id Y) k c) _ = relClass c hA
  exact congrArg (Submodule.Quotient.mk (p := (relBoundaries A k).comap (relCycles A k).subtype))
    (Subtype.ext (pushChain_id k c))

end SingHom

open SingHom

/-! ### Fundamental class of a compact Riemann surface

The fundamental class `[S] ∈ H₂(S; ℤ)` of a compact oriented surface is the class whose image in the
local homology `H₂(S, S ∖ {z}; ℤ)` is the orientation generator at every point `z` (Hatcher,
§3.3).  For a Riemann surface the orientation generator at `z` is the class of any positively
oriented affine triangle of a holomorphic chart at `z` which contains `z` in its interior. -/

/-- Barycentric parametrisation of the affine triangle with vertices `a, b, c` in `ℂ`. -/
def triangleMap (a b c : ℂ) (p : stdSimplex ℝ (Fin 3)) : ℂ :=
  (p.1 0) • a + (p.1 1) • b + (p.1 2) • c

/-- The ordered triangle `(a, b, c)` is positively (counterclockwise) oriented in `ℂ`, i.e. the
basis `(b - a, c - a)` has the orientation of the basis `(1, i)`. -/
def IsPositiveTriangle (a b c : ℂ) : Prop :=
  0 < ((starRingEnd ℂ) (b - a) * (c - a)).im

/-- The set of local orientation classes of a Riemann surface `S` at `z`, as elements of the
integral relative homology `H₂(S, S ∖ {z})`: the classes of singular `2`-simplices `e⁻¹ ∘ T`, where
`e = chartAt ℂ z` and `T` runs over positively oriented affine triangles in the target of `e`
containing `e z` in their interior.  (It is a singleton, equal to the orientation generator.) -/
def localOrientationClasses (S : NormalizingSurface) (z : S.carrier) :
    Set (relHomology 2 S.carrier ({z}ᶜ : Set S.carrier)) :=
  {γ | ∃ (σ : Simplex 2 S.carrier) (a b c : ℂ)
      (h : Finsupp.single σ (1 : ℤ) ∈ relCycles ({z}ᶜ : Set S.carrier) 2),
    IsPositiveTriangle a b c ∧ chartAt ℂ z z ∈ interior (convexHull ℝ {a, b, c}) ∧
    (∀ p, triangleMap a b c p ∈ (chartAt ℂ z).target) ∧
    (∀ p, σ p = (chartAt ℂ z).symm (triangleMap a b c p)) ∧
    γ = relClass (Finsupp.single σ (1 : ℤ)) h}

/-- `c ∈ H₂(S; ℤ)` is a fundamental class of the compact Riemann surface `S`: its image in
`H₂(S, S ∖ {z}; ℤ)` is the orientation class at every `z ∈ S`.  (For a compact Riemann surface
such a class exists and is unique; this is not used here.) -/
def IsFundamentalClass (S : NormalizingSurface) (c : Homology 2 S.carrier) : Prop :=
  ∀ z : S.carrier, absToRel ({z}ᶜ : Set S.carrier) 2 c ∈ localOrientationClasses S z

/-- `f_*[S] = β` in `H₂(X; ℤ)`: there is a fundamental class `[S]` of `S` whose pushforward under
the (continuous) map `f` is `β`. -/
def NormalizingSurface.PushesFundamentalClass (S : NormalizingSurface) {X : Type}
    [TopologicalSpace X] (f : S.carrier → X) (β : Homology 2 X) : Prop :=
  ∃ (hf : Continuous f) (c : Homology 2 S.carrier),
    IsFundamentalClass S c ∧ homologyMap ⟨f, hf⟩ 2 c = β


/-! ### The metric on `C̄ × X` and the Hausdorff-graph topology

Pardon, p. 137: the topology of uniform convergence on `M̄(X)` uses the Hausdorff distance between
the graphs of the maps `u` in `C̄ × X`.  The metric is part of the input and must induce the product
topology of the manifolds `C̄` and `X`. -/

section GraphTopology

variable {C X : Type} [TopologicalSpace C] [TopologicalSpace X]

/-- A metric on `C̄ × X` inducing its product topology. -/
structure GraphMetric (C X : Type) [TopologicalSpace C] [TopologicalSpace X] where
  metric : MetricSpace (C × X)
  compatible : metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace (C × X))

/-- The Hausdorff (extended) distance between two subsets of `C̄ × X`. -/
def GraphMetric.hausdorffEdist (gm : GraphMetric C X) (A B : Set (C × X)) : ENNReal :=
  letI := gm.metric
  EMetric.hausdorffEdist A B

/-- The Hausdorff pseudo-extended-metric on subsets of `C̄ × X`. -/
def GraphMetric.setPseudoEMetric (gm : GraphMetric C X) : PseudoEMetricSpace (Set (C × X)) where
  edist := gm.hausdorffEdist
  edist_self A := by
    letI := gm.metric
    exact EMetric.hausdorffEdist_self
  edist_comm A B := by
    letI := gm.metric
    exact EMetric.hausdorffEdist_comm
  edist_triangle A B D := by
    letI := gm.metric
    exact EMetric.hausdorffEdist_triangle

/-- The topology on subsets of `C̄ × X` defined by the Hausdorff distance. -/
def GraphMetric.hausdorffTopology (gm : GraphMetric C X) : TopologicalSpace (Set (C × X)) :=
  gm.setPseudoEMetric.toUniformSpace.toTopologicalSpace

end GraphTopology

/-! ### The local Gromov–Witten input (B.1.1)–(B.1.4) and the moduli space `M̄(X)` (B.1.5) -/

section GWModuli

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]

/-- The input of the moduli problem (B.1.1)–(B.1.5): the almost complex target `(X, J)`, the
codimension two submanifolds `D, D₁, …, D_r`, the family of nodal curves `C̄ → M̄` with its
`n + ℓ` marked sections, the perturbation `λ : E → C^∞(…)`, the class `β ∈ H₂(X; ℤ)`, and the
metric on `C̄ × X` used for the topology of `M̄(X)`.  No compactness, regularity or Fredholm
property is assumed. -/
structure GWLocalInput (IX : ModelWithCorners ℝ EX HX) (X : Type) [TopologicalSpace X]
    [ChartedSpace HX X] (IM : ModelWithCorners ℝ EM HM) (Mbar : Type) [TopologicalSpace Mbar]
    [ChartedSpace HM Mbar] (IC : ModelWithCorners ℝ EC HC) (C : Type) [TopologicalSpace C]
    [ChartedSpace HC C] (n ℓ r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- (B.1.1): the almost complex structure `J` of the target. -/
  J : AlmostComplexStructure IX X
  /-- (B.1.2): the divisor `D` receiving the last `ℓ` marked points. -/
  D : CodimTwoSubmanifold IX X
  /-- (B.1.2): the divisors `D₁, …, D_r` receiving the free points `x₁, …, x_r`. -/
  Dpt : Fin r → CodimTwoSubmanifold IX X
  /-- (B.1.3): the family `C̄ → M̄` with its `n + ℓ` marked sections. -/
  family : NodalCurveFamily Mbar C (n + ℓ)
  /-- The smooth structure and the normalizations of the fibres of the family. -/
  geometry : NodalGeometry family IM IC
  /-- (B.1.4): the linear perturbation `λ : E → C^∞(…)`. -/
  perturbation : NodalPerturbation geometry J r E
  /-- The homology class `β ∈ H₂(X; ℤ)`. -/
  beta : Homology 2 X
  /-- The metric on `C̄ × X` inducing its topology, used to compare graphs of maps. -/
  graphMetric : GraphMetric C X

variable {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {IM : ModelWithCorners ℝ EM HM} {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An element `(s, u, {x_i}, e)` of the ambient set of (B.1.5), before imposing any condition:
a point `s ∈ M̄`, a map `u : C_s → X`, points `x_i ∈ C_s`, and `e ∈ E`. -/
structure GWTuple (I : GWLocalInput IX X IM Mbar IC C n ℓ r E) where
  base : Mbar
  map : I.family.fibre base → X
  pts : Fin r → I.family.fibre base
  param : E

/-- The graph of `u` in `C̄ × X`. -/
def GWTuple.graph {I : GWLocalInput IX X IM Mbar IC C n ℓ r E} (t : GWTuple I) : Set (C × X) :=
  Set.range fun c : I.family.fibre t.base => (c.1, t.map c)

/-- The topology of (B.1.5): product topology on `s`, `{x_i}`, `e`, and the Hausdorff distance
between graphs for `u`. -/
instance (I : GWLocalInput IX X IM Mbar IC C n ℓ r E) : TopologicalSpace (GWTuple I) :=
  TopologicalSpace.induced GWTuple.base inferInstance ⊓
  TopologicalSpace.induced GWTuple.graph I.graphMetric.hausdorffTopology ⊓
  TopologicalSpace.induced (fun t : GWTuple I => fun i => (t.pts i).1) inferInstance ⊓
  TopologicalSpace.induced GWTuple.param inferInstance

variable (I : GWLocalInput IX X IM Mbar IC C n ℓ r E)

/-- The equation `∂̄u + λ(e)(x₁, …, x_r, ·, u(·)) = 0` of (B.1.5), on the normalization `C̃_s`:
at every `z ∈ C̃_s` the antilinear part of `d(u ∘ ν)` for the complex structures `j` of `C̃_s` and
`J` of `X` plus the pulled-back perturbation vanishes.  The points `x_i` must be smooth. -/
def GWTuple.Equation (t : GWTuple I)
    (hx : ∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC) : Prop :=
  ∀ (z : (I.geometry.norm t.base).surface.carrier)
    (v : TangentSpace 𝓘(ℝ, ℂ) z),
    gwResidual ((I.geometry.norm t.base).surface.j z)
      (⇑(I.J.endo (t.map ((I.geometry.norm t.base).ν z))))
      (⇑(mfderiv 𝓘(ℝ, ℂ) IX (fun q => t.map ((I.geometry.norm t.base).ν q)) z))
      (fun w => I.perturbation.pullback t.param t.base (fun i => (t.pts i).1)
        (fun i => ⟨hx i, (t.pts i).2⟩) z (t.map ((I.geometry.norm t.base).ν z)) w) v = 0

/-- The conditions defining `M̄(X)` in (B.1.5):

* `u` is smooth (on the normalization) and `u_*[C_s] = β`, with `[C_s] = ν_*[C̃_s]`;
* `u(p_{n+i}) ∈ D°` for `1 ≤ i ≤ ℓ`;
* `x_i` is not a node, `u(x_i) ∈ D_i°`, and `u ⋔ D_i` at `x_i`;
* `∂̄u + λ(e)(x₁, …, x_r, ·, u(·)) = 0`. -/
def GWTuple.IsModuliPoint (t : GWTuple I) : Prop :=
  ∃ hx : (∀ i, (t.pts i).1 ∈ I.family.smoothLocus IM IC),
    (I.geometry.norm t.base).IsSmooth IX t.map ∧
    (I.geometry.norm t.base).surface.PushesFundamentalClass
      (fun z => t.map ((I.geometry.norm t.base).ν z)) I.beta ∧
    (∀ i : Fin ℓ,
      t.map ⟨I.family.mark (Fin.natAdd n i) t.base, I.family.mark_section _ _⟩ ∈ I.D.interior) ∧
    (∀ i, t.map (t.pts i) ∈ (I.Dpt i).interior) ∧
    (∀ i, ∃ z, (I.geometry.norm t.base).ν z = t.pts i ∧
      IsTransverseAt 𝓘(ℝ, ℂ) (fun q => t.map ((I.geometry.norm t.base).ν q)) z (I.Dpt i)) ∧
    t.Equation I hx

/-- **The moduli space `M̄(X)` of (B.1.5)**, with the topology of uniform convergence (Hausdorff
distance between graphs) on `u` and the product topology on `s`, `{x_i}` and `e`. -/
def GWLocalModuli : Type := {t : GWTuple I // t.IsModuliPoint I}

instance : TopologicalSpace (GWLocalModuli I) :=
  inferInstanceAs (TopologicalSpace {t : GWTuple I // t.IsModuliPoint I})

section Continuity

theorem GWTuple.continuous_base : Continuous (GWTuple.base : GWTuple I → Mbar) :=
  continuous_iff_le_induced.2 (inf_le_left.trans (inf_le_left.trans inf_le_left))

theorem GWTuple.continuous_graph :
    @Continuous (GWTuple I) (Set (C × X)) _ I.graphMetric.hausdorffTopology GWTuple.graph :=
  letI := I.graphMetric.hausdorffTopology
  continuous_iff_le_induced.2 (inf_le_left.trans (inf_le_left.trans inf_le_right))

theorem GWTuple.continuous_pts :
    Continuous (fun t : GWTuple I => fun i => (t.pts i).1) :=
  continuous_iff_le_induced.2 (inf_le_left.trans inf_le_right)

theorem GWTuple.continuous_param : Continuous (GWTuple.param : GWTuple I → E) :=
  continuous_iff_le_induced.2 inf_le_right

end Continuity

/-- The topological data of (B.1.5) is satisfiable: on `ℝ × ℝ` the product metric induces the
product topology. -/
theorem GraphMetric.nonempty_real : Nonempty (GraphMetric ℝ ℝ) :=
  ⟨⟨inferInstance, rfl⟩⟩

end GWModuli

end ImplicitAtlas.Full.AN
end
