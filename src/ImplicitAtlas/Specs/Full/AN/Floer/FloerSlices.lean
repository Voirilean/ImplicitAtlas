import ImplicitAtlas.Specs.Full.AN.TargetGeometry
import ImplicitAtlas.Specs.Full.AN.Floer.SmoothBuilding
import ImplicitAtlas.Specs.Full.AN.Floer.MorseDeformation

/-! Pardon, arXiv:1309.2370v6, Definitions 10.3.1 (i)--(ii) and 10.3.2 (iii)--(iv)
(pp. 103--104) and §§C.1.1--C.1.2 (pp. 165--166): the reindexed thickened intersection points
`x₀ⁱ ∈ Dᵢ ⊆ M × S¹ × Δⁿ`, and the two further slices `D ⊆ M` (codimension two, through the
points `pᵢ` that stabilise the bubbles) and `H ⊆ M` (codimension one, through the points `p′ᵢ` of the
unstable main components over which `ℓ₀` is constant).

Binding.  Everything is over one smooth building `u : FloerSmoothBuilding σ T p γ⁻ γ⁺`
(Definition 10.2.2 (iii)) and the *same stratification data* as the gluing datum of Appendix C.1.3:
`Dm : FloerMorseDeformation σ.Orbit p u.orbit st`, of which only the fit `Dm.fit : FloerStratumFit st p u.orbit`
of the break sequence of the stratum `st` is used.  A thickening datum `β` of the finite index set
`ι` (the paper's `I`) lives over one factor `[i₀ … i_m]` of `st`, i.e. over one block
`r = block β : Fin st.blocks`; the subcurve `C_β` is the union of the pieces `i` with
`cut r ≤ i < cut (r+1)` (the irreducible components of those pieces, bubbles included;
`FloerStratumFit.subcurve`) and the face is `st.blockFace r` of dimension `m = st.blockDim r`.

Coordinates and scope.
* `M × S¹ × Δⁿ` is realised as `M × Circle × ℝⁿ` (`FloerAmbient`), with the simplex cut out by the
  inequalities `floerWeight ≥ 0` (`mem_floerSimplex_iff`); `Circle` carries Mathlib's smooth
  structure (model `𝓡 1`), and the angular coordinate `t` of `A₀` (period `2π`) is turned into a point of
  `Circle` with `AddCircle.toCircle`; the Hamiltonian turn `τ = t/2π` of the earlier modules is the same
  circle.  The map `(u₀, t∘A₀, ℓ₀∘s∘A₀)` is `FloerSmoothBuilding.trajectoryMap`, defined on the
  normalization of the curve (`T.Preimage`); on a bubble `A₀` is constant, equal to its value at the
  attaching node.
* `D_β` (`FloerCornerSubmanifold`) is a compact smooth submanifold with corners of the *face*
  product `M × S¹ × Δ^m` of codimension two.  Local models are written in adapted charts of
  the manifold `M × S¹ × ℝ^m` (no corners) cut by the facet inequalities: type one
  `ℝ^N_{≥0} × ℝ^{N₀} ⊆ ℝ^N_{≥0} × ℝ^{N₀+2}`, whose `N` corner coordinates are exactly the facets of `Δ^m`
  through the point (their differentials are independent of the two normal coordinates), and type two
  `ℝ^{N+1}_{≥0} × ℝ^{N₀} ⊆ ℝ^N_{≥0} × ℝ^{N₀+3}`, with an extra boundary coordinate `t ≥ 0`.  The
  essential boundary `∂^{ess} D_β` is the set of points with a type-two chart and `t = 0`.
  The tangent space is the full kernel of the normal map, also at boundary points.
* The embedding of `D̃_β = (D_β \ ∂^{ess} D_β) × [0, ε)^{n−m}` into `M × S¹ × Δⁿ` is by a face
  neighbourhood `FloerFaceNeighbourhood`, an explicit smooth parametrization `Δ^m × [0, ε)^{n−m} →
  Δⁿ` of a relative neighbourhood of the face with smooth inverse (it has the shape of the datum
  `FloerSliceAt` of the gluing section; `FloerSliceAt.toFaceNeighbourhood` converts one to the other).
  The tangent space of `D̃_β` at `w` is the preimage of `T D_β` under the derivative of the face
  projection `faceProj` taken inside the simplex (`FloerFaceNeighbourhood.thickTangent`), so that
  transversality of `f` to `D̃_β` in the full product is the linear condition
  `range df + T D̃_β = ⊤` (`FloerFaceNeighbourhood.IsTransverseAt`).
* Only the data `(D_β, r_β)` of the thickening datum of Definition 10.3.1 are given here
  (`FloerThickeningCore`); the module `E_β` and the map `λ_β` belong to the analytic part of the parent.
* Nothing asks for compactness of a moduli space, regularity, surjectivity of a linearised operator or
  the thickened `∂̄`-equation; the slices are pure data of the basepoint.  `D` and `H` are
  disjoint but `D̃_β` need not be disjoint from them, and intersection points of different
  `β` need not be distinct (only the `r_β` points of one `β` are).
* The slices `H ⊆ M` here and the hypersurfaces `Hⁱ ⊆ Δ` of the gluing section are different objects. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace ImplicitAtlas.Full.AN
open FloerMorse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]

/-- The ambient `M × S¹ × ℝ^m` of Definition 10.3.1 (i): the circle is Mathlib's `Circle` (the factor `S¹` of
`M × S¹ × ℝ`, with the angular coordinate `t` of `A₀` turned into a point of `Circle` by
`AddCircle.toCircle`), the last factor is the ambient space of the ordered coordinates of the simplex `Δ^m`
(`floerSimplex m`). -/
abbrev FloerAmbient (M : Type) (m : ℕ) : Type := M × Circle × (Fin m → ℝ)

/-- The model vector space of `FloerAmbient`. -/
abbrev FloerAmbientVec (E : Type) (m : ℕ) : Type := E × EuclideanSpace ℝ (Fin 1) × (Fin m → ℝ)

/-- The model with corners of `FloerAmbient`: that of `M`, that of `Circle`, and the vector space `ℝ^m`. -/
def floerAmbientModel (I : ModelWithCorners ℝ E B) (m : ℕ) :
    ModelWithCorners ℝ (FloerAmbientVec E m)
      (ModelProd B (ModelProd (EuclideanSpace ℝ (Fin 1)) (Fin m → ℝ))) :=
  I.prod ((𝓡 1).prod 𝓘(ℝ, Fin m → ℝ))

/-- The `j`-th barycentric weight of `Δ^m` in the ordered coordinates `0 ≤ y₀ ≤ ⋯ ≤ y_{m-1} ≤ 1`,
an affine function `y_j − y_{j−1}` (with `y_{−1} = 0`, `y_m = 1`); its vanishing is the `j`-th facet. -/
def floerWeight (m : ℕ) (j : Fin (m + 1)) (y : Fin m → ℝ) : ℝ :=
  (if h : j.val < m then y ⟨j.val, h⟩ else 1) -
    (if h : 0 < j.val then y ⟨j.val - 1, by have := j.isLt; omega⟩ else 0)

/-- The simplex of ordered coordinates is cut out by the nonnegativity of the weights: they are its facets. -/
theorem mem_floerSimplex_iff {m : ℕ} (y : Fin m → ℝ) :
    y ∈ floerSimplex m ↔ ∀ j : Fin (m + 1), 0 ≤ floerWeight m j y := by
  constructor
  · rintro ⟨hmono, hb⟩ j
    unfold floerWeight
    by_cases h1 : j.val < m <;> by_cases h2 : 0 < j.val
    · simp only [dif_pos h1, dif_pos h2]
      have : y ⟨j.val - 1, by omega⟩ ≤ y ⟨j.val, h1⟩ := hmono (by
        change j.val - 1 ≤ j.val
        omega)
      linarith
    · simp only [dif_pos h1, dif_neg h2]
      linarith [(hb ⟨j.val, h1⟩).1]
    · simp only [dif_neg h1, dif_pos h2]
      linarith [(hb ⟨j.val - 1, by have := j.isLt; omega⟩).2]
    · simp only [dif_neg h1, dif_neg h2]
      norm_num
  · intro h
    classical
    let g : ℕ → ℝ := fun i => if hi : i < m then y ⟨i, hi⟩ else 1
    have hstep : ∀ i, g i ≤ g (i + 1) := by
      intro i
      by_cases hi : i < m
      · have hw := h ⟨i + 1, by omega⟩
        unfold floerWeight at hw
        have e1 : (0 : ℕ) < i + 1 := Nat.succ_pos i
        by_cases hi1 : i + 1 < m
        · simp only [dif_pos hi1, e1, dif_pos, Nat.add_sub_cancel] at hw
          simp only [g, dif_pos hi, dif_pos hi1]
          linarith
        · simp only [dif_neg hi1, e1, dif_pos, Nat.add_sub_cancel] at hw
          simp only [g, dif_pos hi, dif_neg hi1]
          linarith
      · simp only [g, dif_neg hi, dif_neg (show ¬ i + 1 < m by omega)]
        exact le_rfl
    have hmono : Monotone g := monotone_nat_of_le_succ hstep
    have hy : ∀ j : Fin m, y j = g j.val := fun j => by simp [g, j.isLt]
    have hg0 : ∀ j : Fin m, 0 ≤ g j.val := by
      intro j
      have hw := h 0
      unfold floerWeight at hw
      have hm : 0 < m := by have := j.isLt; omega
      simp only [Fin.val_zero, dif_pos hm, lt_irrefl, dif_neg, not_false_eq_true, sub_zero] at hw
      have : g 0 = y ⟨0, hm⟩ := by simp [g, hm]
      have := hmono (Nat.zero_le j.val)
      linarith
    refine ⟨fun a b hab => ?_, fun j => ⟨?_, ?_⟩⟩
    · rw [hy a, hy b]
      exact hmono hab
    · rw [hy j]
      exact hg0 j
    · rw [hy j]
      have := hmono (show j.val ≤ m from j.isLt.le)
      simpa [g] using this

/-- The facets of `Δ^m` through the point `z`: the corner coordinates `ℝ^N_{≥0}` of the local models. -/
def FloerActiveFacet {M : Type} {m : ℕ} (z : FloerAmbient M m) : Type :=
  {j : Fin (m + 1) // floerWeight m j z.2.2 = 0}

variable (I) (m : ℕ)

/-- Type one local model of Definition 10.3.1 (i), `ℝ^N_{≥0} × ℝ^{N₀} ⊆ ℝ^N_{≥0} × ℝ^{N₀+2}`, at `z` in an
adapted chart `c` of the manifold `M × S¹ × ℝ^m`: with the normal map `p ∘ d(I ∘ c)` onto `ℝ²` whose kernel is the
tangent space, the two normal coordinates and the facet functions through `z` have jointly surjective
derivatives (so the `N` corner coordinates are independent of the normal ones, and `D` is transverse to all
corners of the ambient), and in the chart `D` is exactly the zero set of the normal coordinates inside
the simplex. -/
def HasCornerChartAt (carrier : Set (FloerAmbient M m))
    (tangent : ∀ z : FloerAmbient M m, Submodule ℝ (TangentSpace (floerAmbientModel I m) z))
    (z : FloerAmbient M m) : Prop :=
  ∃ c ∈ IsManifold.maximalAtlas (floerAmbientModel I m) ∞ (FloerAmbient M m), z ∈ c.source ∧
    ∃ p : FloerAmbientVec E m →L[ℝ] ℝ × ℝ, Function.Surjective p ∧
      (let φ := fun y => floerAmbientModel I m (c y)
       let normal := p.comp (mfderiv (floerAmbientModel I m) 𝓘(ℝ, FloerAmbientVec E m) φ z)
       tangent z = LinearMap.ker normal.toLinearMap ∧
       Function.Surjective (fun v : TangentSpace (floerAmbientModel I m) z =>
         ((normal v, fun j : FloerActiveFacet z =>
           (mfderiv (floerAmbientModel I m) 𝓘(ℝ, ℝ)
             (fun w : FloerAmbient M m => floerWeight m j.1 w.2.2) z v : ℝ)) :
           (ℝ × ℝ) × (FloerActiveFacet z → ℝ))) ∧
       ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0 ∧ y.2.2 ∈ floerSimplex m))

/-- Type two local model, `ℝ^{N+1}_{≥0} × ℝ^{N₀} ⊆ ℝ^N_{≥0} × ℝ^{N₀+3}`: as above, with one more
boundary coordinate `t ≥ 0` (a linear form in the chart) whose differential is independent of the two
normal coordinates and the `N` facets; `cond` constrains the value of `t` at `z` (`True`: any point of
the model, `· = 0`: points of the boundary `t = 0`). -/
def HasEssentialChartAt (carrier : Set (FloerAmbient M m))
    (tangent : ∀ z : FloerAmbient M m, Submodule ℝ (TangentSpace (floerAmbientModel I m) z))
    (z : FloerAmbient M m) (cond : ℝ → Prop) : Prop :=
  ∃ c ∈ IsManifold.maximalAtlas (floerAmbientModel I m) ∞ (FloerAmbient M m), z ∈ c.source ∧
    ∃ p : FloerAmbientVec E m →L[ℝ] ℝ × ℝ, Function.Surjective p ∧ ∃ t : FloerAmbientVec E m →L[ℝ] ℝ,
      (let φ := fun y => floerAmbientModel I m (c y)
       let normal := p.comp (mfderiv (floerAmbientModel I m) 𝓘(ℝ, FloerAmbientVec E m) φ z)
       tangent z = LinearMap.ker normal.toLinearMap ∧ cond (t (φ z)) ∧
       Function.Surjective (fun v : TangentSpace (floerAmbientModel I m) z =>
         (((normal v, t (mfderiv (floerAmbientModel I m) 𝓘(ℝ, FloerAmbientVec E m) φ z v)),
           fun j : FloerActiveFacet z =>
           (mfderiv (floerAmbientModel I m) 𝓘(ℝ, ℝ)
             (fun w : FloerAmbient M m => floerWeight m j.1 w.2.2) z v : ℝ)) :
           ((ℝ × ℝ) × ℝ) × (FloerActiveFacet z → ℝ))) ∧
       ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0 ∧ 0 ≤ t (φ y) ∧ y.2.2 ∈ floerSimplex m))

/-- Definition 10.3.1 (i): a compact smooth submanifold with corners `D ⊆ M × S¹ × Δ^m` of codimension two,
locally modelled on the two models above at each of its points (type one anywhere, or a type-two chart).
The carrier lies in the simplex since a point of `D` lies in the source of its own chart. `tangent` is the
tangent space, the kernel of the normal map of the chart (the full plane also at boundary points). -/
structure FloerCornerSubmanifold (I : ModelWithCorners ℝ E B) (M : Type) [TopologicalSpace M]
    [ChartedSpace B M] (m : ℕ) where
  carrier : Set (FloerAmbient M m)
  isCompact : IsCompact carrier
  tangent : ∀ z : FloerAmbient M m, Submodule ℝ (TangentSpace (floerAmbientModel I m) z)
  localModel : ∀ z ∈ carrier,
    HasCornerChartAt I m carrier tangent z ∨ HasEssentialChartAt I m carrier tangent z (fun _ => True)


variable {I} {m}

namespace FloerCornerSubmanifold
variable (D : FloerCornerSubmanifold I M m)

/-- `∂^{ess} D`: the points of `D` with a type-two chart whose boundary coordinate vanishes; by
Definition 10.3.1 (i) this is the closure of `∂D \ (M × S¹ × ∂Δ^m)`. -/
def essBoundary : Set (FloerAmbient M m) :=
  {z | z ∈ D.carrier ∧ HasEssentialChartAt I m D.carrier D.tangent z (· = 0)}

/-- `D \ ∂^{ess} D`. -/
def regular : Set (FloerAmbient M m) := D.carrier \ D.essBoundary

end FloerCornerSubmanifold

/-- Appendix C.1.1: a neighbourhood of the face `Δ^{[i₀…i_m]} ⊆ Δⁿ` is naturally parametrized by
`Δ^{[i₀…i_m]} × [0, ε)^{{1..n} \ {i₀..i_m}}`: an explicit smooth parametrization `param` of a relative
neighbourhood of the face with smooth inverse `invParam`, restricting to the face inclusion on
`Δ^m × {0}`. The normal coordinates are indexed by the `n − m` directions leaving the face. -/
structure FloerFaceNeighbourhood {m n : ℕ} (e : FloerSimplex.Face m n) where
  ε : ℝ
  ε_pos : 0 < ε
  param : (Fin m → ℝ) × (Fin (n - m) → ℝ) → (Fin n → ℝ)
  invParam : (Fin n → ℝ) → (Fin m → ℝ) × (Fin (n - m) → ℝ)
  param_face : ∀ x : FloerSimplex m,
    param (x.val, 0) = (FloerSimplex.faceInclusion e x).val
  param_mem : ∀ z ∈ collar m (n - m) ε, param z ∈ floerSimplex n
  param_smooth : ContDiffOn ℝ ∞ param (collar m (n - m) ε)
  param_left_inv : ∀ z ∈ collar m (n - m) ε, invParam (param z) = z
  invParam_smooth : ContDiffOn ℝ ∞ invParam (param '' collar m (n - m) ε)
  param_nbhd : ∃ U : Set (Fin n → ℝ), IsOpen U ∧
    (∀ x : FloerSimplex m, (FloerSimplex.faceInclusion e x).val ∈ U) ∧
    U ∩ floerSimplex n = param '' collar m (n - m) ε

/-- The face thickening of the gluing datum of one segment is a face neighbourhood. -/
def FloerSliceAt.toFaceNeighbourhood {n k : ℕ} {p : FloerMorsePath n k} {i : Fin k}
    (S : FloerSliceAt p i) : FloerFaceNeighbourhood (p.segmentFace i) where
  ε := S.ε
  ε_pos := S.ε_pos
  param := S.param
  invParam := S.invParam
  param_face := S.param_face
  param_mem := S.param_mem
  param_smooth := S.param_smooth
  param_left_inv := S.param_left_inv
  invParam_smooth := S.invParam_smooth
  param_nbhd := by
    obtain ⟨U, hU, hface, hUeq⟩ := S.param_nbhd
    exact ⟨U, hU, fun x => hface _ ⟨x, rfl⟩, hUeq⟩

namespace FloerFaceNeighbourhood
variable {n : ℕ} {e : FloerSimplex.Face m n} (N : FloerFaceNeighbourhood e)

/-- The projection `(a, c, y) ↦ (a, c, pr₁ (invParam y))` of the full product onto the face product
`M × S¹ × ℝ^m`; on points `(a, c, faceInclusion x)` it returns `(a, c, x)`. -/
def faceProj (w : FloerAmbient M n) : FloerAmbient M m :=
  (w.1, w.2.1, (N.invParam w.2.2).1)

/-- `D̃_β := (D_β \ ∂^{ess} D_β) × [0, ε)^{{1..n} \ {i₀..i_m}}` embedded in `M × S¹ × Δⁿ` through the
face neighbourhood (Appendix C.1.1). -/
def thick (D : FloerCornerSubmanifold I M m) : Set (FloerAmbient M n) :=
  {w | ∃ z ∈ collar m (n - m) N.ε,
    (w.1, w.2.1, z.1) ∈ D.regular ∧ w.2.2 = N.param z}

/-- The tangent space of `D̃_β` at `w`: the preimage of `T D_β` under the derivative of the face projection
taken inside the simplex (the normal directions of the face are all tangent to `D̃_β`). -/
def thickTangent (D : FloerCornerSubmanifold I M m) (w : FloerAmbient M n) :
    Submodule ℝ (TangentSpace (floerAmbientModel I n) w) :=
  (D.tangent (N.faceProj w)).comap
    (mfderivWithin (floerAmbientModel I n) (floerAmbientModel I m) (N.faceProj (M := M))
      {w' : FloerAmbient M n | w'.2.2 ∈ floerSimplex n} w)

/-- Transversality at `x` of a map `f` into the full product `M × S¹ × ℝⁿ` to `D̃_β`: the range of `df` and
the tangent space of `D̃_β` span everything. -/
def IsTransverseAt (D : FloerCornerSubmanifold I M m)
    {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    {HS : Type} [TopologicalSpace HS] (IS : ModelWithCorners ℝ ES HS)
    {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
    (f : S → FloerAmbient M n) (x : S) : Prop :=
  LinearMap.range (mfderiv IS (floerAmbientModel I n) f x).toLinearMap ⊔
    N.thickTangent D (f x) = ⊤

end FloerFaceNeighbourhood

namespace FloerCylinderTree
variable {k : ℕ} (T : FloerCylinderTree k)

/-- A non-nodal, non-marked point of the `i`-th piece: a point `q` of the normalization, over the
punctured piece (not `q_{i−1}`, `q_i`) and not one of the two sides of a bubble node. -/
def IsSmoothPoint (q : T.Preimage) : Prop :=
  q ∈ T.puncturedNorm (T.pieceOf q.1) ∧ ∀ (nd : Fin T.nBubble) (s : Fin 2), q ≠ T.bubbleNode nd s

open Classical in
/-- The number of bubble-node sides on the branch `c` (its special points other than the marked points). -/
def nodeSides (c : T.Branch) : ℕ :=
  (Finset.univ.filter fun a : Fin T.nBubble × Fin 2 => (T.bubbleNode a.1 a.2).1 = c).card

open Classical in
/-- The points `pt` make every bubble component stable: nodes plus marked points of the branch are
at least three. -/
def StabilizesBubbles {L : ℕ} (pt : Fin L → T.Preimage) : Prop :=
  ∀ c : T.Branch, T.IsBubbleBranch c →
    3 ≤ T.nodeSides c + (Finset.univ.filter fun i : Fin L => (pt i).1 = c).card

/-- The point of the main branch of the `i`-th piece with coordinate `q = (t, s)` of `A₀ⁱ`. -/
def mainPoint (i : Fin k) (q : Cylinder) : T.Preimage :=
  (T.main i, ((T.mainEquiv i).symm q).1)

end FloerCylinderTree

namespace FloerSmoothBuilding
variable {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} (u : FloerSmoothBuilding σ T p γminus γplus)

/-- `u₀` at a point `q` of the normalization. -/
def value (q : T.Preimage) : M := u.map (T.pieceOf q.1) q.1 q.2

/-- `(u₀, t ∘ A₀, ℓ₀ ∘ s ∘ A₀)` of Appendix C.1.1 at a point `q` of the normalization, with values in
`M × S¹ × ℝⁿ` (in fact in `M × S¹ × Δⁿ`, since the flow lines lie in the simplex). On a bubble
`A₀` is constant. -/
def trajectoryMap (q : T.Preimage) : FloerAmbient M n :=
  (u.value q, AddCircle.toCircle (T.cylinder (T.pieceOf q.1) q.1 q.2).1,
    (p.line (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) q.1 q.2).2).val)

end FloerSmoothBuilding

namespace FloerStratumFit
variable {n k : ℕ} {Orbit : Fin (n + 1) → Type} {st : FloerStratum n Orbit}
  {p : FloerMorsePath n k} {γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)}
  (F : FloerStratumFit st p γ)

/-- The `i`-th piece lies in the factor `r` of the stratum: `cut r ≤ i < cut (r+1)`. -/
def InBlock (r : Fin st.blocks) (i : Fin k) : Prop :=
  (F.cut r.castSucc).val ≤ i.val ∧ i.val < (F.cut r.succ).val

/-- `C_β` of Definition 10.3.2 (iii): the union of the irreducible components of the pieces of the factor `r`,
on the normalization. -/
def subcurve (T : FloerCylinderTree k) (r : Fin st.blocks) : Set T.Preimage :=
  {q | F.InBlock r (T.pieceOf q.1)}

end FloerStratumFit

/-- The data `(D_α, r_α)` of Definition 10.3.1 (i), (ii) over a face of dimension `m`: `r_α ≥ 1`, and
`D_α ⊆ M × S¹ × Δ^m` of codimension two. -/
structure FloerThickeningCore (I : ModelWithCorners ℝ E B) (M : Type) [TopologicalSpace M]
    [ChartedSpace B M] (m : ℕ) where
  D : FloerCornerSubmanifold I M m
  r : ℕ
  one_le_r : 1 ≤ r

section Slices
variable {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}

/-- Definition 10.3.2 (iii), (iv) and Appendix C.1.1. For each `β ∈ ι`: `r_β` distinct non-nodal, non-marked
points `point β` of `C_β` (`intersect_iff`: exactly the smooth points of `C_β` whose image under
`(u₀, t∘A₀, ℓ₀∘s∘A₀)` lies in `D̃_β`, equivalently in `D_β` by `mem_thick_iff_faceProj`) at which the map is
transverse to `D̃_β` in the full product (`transverse`), while `C_β` misses `∂^{ess} D_β`
(`avoids_ess`, for all its points, nodes included). `index` is the explicit reindexing
`Σ_β Fin r_β ≃ Fin r`, `r = Σ_β r_β`, of the intersection points `x₀ⁱ` and of the repeated
submanifolds `Dᵢ` (`pointOf`, `thickSet`); intersection points of different `β` need not be distinct. -/
structure FloerIntersections {ι : Type} [Fintype ι]
    (u : FloerSmoothBuilding σ T p γminus γplus) (F : FloerStratumFit st p u.orbit)
    (block : ι → Fin st.blocks)
    (th : ∀ β, FloerThickeningCore I M (st.blockDim (block β)))
    (nb : ∀ r : Fin st.blocks, FloerFaceNeighbourhood (st.blockFace r)) where
  point : ∀ β, Fin (th β).r → T.Preimage
  point_injective : ∀ β, Function.Injective (point β)
  point_smooth : ∀ β a, T.IsSmoothPoint (point β a)
  point_mem : ∀ β a, point β a ∈ F.subcurve T (block β)
  intersect_iff : ∀ β (q : T.Preimage), T.IsSmoothPoint q → q ∈ F.subcurve T (block β) →
    (u.trajectoryMap q ∈ (nb (block β)).thick (th β).D ↔ ∃ a, point β a = q)
  avoids_ess : ∀ β (q : T.Preimage), q ∈ F.subcurve T (block β) →
    q ∈ T.puncturedNorm (T.pieceOf q.1) →
    (nb (block β)).faceProj (u.trajectoryMap q) ∉ (th β).D.essBoundary
  transverse : ∀ β a, (nb (block β)).IsTransverseAt (th β).D 𝓘(ℝ, ℂ)
    (fun x : RiemannSphere => u.trajectoryMap ((point β a).1, x)) (point β a).2
  index : (Σ β : ι, Fin (th β).r) ≃ Fin (∑ β : ι, (th β).r)


omit [TopologicalSpace M] in
/-- The face projection recovers the face coordinates. -/
theorem FloerFaceNeighbourhood.faceProj_faceInclusion {m n : ℕ} {e : FloerSimplex.Face m n}
    (N : FloerFaceNeighbourhood e) (a : M) (c : Circle) (x : FloerSimplex m) :
    N.faceProj (a, c, (FloerSimplex.faceInclusion e x).val) = (a, c, x.val) := by
  have hz : ((x.val, (0 : Fin (n - m) → ℝ)) : (Fin m → ℝ) × (Fin (n - m) → ℝ)) ∈
      collar m (n - m) N.ε := ⟨x.property, fun _ => ⟨le_rfl, N.ε_pos⟩⟩
  have h := N.param_left_inv _ hz
  rw [N.param_face x] at h
  simp only [FloerFaceNeighbourhood.faceProj, h]

/-- A point of `D \ ∂^{ess} D` lies in `D̃` with normal coordinates `0`. -/
theorem FloerFaceNeighbourhood.mem_thick_of_mem_regular {m n : ℕ} {e : FloerSimplex.Face m n}
    (N : FloerFaceNeighbourhood e) (D : FloerCornerSubmanifold I M m) {a : M} {c : Circle}
    {x : FloerSimplex m} (h : (a, c, x.val) ∈ D.regular) :
    (a, c, (FloerSimplex.faceInclusion e x).val) ∈ N.thick D :=
  ⟨(x.val, 0), ⟨x.property, fun _ => ⟨le_rfl, N.ε_pos⟩⟩, h, (N.param_face x).symm⟩

/-- On the face, `D̃ ∩ (M × S¹ × Δ^m) = D \ ∂^{ess} D`. -/
theorem FloerFaceNeighbourhood.mem_thick_iff {m n : ℕ} {e : FloerSimplex.Face m n}
    (N : FloerFaceNeighbourhood e) (D : FloerCornerSubmanifold I M m) (a : M) (c : Circle)
    (x : FloerSimplex m) :
    (a, c, (FloerSimplex.faceInclusion e x).val) ∈ N.thick D ↔ (a, c, x.val) ∈ D.regular := by
  constructor
  · rintro ⟨z, hz, hreg, hpar⟩
    have hz0 : ((x.val, (0 : Fin (n - m) → ℝ)) : (Fin m → ℝ) × (Fin (n - m) → ℝ)) ∈
        collar m (n - m) N.ε := ⟨x.property, fun _ => ⟨le_rfl, N.ε_pos⟩⟩
    have h1 := N.param_left_inv z hz
    have h2 := N.param_left_inv _ hz0
    have hpar' : N.param z = N.param (x.val, 0) := by rw [N.param_face x]; exact hpar.symm
    have hzz : z = (x.val, 0) := by rw [← h1, hpar', h2]
    simpa [hzz] using hreg
  · exact N.mem_thick_of_mem_regular D

/-- The flow lines of the factor lie in its face. -/
theorem FloerStratumFit.line_mem_blockSimplex {n k : ℕ} {Orbit : Fin (n + 1) → Type}
    {st : FloerStratum n Orbit} {p : FloerMorsePath n k}
    {γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)} (F : FloerStratumFit st p γ)
    {r : Fin st.blocks} {i : Fin k} (h : F.InBlock r i) (s : ℝ) :
    p.line i s ∈ st.blockSimplex r :=
  F.inside r i h.1 h.2 s


/-- On `C_β` the third component of `(u₀, t∘A₀, ℓ₀∘s∘A₀)` is the image of a point of the face, and the face
projection recovers its face coordinates. -/
theorem FloerSmoothBuilding.exists_face_point {symp : SymplecticStructure I M} {n k : ℕ}
    {σ : FloerHamiltonianSimplex symp n} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    {γminus : σ.Orbit 0} {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
    (u : FloerSmoothBuilding σ T p γminus γplus) (F : FloerStratumFit st p u.orbit)
    {r : Fin st.blocks} {q : T.Preimage} (hq : q ∈ F.subcurve T r)
    (N : FloerFaceNeighbourhood (st.blockFace r)) :
    ∃ x : FloerSimplex (st.blockDim r),
      u.trajectoryMap q = (u.value q,
        AddCircle.toCircle (T.cylinder (T.pieceOf q.1) q.1 q.2).1,
        (FloerSimplex.faceInclusion (st.blockFace r) x).val) ∧
      N.faceProj (u.trajectoryMap q) = (u.value q,
        AddCircle.toCircle (T.cylinder (T.pieceOf q.1) q.1 q.2).1, x.val) := by
  obtain ⟨x, hx⟩ := F.line_mem_blockSimplex hq (T.cylinder (T.pieceOf q.1) q.1 q.2).2
  refine ⟨x, ?_, ?_⟩
  · simp only [FloerSmoothBuilding.trajectoryMap, hx]
  · have : u.trajectoryMap q = (u.value q,
        AddCircle.toCircle (T.cylinder (T.pieceOf q.1) q.1 q.2).1,
        (FloerSimplex.faceInclusion (st.blockFace r) x).val) := by
      simp only [FloerSmoothBuilding.trajectoryMap, hx]
    rw [this]
    exact N.faceProj_faceInclusion _ _ x

/-- A point of `C_β` is sent into `D̃_β` iff its face coordinates lie in `D_β \ ∂^{ess} D_β`. -/
theorem FloerSmoothBuilding.mem_thick_iff_faceProj {symp : SymplecticStructure I M} {n k : ℕ}
    {σ : FloerHamiltonianSimplex symp n} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    {γminus : σ.Orbit 0} {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
    (u : FloerSmoothBuilding σ T p γminus γplus) (F : FloerStratumFit st p u.orbit)
    {r : Fin st.blocks} {q : T.Preimage} (hq : q ∈ F.subcurve T r)
    (N : FloerFaceNeighbourhood (st.blockFace r)) (D : FloerCornerSubmanifold I M (st.blockDim r)) :
    u.trajectoryMap q ∈ N.thick D ↔ N.faceProj (u.trajectoryMap q) ∈ D.regular := by
  obtain ⟨x, h1, h2⟩ := u.exists_face_point F hq N
  rw [h2, h1]
  exact N.mem_thick_iff D _ _ x

/-! ### Codimension one -/

/-- The codimension one analogue of `HasCodimTwoChart` of `TargetGeometry` (Appendix C.1.2). -/
def HasCodimOneChart (carrier bdry : Set M)
    (tangent : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) : Prop :=
  ∃ c ∈ IsManifold.maximalAtlas I ∞ M, x ∈ c.source ∧
    ∃ p : E →L[ℝ] ℝ, Function.Surjective p ∧
      (let φ := fun y => I (c y)
       let normal := p.comp (mfderiv I 𝓘(ℝ, E) φ x)
       Function.Surjective normal ∧
       tangent x = LinearMap.ker normal.toLinearMap ∧
       ((x ∉ bdry ∧ ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0) ∧ y ∉ bdry) ∨
        (x ∈ bdry ∧ ∃ t : E →L[ℝ] ℝ, (∃ w, p w = 0 ∧ t w = 1) ∧
          ∀ y ∈ c.source, (y ∈ carrier ↔ p (φ y) = 0 ∧ 0 ≤ t (φ y)) ∧
            (y ∈ bdry ↔ p (φ y) = 0 ∧ t (φ y) = 0))))

/-- A codimension one submanifold with boundary of `M`, parallel to `CodimTwoSubmanifold` of
`TargetGeometry` (no closedness or compactness). -/
structure CodimOneSubmanifold (I : ModelWithCorners ℝ E B) (M : Type) [TopologicalSpace M]
    [ChartedSpace B M] where
  manifold : IsManifold I ∞ M
  finite : FiniteDimensional ℝ E
  carrier : Set M
  bdry : Set M
  bdry_subset : bdry ⊆ carrier
  tangent : ∀ x : M, Submodule ℝ (TangentSpace I x)
  localModel : ∀ x ∈ carrier, HasCodimOneChart (I := I) carrier bdry tangent x

namespace FloerCylinderTree
variable {k : ℕ} (T : FloerCylinderTree k)

/-- The main component of the `i`-th piece is unstable (its only special points are the two marked points,
no bubble node on it) and `ℓ₀ⁱ` is constant. -/
def IsUnstableConstantMain {n : ℕ} (p : FloerMorsePath n k) (i : Fin k) : Prop :=
  T.nodeSides (T.main i) = 0 ∧ ∀ s t : ℝ, p.line i s = p.line i t

end FloerCylinderTree

namespace FloerSmoothBuilding
variable {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} (u : FloerSmoothBuilding σ T p γminus γplus)

/-- `s ↦ u₀ⁱ(t, s)` on the main cylinder, so that `∂ₛu₀` is its derivative. -/
def mainFlowLine (i : Fin k) (t : AngleCircle) : ℝ → M :=
  fun s => T.mainCylinderMap u.map i (t, s)

end FloerSmoothBuilding


/-- Appendix C.1.2: points `p₁, …, p_L` (distinct, non-nodal) forming a minimal such set stabilising all
bubble components, and a codimension two submanifold with boundary `D ⊆ M` with `u₀(pᵢ) ∈ D` transversally. -/
structure FloerBubbleSlice (u : FloerSmoothBuilding σ T p γminus γplus) where
  count : ℕ
  point : Fin count → T.Preimage
  point_injective : Function.Injective point
  point_smooth : ∀ i, T.IsSmoothPoint (point i)
  stabilizes : T.StabilizesBubbles point
  minimal : ∀ (L : ℕ) (q : Fin L → T.Preimage), Function.Injective q →
    (∀ j, T.IsSmoothPoint (q j)) → T.StabilizesBubbles q → count ≤ L
  D : CodimTwoSubmanifold I M
  mem : ∀ i, u.value (point i) ∈ D.carrier
  transverse : ∀ i, IsTransverseAt 𝓘(ℝ, ℂ)
    (fun x : RiemannSphere => u.map (T.pieceOf (point i).1) (point i).1 x) (point i).2 D

/-- Appendix C.1.2: exactly one non-nodal point `p′ⱼ` (given by its piece and its `(t, s)`-coordinate) on every
unstable main component over which `ℓ₀` is constant, and none elsewhere, and a codimension one submanifold
with boundary `H ⊆ M` with `u₀(p′ⱼ) ∈ H` and `∂ₛu₀(p′ⱼ)` transverse to `H`. -/
structure FloerMainSlice (u : FloerSmoothBuilding σ T p γminus γplus) where
  count : ℕ
  pieceIndex : Fin count → Fin k
  coord : Fin count → Cylinder
  point_smooth : ∀ j, T.IsSmoothPoint (T.mainPoint (pieceIndex j) (coord j))
  unstable : ∀ j, T.IsUnstableConstantMain p (pieceIndex j)
  exactlyOne : ∀ i, T.IsUnstableConstantMain p i → ∃! j, pieceIndex j = i
  H : CodimOneSubmanifold I M
  mem : ∀ j, u.mainFlowLine (pieceIndex j) (coord j).1 (coord j).2 ∈ H.carrier
  transverse : ∀ j,
    Submodule.span ℝ {(mfderiv 𝓘(ℝ, ℝ) I (u.mainFlowLine (pieceIndex j) (coord j).1)
        (coord j).2 (1 : ℝ) : TangentSpace I (u.mainFlowLine (pieceIndex j) (coord j).1 (coord j).2))} ⊔
      H.tangent (u.mainFlowLine (pieceIndex j) (coord j).1 (coord j).2) = ⊤

/-- The three kinds of slices of Appendix C.1.1–C.1.2 over a smooth building and the stratification data
`Dm` of the gluing datum, for a finite index set `ι` of thickening data: `intersection` (thickened intersection
with the `D_β`, reindexed), `bubbleSlice` (`D ⊆ M` through `pᵢ`) and `mainSlice` (`H ⊆ M` through `p′ᵢ`), kept
separate. `block β` is the factor of the stratum over which `β` lives, `thickening β` its `(D_β, r_β)`, and
`faceNbhd r` the parametrization of a neighbourhood of the face of the factor `r`. `D` and `H` are disjoint. -/
structure FloerSlices (u : FloerSmoothBuilding σ T p γminus γplus)
    (Dm : FloerMorseDeformation σ.Orbit p u.orbit st) (ι : Type) [Fintype ι] where
  block : ι → Fin st.blocks
  thickening : ∀ β, FloerThickeningCore I M (st.blockDim (block β))
  faceNbhd : ∀ r : Fin st.blocks, FloerFaceNeighbourhood (st.blockFace r)
  intersection : FloerIntersections u Dm.fit block thickening faceNbhd
  bubbleSlice : FloerBubbleSlice u
  mainSlice : FloerMainSlice u
  disjoint : Disjoint bubbleSlice.D.carrier mainSlice.H.carrier

namespace FloerIntersections
variable {ι : Type} [Fintype ι] {u : FloerSmoothBuilding σ T p γminus γplus}
  {F : FloerStratumFit st p u.orbit} {block : ι → Fin st.blocks}
  {th : ∀ β, FloerThickeningCore I M (st.blockDim (block β))}
  {nb : ∀ r : Fin st.blocks, FloerFaceNeighbourhood (st.blockFace r)}
  (X : FloerIntersections u F block th nb)

/-- The reindexed intersection point `x₀ᵃ`, `1 ≤ a ≤ r`. -/
def pointOf (a : Fin (∑ β : ι, (th β).r)) : T.Preimage :=
  X.point (X.index.symm a).1 (X.index.symm a).2

/-- The reindexed submanifold `Dₐ ⊆ M × S¹ × Δⁿ` (`D̃_β` repeated `r_β` times). -/
def thickSet (a : Fin (∑ β : ι, (th β).r)) : Set (FloerAmbient M n) :=
  (nb (block (X.index.symm a).1)).thick (th (X.index.symm a).1).D

/-- `(u₀, t∘A₀, ℓ₀∘s∘A₀)(x₀ᵃ) ∈ Dₐ`. -/
theorem incidence (a : Fin (∑ β : ι, (th β).r)) :
    u.trajectoryMap (X.pointOf a) ∈ X.thickSet a :=
  (X.intersect_iff (X.index.symm a).1 (X.pointOf a) (X.point_smooth _ _)
    (X.point_mem _ _)).2 ⟨_, rfl⟩

/-- The intersection of `(u₀, t∘A₀, ℓ₀∘s∘A₀)` with `Dₐ` at `x₀ᵃ` is transverse in the full product. -/
theorem isTransverse (a : Fin (∑ β : ι, (th β).r)) :
    (nb (block (X.index.symm a).1)).IsTransverseAt (th (X.index.symm a).1).D 𝓘(ℝ, ℂ)
      (fun x : RiemannSphere => u.trajectoryMap ((X.pointOf a).1, x)) (X.pointOf a).2 :=
  X.transverse _ _

end FloerIntersections

end Slices

end ImplicitAtlas.Full.AN
end
