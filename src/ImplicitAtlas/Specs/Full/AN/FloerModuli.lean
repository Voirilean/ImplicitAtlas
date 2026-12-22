import ImplicitAtlas.Specs.Full.AN.Floer.FloerDeformedMap

/-!
# The local Floer moduli space `M̄(M)` (Pardon, arXiv:1309.2370v6, Appendix C.1.5, p. 169)

A point of `M̄(M)` is a tuple `(α, w, y, u, e, {xⁱ})` subject to the conditions (i)–(vii) of C.1.5.
The pieces were fixed by the earlier modules, and this file only assembles them:

* (i)–(iii): `α ∈ ℂ^d × (ℝ^{k-1}_{≥0})^{≤𝔰}`, `w ∈ ∏ (Hⁱ)^{≤𝔰}`, `y ∈ ℝ^*` and the marked points
  `xⁱ` are the fields of `FloerLocalInput.Parameters` (`admissible`, `small`, `slice`);
  `e ∈ E` is `FloerLocalInput.Coefficients`;
* (iv): smoothness, finite energy and the asymptotics are `FloerDeformedMap.IsSmooth`,
  `HasFiniteEnergy`, `IsAsymptotic`; here are added the incidences `u(pᵢ) ∈ D°`, `u(p′ᵢ) ∈ H°`
  (`BubbleIncidence`, `MainIncidence`);
* (vi): the marks are smooth points of `C_α` (not nodes), the map `(u, t∘A_y, ℓ_{α,w}∘s∘A_y)`
  sends `xⁱ` into `Dᵢ` and is transverse to it there (`MarkConditions`);
* (vii): the equation `(C.1.7)` together with the trajectory relation for `ℓ_{α,w}`
  (`FloerDeformedMap.IsSolution`).

The trajectory `ℓ_{α,w}` is, in the paper, the unique solution of its defining relation; it is
therefore not recorded as an additional coordinate of a point but is quantified existentially, together
with a representative of `u` on the normalization (`FloerLocalModuli.exists_rep`). A point records
the parameters, the coefficient vector `e` and the *graph of `u`* inside `C̄^$ × M`
(`FloerLocalModuli.dataGraph`: the retained points of `C_α` with the value of `u`, and the circles
over the genuine ends with the value `γᵢ(t)`), so that two representatives differing only at points
where `u` is not defined give the same point.

The topology is the one of C.1.5: the product topology on the coordinates `α ∈ M̄`, `w`, `y`, `xⁱ`
and `e` (with the canonical topology of the finite dimensional space `E`), and the Hausdorff
topology on the graph of `u` inside `C̄^$ × M`. A metric on `C̄^$ × M` is needed for the latter; it
is an *input* (`FloerGraphMetric`) with the hypothesis that it induces the topology of `C̄^$ × M`.

Nothing is assumed about compactness, regularity or the Fredholm property of `M̄(M)`; the regular
locus `M̄(M)^reg` (C.1.6) is not part of this file, and the statement that the basepoint
`(0, 0, 0, u₀, e₀, {xⁱ₀})` is a point of `M̄(M)` is not asserted here.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
namespace ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]

namespace FloerObstruction
variable {ι : Type} {r : ι → ℕ} (V : ∀ β, FloerObstruction (r β))

/-- The canonical topology of the finite dimensional real vector space `E = ⨁ E_β`: the coarsest
topology making every linear functional continuous. -/
def linearTopology : TopologicalSpace (Total V) :=
  ⨅ f : Total V →ₗ[ℝ] ℝ, TopologicalSpace.induced f inferInstance

end FloerObstruction

namespace FloerLocalInput
variable (L : FloerLocalInput I M)

/-- The `i`-th marked point `xⁱ` (`1 ≤ i ≤ r`) of the parameters, as a point of the normalization: the
branch is the one of the base intersection point `x₀ⁱ`, the coordinate is the `i`-th mark coordinate. -/
def mark (a : L.Parameters) (i : Fin L.S.markCount) : L.T.Preimage :=
  ((L.S.intersection.pointOf i).1, a.z.2.2.2 i)

/-- At the base parameters the mark `xⁱ` is the base intersection point `x₀ⁱ`. -/
theorem mark_origin_eq_pointOf (i : Fin L.S.markCount) :
    L.mark L.origin i = L.S.intersection.pointOf i :=
  rfl

/-- The mark `xⁱ` is the moving mark of the corresponding summand `β` of the map `λ`
(`FloerSlices.movingMark`), under the reindexing `Σ_β Fin r_β ≃ Fin r`. -/
theorem movingMark_eq_mark (a : L.Parameters) (β : L.ι) (c : Fin (L.S.thickening β).r) :
    L.S.movingMark L.D a.z β c = L.mark a (L.S.intersection.index ⟨β, c⟩) := by
  have h := L.S.intersection.index.symm_apply_apply ⟨β, c⟩
  simp only [FloerLocalInput.mark, FloerSlices.movingMark, FloerIntersections.pointOf]
  rw [h]

/-- The map `(u, t ∘ A_y, ℓ_{α,w} ∘ s ∘ A_y)` of C.1.5 (vi) into `M × S¹ × Δⁿ ⊆ M × S¹ × ℝⁿ`, at a point
`q` of the normalization, for a representative `f` of `u` and a trajectory `ℓ`. -/
def trajectoryMap (a : L.Parameters) (ℓ : Fin L.k → ℝ → FloerSimplex L.n)
    (f : L.T.Preimage → M) (q : L.T.Preimage) : FloerAmbient M L.n :=
  (f q, AddCircle.toCircle (L.cylinder a q).1, (L.simplexPoint a ℓ q).val)

/-- At the base parameters this is the map `(u₀, t ∘ A₀, ℓ₀ ∘ s ∘ A₀)` of the building. -/
theorem trajectoryMap_origin (q : L.T.Preimage) :
    L.trajectoryMap L.origin L.p.line L.u.value q = L.u.trajectoryMap q := by
  simp only [trajectoryMap, simplexPoint, FloerSmoothBuilding.trajectoryMap, L.cylinder_origin]

/-- The point of the base `M̄` of gluing parameters determined by the parameters. -/
def paramBase (a : L.Parameters) : FloerBrokenSource.Base L :=
  ⟨L.alpha a, a.admissible.1.1, a.small⟩

/-- The point `p_i` (`1 ≤ i ≤ L`) of C.1.2 on the normalization (it descends to `C_α`). -/
def bubblePoint (i : Fin L.S.bubbleSlice.count) : L.T.Preimage := L.S.bubbleSlice.point i

/-- The point `p′_j` (`1 ≤ j ≤ L′`) of C.1.2 on the normalization (it descends to `C_α`). -/
def mainSlicePoint (j : Fin L.S.mainSlice.count) : L.T.Preimage :=
  L.T.mainPoint (L.S.mainSlice.pieceIndex j) (L.S.mainSlice.coord j)

end FloerLocalInput

namespace FloerLocalModuli
open FloerBrokenSource FloerDeformedMap

variable (L : FloerLocalInput I M)

/-- (C.1.5 iv) `u(pᵢ) ∈ D°` for `1 ≤ i ≤ L`: the point `pᵢ` is a retained point of `C_α` and `u` takes
a value in the interior `D° = D \ ∂D` of the codimension two slice. -/
def BubbleIncidence (d : Data L) : Prop :=
  ∀ i : Fin L.S.bubbleSlice.count,
    (L.bubblePoint i).2 ∈ branch L d (L.bubblePoint i).1 ∧
      d.map (L.bubblePoint i) ∈ L.S.bubbleSlice.D.interior

/-- (C.1.5 iv) `u(p′ᵢ) ∈ H°` for `1 ≤ i ≤ L′`: the point `p′ᵢ` is a retained point of `C_α` and `u` takes
a value in the interior `H° = H \ ∂H` of the codimension one slice. -/
def MainIncidence (d : Data L) : Prop :=
  ∀ j : Fin L.S.mainSlice.count,
    (L.mainSlicePoint j).2 ∈ branch L d (L.mainSlicePoint j).1 ∧
      d.map (L.mainSlicePoint j) ∈ L.S.mainSlice.H.carrier \ L.S.mainSlice.H.bdry

/-- (C.1.5 vi) For `1 ≤ i ≤ r`: the mark `xⁱ` is a smooth non-nodal retained point of `C_α`,
`(id_{M×S¹} × ℓ_{α,w})((u × A_y)(xⁱ)) ∈ Dᵢ`, and the intersection is transverse (in the full product
`M × S¹ × ℝⁿ`, as in the base intersection of C.1.1). -/
def MarkConditions (d : Data L) : Prop :=
  ∀ i : Fin L.S.markCount,
    L.T.IsSmoothPoint (L.mark d.a i) ∧
    (L.mark d.a i).2 ∈ branch L d (L.mark d.a i).1 ∧
    L.trajectoryMap d.a d.ℓ d.map (L.mark d.a i) ∈ L.S.intersection.thickSet i ∧
    (L.S.faceNbhd (L.S.block (L.S.intersection.index.symm i).1)).IsTransverseAt
      (L.S.thickening (L.S.intersection.index.symm i).1).D 𝓘(ℝ, ℂ)
      (fun x : RiemannSphere => L.trajectoryMap d.a d.ℓ d.map ((L.mark d.a i).1, x))
      (L.mark d.a i).2

/-- The conditions (i)–(vii) of C.1.5 on a representative `(a, ℓ, u, e)`. The conditions (i)–(iii)
(`α ∈ ℂ^d × (ℝ^{k-1}_{≥0})^{≤𝔰}` with small gluing, `w ∈ ∏ (Hⁱ)^{≤𝔰}`, `y ∈ ℝ^*`) are part of
`d.a : L.Parameters`, and (v) is `d.param : L.Coefficients`. No compactness, regularity or
Fredholm condition appears. -/
structure IsPoint (d : Data L) : Prop where
  /-- (iv) `u` is smooth on the normalization and single-valued on `C_α` -/
  smooth : IsSmooth L d
  /-- (iv) `u` is asymptotic to `γᵢ` at `qᵢ` whenever the gluing parameter at `qᵢ` vanishes -/
  asymptotic : IsAsymptotic L d
  /-- (iv) `u` has finite energy -/
  finiteEnergy : HasFiniteEnergy L d
  /-- (iv) `u(pᵢ) ∈ D°` -/
  bubbleIncidence : BubbleIncidence L d
  /-- (iv) `u(p′ᵢ) ∈ H°` -/
  mainIncidence : MainIncidence L d
  /-- (vi) the moving marks -/
  marks : MarkConditions L d
  /-- (vii) the equation (C.1.7) and the relation defining `ℓ_{α,w}` -/
  equation : IsSolution L d

/-- (i) The gluing parameters lie in `(ℝ^{k-1}_{≥0})^{≤𝔰}`: they are nonnegative and vanish at the
forced breaks of the stratum. -/
theorem alpha_mem_breakParams (a : L.Parameters) : (L.alpha a).main ∈ L.Dm.breakParams :=
  a.admissible.1.1

/-- (ii) The transverse Morse coordinates `w` lie in the slices `(Hⁱ)^{≤𝔰}`. -/
theorem weights_mem (a : L.Parameters) (i : L.p.Nonconstant) : a.w i ∈ L.Dm.sliceWithin i :=
  a.slice i

/-- (iii) The cylinder parameter `y` lies in the admissible neighbourhood of `0`. -/
theorem cylinderParam_mem (a : L.Parameters) : a.z.2.2.1 ∈ L.D.U :=
  a.admissible.1.2

/-- The graph of `u` in `C̄^$ × M` for a representative: the retained points of `C_α` with the value of
`u`, and the circle over each genuine end `qᵢ` with the values `γᵢ(t)` of the extension of C.1.5. -/
def dataGraph (d : Data L) : Set (Total L × M) :=
  {p | (∃ (q : L.T.Preimage) (hq : q.2 ∈ branch L d q.1),
        p = (⟨base L d, point L d q hq⟩, d.map q)) ∨
    ∃ i, isEnd L (L.alpha d.a) i ∧ ∃ t : AngleCircle,
      p = (⟨base L d, circle L (base L d) i (AddCircle.toCircle t)⟩, (L.u.orbit i).angleLoop t)}

/-- The graph lies over the point `α` of `M̄`. -/
theorem dataGraph_fst (d : Data L) {p : Total L × M} (hp : p ∈ dataGraph L d) :
    p.1.1 = base L d := by
  rcases hp with ⟨q, hq, rfl⟩ | ⟨i, hi, t, rfl⟩ <;> rfl

/-- The retained points of `C_α` lie on the graph, with the value of `u`. -/
theorem mem_dataGraph_curve (d : Data L) (q : L.T.Preimage) (hq : q.2 ∈ branch L d q.1) :
    (⟨base L d, point L d q hq⟩, d.map q) ∈ dataGraph L d :=
  Or.inl ⟨q, hq, rfl⟩

/-- The circle over a genuine end lies on the graph, with the value of the orbit. -/
theorem mem_dataGraph_circle (d : Data L) {i : Fin (L.k + 1)} (hi : isEnd L (L.alpha d.a) i)
    (t : AngleCircle) :
    (⟨base L d, circle L (base L d) i (AddCircle.toCircle t)⟩, (L.u.orbit i).angleLoop t) ∈
      dataGraph L d :=
  Or.inr ⟨i, hi, t, rfl⟩

end FloerLocalModuli

/-- The local Floer moduli space `M̄(M)` of C.1.5 (as a set of points; its topology is
`FloerLocalModuli.topology`). A point is given by the parameters `(α, w, y, {xⁱ})`, the coefficient vector
`e ∈ E` and the graph of `u` inside `C̄^$ × M`, and `exists_rep` states that they come from a
representative `(ℓ, u)` satisfying (i)–(vii) (`FloerLocalModuli.IsPoint`) with that graph. -/
@[ext]
structure FloerLocalModuli (L : FloerLocalInput I M) where
  /-- `(α, w, y, {xⁱ})` -/
  param : L.Parameters
  /-- `e ∈ E` -/
  coeff : L.Coefficients
  /-- the graph of `u` inside `C̄^$ × M` -/
  graph : Set (FloerBrokenSource.Total L × M)
  /-- a representative of `u` and the trajectory `ℓ_{α,w}` with the conditions (i)–(vii) -/
  exists_rep : ∃ (ℓ : Fin L.k → ℝ → FloerSimplex L.n) (f : L.T.Preimage → M),
    FloerLocalModuli.IsPoint L ⟨param, ℓ, f, coeff⟩ ∧
      graph = FloerLocalModuli.dataGraph L ⟨param, ℓ, f, coeff⟩

namespace FloerLocalModuli
open FloerBrokenSource FloerDeformedMap

variable {L : FloerLocalInput I M}

/-- The point of `M̄(M)` determined by a representative satisfying (i)–(vii). -/
def ofData (d : Data L) (h : IsPoint L d) : FloerLocalModuli L :=
  ⟨d.a, d.param, dataGraph L d, d.ℓ, d.map, h, rfl⟩

/-- Every point of `M̄(M)` is the point of a representative. -/
theorem exists_data (m : FloerLocalModuli L) :
    ∃ (d : Data L) (h : IsPoint L d), ofData d h = m := by
  obtain ⟨ℓ, f, h, hg⟩ := m.exists_rep
  exact ⟨⟨m.param, ℓ, f, m.coeff⟩, h, FloerLocalModuli.ext rfl rfl hg.symm⟩

/-- The point of `M̄` under a point of `M̄(M)` (the projection `M̄(M) → M̄`). -/
def toBase (m : FloerLocalModuli L) : Base L := L.paramBase m.param

/-- A point of `M̄(M)` has its graph over its point of `M̄`. -/
theorem graph_fst (m : FloerLocalModuli L) {p : Total L × M} (hp : p ∈ m.graph) :
    p.1.1 = m.toBase := by
  obtain ⟨ℓ, f, h, hg⟩ := m.exists_rep
  rw [hg] at hp
  exact dataGraph_fst L ⟨m.param, ℓ, f, m.coeff⟩ hp

/-- The Hausdorff topology on the subsets of a pseudo-extended-metric space: generated by the balls
`{t | d_H(s, t) < ε}` of the Hausdorff extended distance. -/
def hausdorffTopology {X : Type} (ρ : PseudoEMetricSpace X) : TopologicalSpace (Set X) :=
  letI := ρ
  TopologicalSpace.generateFrom
    {U | ∃ (s : Set X) (ε : ℝ≥0∞), 0 < ε ∧ U = {t | EMetric.hausdorffEdist s t < ε}}

end FloerLocalModuli

/-- The input for the Hausdorff topology on the graphs of `u` (C.1.5): an extended pseudo-metric on
`C̄^$ × M`, together with the statement that it induces the topology of `C̄^$ × M` (the product of
the topology of `C̄^$` and the one of `M`). Whether such a metric exists is not asserted. -/
structure FloerGraphMetric (L : FloerLocalInput I M) where
  /-- the metric on `C̄^$ × M` -/
  metric : PseudoEMetricSpace (FloerBrokenSource.Total L × M)
  /-- the metric is compatible with the topology of `C̄^$ × M` -/
  compatible : metric.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace (FloerBrokenSource.Total L × M))

namespace FloerLocalModuli
open FloerBrokenSource FloerDeformedMap

variable (L : FloerLocalInput I M)

/-- The topology of `M̄(M)` of C.1.5: the product topology on `α ∈ M̄`, `w`, `y`, `{xⁱ}` and `e ∈ E`
(with its canonical topology), and the Hausdorff topology on the graph of `u` inside `C̄^$ × M`. -/
def topology (G : FloerGraphMetric L) : TopologicalSpace (FloerLocalModuli L) :=
  letI : TopologicalSpace (Set (Total L × M)) := hausdorffTopology G.metric
  letI : TopologicalSpace L.Coefficients := FloerObstruction.linearTopology L.V
  TopologicalSpace.induced
    (fun m : FloerLocalModuli L =>
      (m.toBase, m.param.w, m.param.z.2.2.1, m.param.z.2.2.2, m.coeff, m.graph))
    inferInstance


variable {L}

@[simp] theorem ofData_param (d : Data L) (h : IsPoint L d) : (ofData d h).param = d.a := rfl

@[simp] theorem ofData_coeff (d : Data L) (h : IsPoint L d) : (ofData d h).coeff = d.param := rfl

@[simp] theorem ofData_graph (d : Data L) (h : IsPoint L d) : (ofData d h).graph = dataGraph L d :=
  rfl

variable (L)

/-- The projection `M̄(M) → M̄` is continuous. -/
theorem continuous_toBase (G : FloerGraphMetric L) :
    @Continuous _ _ (topology L G) inferInstance (toBase : FloerLocalModuli L → Base L) := by
  letI : TopologicalSpace (Set (Total L × M)) := hausdorffTopology G.metric
  letI : TopologicalSpace L.Coefficients := FloerObstruction.linearTopology L.V
  letI : TopologicalSpace (FloerLocalModuli L) := topology L G
  have h : Continuous (fun m : FloerLocalModuli L =>
      (m.toBase, m.param.w, m.param.z.2.2.1, m.param.z.2.2.2, m.coeff, m.graph)) :=
    continuous_induced_dom
  exact continuous_fst.comp h

/-- The graph of `u` is a continuous function of the point of `M̄(M)` for the Hausdorff topology. -/
theorem continuous_graph (G : FloerGraphMetric L) :
    @Continuous _ _ (topology L G) (hausdorffTopology G.metric)
      (FloerLocalModuli.graph : FloerLocalModuli L → Set (Total L × M)) := by
  letI : TopologicalSpace (Set (Total L × M)) := hausdorffTopology G.metric
  letI : TopologicalSpace L.Coefficients := FloerObstruction.linearTopology L.V
  letI : TopologicalSpace (FloerLocalModuli L) := topology L G
  have h : Continuous (fun m : FloerLocalModuli L =>
      (m.toBase, m.param.w, m.param.z.2.2.1, m.param.z.2.2.2, m.coeff, m.graph)) :=
    continuous_induced_dom
  exact continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp h))))

end FloerLocalModuli

end ImplicitAtlas.Full.AN
end
