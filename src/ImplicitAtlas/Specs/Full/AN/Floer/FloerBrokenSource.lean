import ImplicitAtlas.Specs.Full.AN.FloerData
import ImplicitAtlas.Specs.Full.AN.Floer.SubcurvePieces

/-!
# Pardon, Appendix C.1.5 (pp. ~130–131): the base `M̄` of gluing parameters and the bundle `C̄^$ → M̄`
of capped broken cylinders

The base is `M̄ = ℂ^d × (ℝ^{k-1}_{≥0})^{≤𝔰}`, i.e. the gluing parameters `α` whose main part lies in
`Dm.breakParams` (nonnegative, vanishing on the forced breaks of the stratum `𝔰`) with small gluing
(`FloerBrokenSource.Base`). The fibre of `C̄^$` over `α` is `C^$_α`, obtained from the glued curve
`C_α = D.GluedCurve α` by replacing each puncture `q_i` (`0 ≤ i ≤ k`) by a copy of `S¹`
(`FloerBrokenSource.fibre`).

The topology is constructed explicitly (`generateFrom` a subbasis, `FloerBrokenSource.opens`):
* a point of `C_α` that is not a puncture keeps the quotient topology of `C_α`;
* the punctures `q_i` that are points of `C_α` (the external ends `q_0, q_k`, and a main node `q_{j+1}`
  whose gluing parameter vanishes) are isolated: they are "replaced" by their circles;
* a neighbourhood of a point `t` of the circle over `q_i` is a truncated end `circleNbhd i R V`: the
  points of that circle with angle in `V ∋ t`, together with the points of `C_α` lying on a retained
  side of `q_i` (the negative end `(j, 0)` or the positive end `(j, 1)` of the main branch of a piece),
  beyond the radius `R` and with angle in `V`. The sides are genuine ends only when the puncture is an
  external end or a broken node (`sideKept`); over a glued neck the circle is a separate component.
This is the end compactification of `C_α`: a map on `C_α \ {q_i}` extends continuously to `C^$_α` iff
it converges along each truncated end (`ExtendsOverCircles`, `endFilter`). The total space `C̄^$`
carries the bundle topology `totalOpens` (the saturated curve part of open sets of
`M̄ × (normalization)`, the collars over open sets of `M̄`, and the preimages of open sets of `M̄`),
and the projection is continuous (`continuous_proj`). The fine filter-level axioms are recorded in
`EndCompactification`. Compatibility with the fibres of the normalization (`gluingFibres`) is
`fibre_le_two` and `mainNode_puncture`. Nothing is assumed about compactness, regularity or
Fredholmness; the regular locus (C.1.6) is not part of this file.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation
open scoped Manifold ContDiff
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type} [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]

namespace FloerBrokenSource

/-- `M̄ = ℂ^d × (ℝ^{k-1}_{≥0})^{≤𝔰}` (C.1.5): gluing parameters whose main part lies in
`Dm.breakParams` (nonnegative, zero at the forced breaks of the stratum `𝔰`), with small gluing. -/
structure Base (L : FloerLocalInput I M) where
  /-- the gluing parameters `α` -/
  gluing : GluingParams L.T.nBubble L.k
  /-- the main parameters lie in `(ℝ^{k-1}_{≥0})^{≤𝔰}` -/
  breaks : gluing.main ∈ L.Dm.breakParams
  /-- the gluing is small -/
  small : L.D.Small gluing

theorem mem_breakParams (L : FloerLocalInput I M) (b : Base L) : b.gluing.main ∈ L.Dm.breakParams :=
  b.breaks

theorem small_gluing (L : FloerLocalInput I M) (b : Base L) : L.D.Small b.gluing := b.small

/-- The topology of `M̄ = ℂ^d × ℝ^{k-1}`: induced by the parameters `(α.main, α.bubble)`. -/
instance instTopologicalSpaceBase (L : FloerLocalInput I M) : TopologicalSpace (Base L) :=
  TopologicalSpace.induced (fun b : Base L => (b.gluing.main, b.gluing.bubble)) inferInstance

variable (L : FloerLocalInput I M)

/-- A side of a puncture of `C_α`: the negative end `(j, 0)` and the positive end `(j, 1)` of the main
branch `main j` of the piece `j` (the paper's `C₀⁽ⁱ⁺¹⁾`). -/
abbrev Side (L : FloerLocalInput I M) := Fin L.k × Fin 2

/-- The puncture `q_i` (`0 ≤ i ≤ k`) to which the side converges: `(j, 0) ↦ q_j` and `(j, 1) ↦ q_{j+1}`
(the marked points `negEnd j = q_j` and `posEnd j = q_{j+1}` of the piece `j`). -/
def sidePuncture (L : FloerLocalInput I M) (sd : Side L) : Fin (L.k + 1) :=
  if sd.2 = 0 then (sd.1).castSucc else (sd.1).succ

/-- The side `sd` is a genuine end of `C_α`: its puncture point is retained on that side, i.e. it is an
external end (`q_0` on `(0, 0)`, `q_k` on `(k-1, 1)`) or a main node whose gluing parameter vanishes. -/
def sideKept (L : FloerLocalInput I M) (α : GluingParams L.T.nBubble L.k) (sd : Side L) : Prop :=
  if sd.2 = 0 then L.D.Kept α (L.T.negPoint sd.1) else L.D.Kept α (L.T.posPoint sd.1)

/-- The punctures `q_0, …, q_k` as points of `C_α` (the external ends and the broken main nodes). -/
def punctures (L : FloerLocalInput I M) (α : GluingParams L.T.nBubble L.k) :
    Set (L.D.GluedCurve α) :=
  {x | ∃ j : Fin L.k,
    (∃ h : L.D.Kept α (L.T.negPoint j),
      Quotient.mk (L.D.sourceSetoid α) ⟨L.T.negPoint j, h⟩ = x) ∨
    (∃ h : L.D.Kept α (L.T.posPoint j),
      Quotient.mk (L.D.sourceSetoid α) ⟨L.T.posPoint j, h⟩ = x)}

/-- The angle of the cylinder chart `A₀ʲ` (in `S¹`) on the main branch of the piece `j`. -/
def angle (L : FloerLocalInput I M) (j : Fin L.k) (x : RiemannSphere) : Circle :=
  AddCircle.toCircle (L.T.cylinder j (L.T.main j) x).1

/-- The signed distance from the neck of the piece `j` in its cylinder chart, counted positively towards
the end of the side `s` (`s = 0`: the negative end, where the chart tends to `-∞`; `s = 1`: the
positive end, where it tends to `+∞`). -/
def radius (L : FloerLocalInput I M) (j : Fin L.k) (s : Fin 2) (x : RiemannSphere) : ℝ :=
  if s = 0 then -(L.T.cylinder j (L.T.main j) x).2 else (L.T.cylinder j (L.T.main j) x).2

/-- The truncated end: the points of `C_α` on the side `sd`, beyond the radius `R`, with angle in `V`
(the two marked points of the branch are excluded, since the chart is only defined away from them). -/
def collar (L : FloerLocalInput I M) (α : GluingParams L.T.nBubble L.k) (sd : Side L) (R : ℝ)
    (V : Set Circle) : Set (L.D.GluedCurve α) :=
  {x | ∃ q : {q // L.D.Kept α q},
    q.1.1 = L.T.main sd.1 ∧ q.1.2 ≠ L.T.negEnd sd.1 ∧ q.1.2 ≠ L.T.posEnd sd.1 ∧
      angle L sd.1 q.1.2 ∈ V ∧ R ≤ radius L sd.1 sd.2 q.1.2 ∧
      Quotient.mk (L.D.sourceSetoid α) q = x}

/-- The sides of the puncture `q_i` that are genuine ends of `C_α`. -/
def endSides (L : FloerLocalInput I M) (α : GluingParams L.T.nBubble L.k) (i : Fin (L.k + 1)) :
    Set (Side L) :=
  {sd | sidePuncture L sd = i ∧ sideKept L α sd}

/-- `q_i` is a genuine end of `C_α`: an external end, or a main node whose gluing parameter vanishes. -/
def isEnd (L : FloerLocalInput I M) (α : GluingParams L.T.nBubble L.k) (i : Fin (L.k + 1)) : Prop :=
  (endSides L α i).Nonempty

/-- The capped fibre `C^$_α`: the points of the glued curve `C_α` together with the `k+1` circles over
the punctures `q_0, …, q_k`. -/
def fibre (L : FloerLocalInput I M) (b : Base L) : Type :=
  L.D.GluedCurve b.gluing ⊕ (Fin (L.k + 1) × Circle)

/-- The points of `C_α` inside `C^$_α`. -/
def curveInj (L : FloerLocalInput I M) (b : Base L) : L.D.GluedCurve b.gluing → fibre L b := Sum.inl

/-- The circles over the punctures inside `C^$_α`. -/
def circleInj (L : FloerLocalInput I M) (b : Base L) : Fin (L.k + 1) × Circle → fibre L b := Sum.inr

/-- The point of `C^$_α` represented by a retained point of the normalization of `C_α`. -/
def ofPreimage (L : FloerLocalInput I M) (b : Base L) (q : L.T.Preimage) (hk : L.D.Kept b.gluing q) :
    fibre L b :=
  curveInj L b (Quotient.mk (L.D.sourceSetoid b.gluing) ⟨q, hk⟩)

/-- The circle over the puncture `q_i` inside `C^$_α`. -/
def circle (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1)) : Circle → fibre L b :=
  fun t => circleInj L b (i, t)

/-- A basic neighbourhood of the circle over `q_i`: the points of that circle with angle in `V`, together
with the truncated ends, beyond the radius `R` and with angle in `V`, on the retained sides of `q_i`. -/
def circleNbhd (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1)) (R : ℝ) (V : Set Circle) :
    Set (fibre L b) :=
  circleInj L b '' ({i} ×ˢ V) ∪
    curveInj L b '' (⋃ sd ∈ endSides L b.gluing i, collar L b.gluing sd R V)

/-- The open sets of `C_α` away from the punctures, inside `C^$_α`. -/
def curveOpens (L : FloerLocalInput I M) (b : Base L) : Set (Set (fibre L b)) :=
  {S | ∃ W : Set (L.D.GluedCurve b.gluing), IsOpen W ∧ (∀ p ∈ punctures L b.gluing, p ∉ W) ∧
    S = curveInj L b '' W}

/-- The punctures as singletons, inside `C^$_α`. -/
def pointOpens (L : FloerLocalInput I M) (b : Base L) : Set (Set (fibre L b)) :=
  {S | ∃ p ∈ punctures L b.gluing, S = {curveInj L b p}}

/-- The basic neighbourhoods `circleNbhd` of the circles, inside `C^$_α`. -/
def circleOpens (L : FloerLocalInput I M) (b : Base L) : Set (Set (fibre L b)) :=
  {S | ∃ (i : Fin (L.k + 1)) (R : ℝ) (V : Set Circle), IsOpen V ∧ S = circleNbhd L b i R V}

/-- The subbasis of the topology of `C^$_α`: the open sets of `C_α` away from the punctures, the
punctures as singletons, and the basic neighbourhoods `circleNbhd` of the circles. -/
def opens (L : FloerLocalInput I M) (b : Base L) : Set (Set (fibre L b)) :=
  curveOpens L b ∪ pointOpens L b ∪ circleOpens L b

/-- The topology of `C^$_α`: the end compactification of `C_α` generated by `opens`. -/
instance instTopologicalSpaceFibre (L : FloerLocalInput I M) (b : Base L) :
    TopologicalSpace (fibre L b) :=
  TopologicalSpace.generateFrom (opens L b)

/-- The total space `C̄^$`: the capped curves over all points of `M̄`. -/
def Total (L : FloerLocalInput I M) : Type := (b : Base L) × fibre L b

/-- The projection `C̄^$ → M̄`. -/
def proj (L : FloerLocalInput I M) (x : Total L) : Base L := x.1

/-- The curve part of `C̄^$` over an open set `O` of `M̄ × (normalization)`: the saturated image of the
retained points of `O`, i.e. the points of the curves `C_α` represented by a retained point of `O`. -/
def curvePart (L : FloerLocalInput I M) (O : Set (Base L × L.T.Preimage)) : Set (Total L) :=
  {x | ∃ q : L.T.Preimage, (x.1, q) ∈ O ∧
    ∃ hk : L.D.Kept x.1.gluing q,
      x.2 = curveInj L x.1 (Quotient.mk (L.D.sourceSetoid x.1.gluing) ⟨q, hk⟩)}

/-- The subbasis of the topology of `C̄^$`: the saturated curve part of the open sets of
`M̄ × (normalization)`, the punctures as singletons, the basic circle neighbourhoods over open sets of
`M̄`, and the preimages of the open sets of `M̄`. -/
def totalOpens (L : FloerLocalInput I M) : Set (Set (Total L)) :=
  {S | ∃ O : Set (Base L × L.T.Preimage), IsOpen O ∧ S = curvePart L O} ∪
  {S | ∃ (b : Base L) (p : L.D.GluedCurve b.gluing), p ∈ punctures L b.gluing ∧ S = {Sigma.mk b (curveInj L b p)}} ∪
  {S | ∃ (U : Set (Base L)) (i : Fin (L.k + 1)) (R : ℝ) (V : Set Circle), IsOpen U ∧ IsOpen V ∧
    S = {x : Total L | x.1 ∈ U ∧ x.2 ∈ circleNbhd L x.1 i R V}} ∪
  {S | ∃ U : Set (Base L), IsOpen U ∧ S = proj L ⁻¹' U}

/-- The topology of `C̄^$`, generated by `totalOpens`. -/
instance instTopologicalSpaceTotal (L : FloerLocalInput I M) : TopologicalSpace (Total L) :=
  TopologicalSpace.generateFrom (totalOpens L)

/-- The projection `C̄^$ → M̄` is continuous. -/
theorem continuous_proj (L : FloerLocalInput I M) : Continuous (proj L) := by
  rw [continuous_def]
  intro U hU
  have h : proj L ⁻¹' U ∈ totalOpens L := Or.inr ⟨U, hU, rfl⟩
  exact @TopologicalSpace.GenerateOpen.basic _ (totalOpens L) _
    h

/-- In the fibre, a puncture is an isolated point: it is replaced by its circle. -/
theorem isOpen_singleton_puncture (L : FloerLocalInput I M) (b : Base L) {p : L.D.GluedCurve b.gluing}
    (hp : p ∈ punctures L b.gluing) : IsOpen ({curveInj L b p} : Set (fibre L b)) :=
  have h : {curveInj L b p} ∈ opens L b := Or.inl (Or.inr ⟨p, hp, rfl⟩)
  @TopologicalSpace.GenerateOpen.basic _ (opens L b) _
    h

/-- The punctures of `C_α` are isolated in `C^$_α`. -/
theorem puncture_isolated (L : FloerLocalInput I M) (b : Base L) {p : L.D.GluedCurve b.gluing}
    (hp : p ∈ punctures L b.gluing) : {curveInj L b p} ∈ 𝓝 (curveInj L b p) :=
  (isOpen_singleton_puncture L b hp).mem_nhds rfl

/-- The circles embed into `C^$_α`. -/
theorem circle_injective (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1)) :
    Function.Injective (circle L b i) := by
  intro t₁ t₂ h
  have h' : (Sum.inr (i, t₁) : fibre L b) = Sum.inr (i, t₂) := h
  exact congrArg Prod.snd (Sum.inr.inj h')

/-- The circles are disjoint from the points of `C_α`. -/
theorem ofPreimage_ne_circle (L : FloerLocalInput I M) (b : Base L) (q : L.T.Preimage)
    (hk : L.D.Kept b.gluing q) (i : Fin (L.k + 1)) (t : Circle) :
    ofPreimage L b q hk ≠ circle L b i t := by
  simp [ofPreimage, circle, circleInj, curveInj]

/-- The circles embed into `C^$_α`. -/
theorem circleInj_injective (L : FloerLocalInput I M) (b : Base L) : Function.Injective (circleInj L b) :=
  Sum.inr_injective

/-- The circles are disjoint from the points of `C_α`. -/
theorem curveInj_ne_circleInj (L : FloerLocalInput I M) (b : Base L) (p : L.D.GluedCurve b.gluing)
    (y : Fin (L.k + 1) × Circle) : curveInj L b p ≠ circleInj L b y := fun h => Sum.noConfusion h

/-- The points of `C_α` are disjoint from the circles. -/
theorem circleInj_ne_curveInj (L : FloerLocalInput I M) (b : Base L) (y : Fin (L.k + 1) × Circle)
    (p : L.D.GluedCurve b.gluing) : circleInj L b y ≠ curveInj L b p := fun h => Sum.noConfusion h

/-- The preimage of an open set of `C_α` away from the punctures under a circle is empty. -/
theorem isOpen_preimage_curveOpens (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1))
    {S : Set (fibre L b)} (hS : S ∈ curveOpens L b) : IsOpen (circle L b i ⁻¹' S) := by
  obtain ⟨W, -, -, rfl⟩ := hS
  have h : circle L b i ⁻¹' (curveInj L b '' W) = ∅ := by
    ext t; simp [circle, curveInj_ne_circleInj]
  rw [h]; exact isOpen_empty

/-- The preimage of a singleton puncture under a circle is empty. -/
theorem isOpen_preimage_pointOpens (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1))
    {S : Set (fibre L b)} (hS : S ∈ pointOpens L b) : IsOpen (circle L b i ⁻¹' S) := by
  obtain ⟨p, -, rfl⟩ := hS
  have h : circle L b i ⁻¹' {curveInj L b p} = ∅ := by
    ext t; simp [circle, circleInj_ne_curveInj]
  rw [h]; exact isOpen_empty

/-- The preimage of a basic circle neighbourhood under a circle is an open set of the circle. -/
theorem isOpen_preimage_circleOpens (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1))
    {S : Set (fibre L b)} (hS : S ∈ circleOpens L b) : IsOpen (circle L b i ⁻¹' S) := by
  obtain ⟨i', R, V, hV, rfl⟩ := hS
  by_cases h : i' = i
  · rw [← h]
    have h' : circle L b i' ⁻¹' (circleNbhd L b i' R V) = V := by
      ext t
      simp [circle, circleNbhd, (circleInj_injective L b).eq_iff, curveInj_ne_circleInj]
    rw [h']; exact hV
  · have h' : circle L b i ⁻¹' (circleNbhd L b i' R V) = ∅ := by
      ext t
      simp [circle, circleNbhd, (circleInj_injective L b).eq_iff, curveInj_ne_circleInj, h,
        Ne.symm h]
    rw [h']; exact isOpen_empty

/-- The circle over `q_i` is continuous: its topology is the quotient of the circle topology, so a map
`f` on `C^$_α` is continuous at the circle as soon as `f ∘ circle` is continuous there. -/
theorem continuous_circle (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1)) :
    Continuous (circle L b i) := by
  rw [continuous_def]
  intro S hS
  have key : ∀ T : Set (fibre L b), TopologicalSpace.GenerateOpen (opens L b) T →
      IsOpen (circle L b i ⁻¹' T) := by
    intro T hT
    induction hT with
    | basic T hT =>
      cases (Set.mem_union ..).mp hT with
      | inl hAB =>
        cases (Set.mem_union ..).mp hAB with
        | inl hA => exact isOpen_preimage_curveOpens L b i hA
        | inr hB => exact isOpen_preimage_pointOpens L b i hB
      | inr hC => exact isOpen_preimage_circleOpens L b i hC
    | univ => exact isOpen_univ
    | inter _ _ _ _ h1 h2 => rw [Set.preimage_inter]; exact h1.inter h2
    | sUnion s _ hs =>
      have h : circle L b i ⁻¹' (⋃₀ s) = ⋃ t ∈ s, circle L b i ⁻¹' t := by
        ext t; simp
      rw [h]; exact isOpen_biUnion fun t ht => hs t ht
  exact key S hS

/-- **Compatibility with `gluingFibres`** (SubcurvePieces): for small gluing every point of `C_α` has at
most two preimages on the normalization. -/
theorem fibre_le_two (L : FloerLocalInput I M) (b : Base L) (h : L.D.GluingFibres b.gluing)
    (x : L.D.GluedCurve b.gluing) : {q : {q // L.D.Kept b.gluing q} | Quotient.mk (L.D.sourceSetoid b.gluing) q = x}.ncard ≤ 2 := (h.le_two x).2

/-- **Compatibility with `gluingFibres`**: at a broken main node `q_{j+1}` the two preimages
`posPoint (leftCopy j)`, `negPoint (rightCopy j)` of the node represent a puncture of `C_α`, which is
replaced by the circle over `q_{j+1}` in `C^$_α`. -/
theorem mainNode_puncture (L : FloerLocalInput I M) (b : Base L) (h : L.D.GluingFibres b.gluing)
    (j : Fin (L.k - 1)) (hj : b.gluing.main j = 0) :
    ∃ h : L.D.Kept b.gluing (L.T.posPoint (leftCopy j)),
      ∃ h' : L.D.Kept b.gluing (L.T.negPoint (rightCopy j)),
        Quotient.mk (L.D.sourceSetoid b.gluing) ⟨L.T.posPoint (leftCopy j), h⟩ ∈ punctures L b.gluing ∧
        Quotient.mk (L.D.sourceSetoid b.gluing) ⟨L.T.negPoint (rightCopy j), h'⟩ ∈ punctures L b.gluing := by
  obtain ⟨h, h', _⟩ := h.mainNode j hj
  exact ⟨h, h', ⟨leftCopy j, Or.inr ⟨h, rfl⟩⟩, rightCopy j, Or.inl ⟨h', rfl⟩⟩

/-- The filter on `C_α` of the truncated ends of `q_i` converging to the angle `t`: a set of `C_α`
contains a collar of every retained side of `q_i` beyond some radius `R` and with angles in some
neighbourhood `V` of `t`. -/
def endFilter (L : FloerLocalInput I M) (b : Base L) (i : Fin (L.k + 1)) (t : Circle) :
    Filter (L.D.GluedCurve b.gluing) :=
  ⨅ R : ℝ, ⨅ V ∈ 𝓝 t,
    Filter.principal (⋃ sd ∈ endSides L b.gluing i, collar L b.gluing sd R V)

/-- (C.1.5 (iv)) A map `u` on the retained normalization of `C_α` (which factors through `C_α` away from
the punctures) extends continuously to `C^$_α` and equals `γ_i (t)` on the `S¹` over `q_i`. -/
def ExtendsOverCircles (L : FloerLocalInput I M) (b : Base L)
    (u : {q // L.D.Kept b.gluing q} → M) (γ : Fin (L.k + 1) → Circle → M) : Prop :=
  ∃ f : fibre L b → M, Continuous f ∧
    (∀ q hk, f (ofPreimage L b q hk) = u ⟨q, hk⟩) ∧
    ∀ (i : Fin (L.k + 1)) (t : Circle), f (circle L b i t) = γ i t

/-- The fine axioms of the topology of `C^$_α` and of `C̄^$` (C.1.5): the punctures are isolated, the
points of `C_α` away from the punctures carry the quotient topology, the circle over a genuine end is
the end compactification (its neighbourhoods are exactly the truncated ends `circleNbhd`), the circle
over a glued neck is a component with its own topology, and the topology of `C̄^$` induces the fibre
topologies on the fibres. -/
structure EndCompactification (L : FloerLocalInput I M) (b : Base L)
    [TopologicalSpace (fibre L b)] [TopologicalSpace (Total L)] : Prop where
  /-- the punctures are isolated: they are replaced by their circles -/
  isolated : ∀ p ∈ punctures L b.gluing, {curveInj L b p} ∈ 𝓝 (curveInj L b p)
  /-- away from the punctures, `C_α` carries its quotient topology -/
  curve : ∀ x ∉ punctures L b.gluing, ∀ S : Set (fibre L b),
    S ∈ 𝓝 (curveInj L b x) ↔ curveInj L b ⁻¹' S ∈ 𝓝 x
  /-- neighbourhoods of the circle over a genuine end are the truncated ends -/
  endNbhds : ∀ (i : Fin (L.k + 1)) (t : Circle), isEnd L b.gluing i →
    𝓝 (circle L b i t) = ⨅ R : ℝ, ⨅ V ∈ 𝓝 t, Filter.principal (circleNbhd L b i R V)
  /-- the circle over a glued neck is a component carrying its own topology: the topology of the circle
  is induced from `C^$_α` through `circle` -/
  neck : ∀ (i : Fin (L.k + 1)) (t : Circle), ¬ isEnd L b.gluing i →
    𝓝 t = Filter.comap (circle L b i) (𝓝 (circle L b i t))
  /-- the topology of `C̄^$` induces the topology of the fibre on each fibre -/
  fibreTop : ∀ x : fibre L b, Filter.comap (Sigma.mk b) (𝓝 (Sigma.mk b x)) = 𝓝 x

end FloerBrokenSource

end ImplicitAtlas.Full.AN
end
