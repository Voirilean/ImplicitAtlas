import Mathlib
import ImplicitAtlas.Specs.Full.GA.Atlas

/-!
# Boundary restriction, subatlases, shrinking and disjoint unions (card GA05)

Pardon, arXiv:1309.2370v6: Definition 3.2.3 (restriction to the boundary, p. 33), Definition 5.1.1
(finite subatlases, p. 41), Lemmas 5.2.1 (passing to a subatlas), 5.2.2 (shrinking the charts) and
5.2.3 (disjoint unions) (pp. 41–42).

* `PreAtlas X lab`: the data of an atlas over fixed labels `lab` (charts, footprint maps, base
  homeomorphism) without the axioms; `PreAtlas.Valid d` is the conjunction of the axiom fields of
  `Atlas`, `Atlas.ofPre` builds an `Atlas` from a valid `PreAtlas`.  All constructions below produce
  a `PreAtlas` (for which all data-level fields are proved) and state the atlas axioms as `Prop`s.
* **Finite subatlases** (5.1.1): `IsSubatlas A S` (covering axiom (x) for the data indexed by finite
  subsets of `S`), `FiniteSubatlasExists A`, `FiniteSubatlasUnion A`.
* **Boundary** (3.2.3): `boundaryCharts`, `boundaryTransitions`, `boundaryPre` with the same labels,
  `∂X_I` as thickenings (own boundary empty), restricted coordinates, footprints, regular loci;
  `BoundaryRestrictionValid A` states that it is an atlas of dimension `d - 1`.
* **Restriction to `S ⊆ ι`** (5.2.1): `Labels.restrict`, `Charts.restrict`, `Footprints.restrict`,
  `Atlas.restrictPre`, re-indexed along the inclusion `S → ι` (`upSet`); `RestrictionIffSubatlas`
  states that the restriction is an atlas exactly when `S` is a subatlas.
* **Shrinking** (5.2.2): `Shrinking A` (open invariant `X'_I`, `U'_{IJ}`, `X'^reg_I` with restricted
  `ψ`), `ShrinkValid` is the condition that the shrunk data form an atlas; it is not automatic.
* **Disjoint union** (5.2.3): `Charts.sum`, `Footprints.sum`, `PreAtlas.union`, `Atlas.unionPre`;
  `DisjointUnionStructure` states that the union is an atlas iff both summands are.
No invariance of the virtual fundamental class is part of any definition.  Proofs are in
`Impl/Full/GA/Restriction/`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ}

/-- The data of an implicit atlas over fixed labels `lab`, without the axioms: charts, footprint
maps and the base homeomorphism. -/
structure PreAtlas (X : Type) [TopologicalSpace X] {ι : Type} (lab : Labels.{0, 0} ι) where
  charts : Charts.{0, 0, 0} lab
  transitions : Footprints charts
  base : X ≃ₜ charts.space ∅

/-- The atlas axioms for a `PreAtlas`: the same as the axiom fields of `Atlas`. -/
def PreAtlas.Valid {lab : Labels.{0, 0} ι} (P : PreAtlas X lab) (d : ℤ) : Prop :=
  Compatible P.transitions ∧ (∀ I, IsOpen (P.charts.reg I)) ∧
  (∀ (I J : Finset ι) (h : I ⊆ J) y x, Foot P.transitions I J y x → x ∈ P.charts.reg I →
    y ∈ P.charts.reg J ∧ LocalProjection P.charts d I J y ∧
      ∀ g : Gamma lab J, gammaRes lab h g = gammaOne lab I →
        P.charts.act J g y = y → g = gammaOne lab J) ∧
  (∀ x : X, ∃ (I : Finset ι) (y : P.charts.space I), y ∈ P.charts.reg I ∧
    Foot P.transitions ∅ I y (P.base x))

/-- A valid `PreAtlas` is an atlas. -/
def Atlas.ofPre {lab : Labels.{0, 0} ι} (P : PreAtlas X lab) (h : P.Valid d) : Atlas X ι d :=
  ⟨lab, P.charts, P.transitions, P.base, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The underlying data of an atlas. -/
def Atlas.toPre (A : Atlas X ι d) : PreAtlas X A.lab := ⟨A.charts, A.transitions, A.base⟩

theorem Atlas.toPre_valid (A : Atlas X ι d) : A.toPre.Valid d :=
  ⟨A.compatible, A.reg_open, A.lifts, A.covering⟩

/-- No boundary: `∂X_I = ∅` for every `I`. -/
def PreAtlas.Boundaryless {lab : Labels.{0, 0} ι} (P : PreAtlas X lab) : Prop :=
  ∀ I, P.charts.bd I = ∅

/-! ### Finite subatlases (Pardon 5.1.1, 5.2.1) -/

/-- A subset `S ⊆ ι` is a *subatlas* of `A` when the covering axiom (x) still holds for the data
indexed by the finite subsets of `S`. -/
def IsSubatlas (A : Atlas X ι d) (S : Set ι) : Prop :=
  ∀ x : X, ∃ I : Finset ι, (↑I : Set ι) ⊆ S ∧ x ∈ A.regularImage I

/-- Pardon 5.1.1: a finite subatlas exists (stated here; it follows from compactness). -/
def FiniteSubatlasExists (A : Atlas X ι d) : Prop :=
  ∃ S : Finset ι, IsSubatlas A (↑S : Set ι)

/-- Finite unions of finite subatlases are finite subatlases (Pardon 5.1.1: `B₁ ∪ B₂`). -/
def FiniteSubatlasUnion (A : Atlas X ι d) : Prop :=
  ∀ S T : Finset ι, IsSubatlas A (↑S : Set ι) → IsSubatlas A (↑T : Set ι) →
    IsSubatlas A (↑(S ∪ T) : Set ι)

/-! ### Restriction to the boundary (Pardon Def. 3.2.3) -/

section Boundary

variable (A : Atlas X ι d)

/-- The footprint `U_{IJ} ∩ ∂X_I`, a subset of `∂X_I`. -/
def BoundaryFoot (I J : Finset ι) : Set ↥(A.charts.bd I) :=
  Subtype.val ⁻¹' A.charts.foot I J

/-- The Kuranishi coordinate `s_a|∂X_I`. -/
def BoundaryCoord (I : Finset ι) (a : ↥I) (x : ↥(A.charts.bd I)) : A.lab.E a.val :=
  A.charts.coord I a x.val

/-- The regular locus `X_I^reg ∩ ∂X_I`. -/
def BoundaryReg (I : Finset ι) : Set ↥(A.charts.bd I) :=
  Subtype.val ⁻¹' A.charts.reg I

/-- The thickenings `∂X_I` with the same groups, coordinates and footprints; their own boundary
is empty. -/
def boundaryCharts : Charts.{0, 0, 0} A.lab where
  space I := ↥(A.charts.bd I)
  act I g x := ⟨A.charts.act I g x.val, A.charts.bd_act I g x.val x.property⟩
  act_continuous I g :=
    ((A.charts.act_continuous I g).comp continuous_subtype_val).subtype_mk _
  act_one I x := Subtype.ext (A.charts.act_one I x.val)
  act_mul I g h x := Subtype.ext (A.charts.act_mul I g h x.val)
  coord I a x := A.charts.coord I a x.val
  continuous_coord I a := (A.charts.continuous_coord I a).comp continuous_subtype_val
  coord_act I a g x := A.charts.coord_act I a g x.val
  foot := BoundaryFoot A
  foot_open I J h := (A.charts.foot_open I J h).preimage continuous_subtype_val
  foot_act I J h g x hx := A.charts.foot_act I J h g x.val hx
  reg := BoundaryReg A
  reg_act I g x hx := A.charts.reg_act I g x.val hx
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ hx := hx

/-- Footprint maps preserve and reflect the boundary (Def. 3.2.1 (i)). -/
theorem foot_bd_iff {I J : Finset ι} {y : A.charts.space J} {x : A.charts.space I}
    (hf : Foot A.transitions I J y x) : y ∈ A.charts.bd J ↔ x ∈ A.charts.bd I :=
  A.compatible.2.2.2.2.2.2 I J y x hf

/-- The zero set for the boundary charts maps to the zero set for the original charts. -/
def bdZeroToZero (I J : Finset ι) :
    ↥(extraZero (boundaryCharts A) I J) → ↥(extraZero A.charts I J) :=
  fun y => ⟨y.val.val, y.property⟩

/-- The footprint of the boundary charts maps to the footprint of the original charts. -/
def bdFootToFoot (I J : Finset ι) :
    ↥((boundaryCharts A).foot I J) → ↥(A.charts.foot I J) :=
  fun x => ⟨x.val.val, x.property⟩

theorem continuous_bdZeroToZero (I J : Finset ι) : Continuous (bdZeroToZero A I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem continuous_bdFootToFoot (I J : Finset ι) : Continuous (bdFootToFoot A I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

/-- The footprint maps of the boundary: the restriction of `ψ_{IJ}` to `∂X_J`, which lands in
`∂X_I` by the boundary compatibility. -/
def boundaryPsi (I J : Finset ι) (h : I ⊆ J) :
    ↥(extraZero (boundaryCharts A) I J) → ↥((boundaryCharts A).foot I J) :=
  fun y =>
    ⟨⟨(A.transitions.psi I J h (bdZeroToZero A I J y)).val,
      (foot_bd_iff A ⟨h, y.property, rfl⟩).1 y.val.property⟩,
      (A.transitions.psi I J h (bdZeroToZero A I J y)).property⟩

theorem bdFootToFoot_injective (I J : Finset ι) : Function.Injective (bdFootToFoot A I J) :=
  fun x y h => by
    have h2 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h2)

theorem boundaryPsi_spec (I J : Finset ι) (h : I ⊆ J) (y : ↥(extraZero (boundaryCharts A) I J)) :
    bdFootToFoot A I J (boundaryPsi A I J h y) = A.transitions.psi I J h (bdZeroToZero A I J y) :=
  rfl

/-- The footprint maps of the restricted atlas. -/
def boundaryTransitions : Footprints (boundaryCharts A) where
  psi := boundaryPsi A
  cont I J h := by
    have : Continuous (fun y => bdFootToFoot A I J (boundaryPsi A I J h y)) :=
      (A.transitions.cont I J h).comp (continuous_bdZeroToZero A I J)
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp this
  opn I J h := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hO : IsOpen (A.transitions.psi I J h ''
        {y' : ↥(extraZero A.charts I J) | y'.val ∈ W}) :=
      A.transitions.opn I J h _ (hW.preimage continuous_subtype_val)
    have key : boundaryPsi A I J h '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' W)) =
        bdFootToFoot A I J ⁻¹' (A.transitions.psi I J h ''
          {y' : ↥(extraZero A.charts I J) | y'.val ∈ W}) := by
      ext x'
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨bdZeroToZero A I J y, hy, rfl⟩
      · rintro ⟨y', hy', hxy⟩
        have hfoot : Foot A.transitions I J y'.val (bdFootToFoot A I J x').val :=
          ⟨h, y'.property, congrArg Subtype.val hxy⟩
        have hbd : y'.val ∈ A.charts.bd J :=
          (foot_bd_iff A hfoot).2 x'.val.property
        refine ⟨⟨⟨y'.val, hbd⟩, y'.property⟩, hy', ?_⟩
        exact bdFootToFoot_injective A I J hxy
    rw [key]
    exact hO.preimage (continuous_bdFootToFoot A I J)
  surj I J h := by
    intro x'
    obtain ⟨y', hy'⟩ := A.transitions.surj I J h (bdFootToFoot A I J x')
    have hfoot : Foot A.transitions I J y'.val (bdFootToFoot A I J x').val :=
      ⟨h, y'.property, congrArg Subtype.val hy'⟩
    have hbd : y'.val ∈ A.charts.bd J := (foot_bd_iff A hfoot).2 x'.val.property
    refine ⟨⟨⟨y'.val, hbd⟩, y'.property⟩, ?_⟩
    exact bdFootToFoot_injective A I J hy'
  orbit I J h y z := by
    constructor
    · intro hyz
      have := (A.transitions.orbit I J h (bdZeroToZero A I J y) (bdZeroToZero A I J z)).1
        (congrArg (bdFootToFoot A I J) hyz)
      obtain ⟨g, hg, hact⟩ := this
      exact ⟨g, hg, Subtype.ext hact⟩
    · rintro ⟨g, hg, hact⟩
      have := (A.transitions.orbit I J h (bdZeroToZero A I J y) (bdZeroToZero A I J z)).2
        ⟨g, hg, congrArg Subtype.val hact⟩
      exact bdFootToFoot_injective A I J this
  equivariant I J h g y :=
    Subtype.ext (A.transitions.equivariant I J h g (bdZeroToZero A I J y))

/-- The base homeomorphism `∂X ≃ₜ ∂X_∅`. -/
instance boundaryCompact : CompactSpace ↥A.boundary :=
  isCompact_iff_compactSpace.mp A.boundary_closed.isCompact

/-- The restriction of an atlas to its boundary: same labels, boundary charts and footprints,
base `∂X ≃ₜ ∂X_∅`. -/
def boundaryPre : PreAtlas ↥A.boundary A.lab where
  charts := boundaryCharts A
  transitions := boundaryTransitions A
  base := A.base.subtype (fun _ => Iff.rfl)

/-- The restricted atlas has no boundary of its own. -/
theorem boundaryPre_boundaryless : (boundaryPre A).Boundaryless := fun _ => rfl

/-- **Pardon Def. 3.2.3** (statement): the restriction to the boundary is an atlas of dimension
`d - 1` (compatibility, openness, regular lifts with half-space models restricted to the boundary,
and covering). -/
def BoundaryRestrictionValid : Prop :=
  (boundaryPre A).Valid (d - 1)

/-- The atlas on `∂X` of dimension `d - 1`, given its validity. -/
def boundaryAtlas (h : BoundaryRestrictionValid A) : Atlas ↥A.boundary ι (d - 1) :=
  Atlas.ofPre (boundaryPre A) h

end Boundary

/-! ### Restriction to a subset of indices, re-indexed by the inclusion (Pardon 5.1.1, 5.2.1) -/

section Restrict

/-- The finite set of `ι` underlying a finite set of indices of the subtype `S`. -/
def upSet {ι : Type} (S : Set ι) (I : Finset ↥S) : Finset ι :=
  I.map (Function.Embedding.subtype (· ∈ S))

theorem mem_upSet {ι : Type} {S : Set ι} {I : Finset ↥S} {b : ι} :
    b ∈ upSet S I ↔ ∃ h : b ∈ S, (⟨b, h⟩ : ↥S) ∈ I := by
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact ⟨a.property, ha⟩
  · rintro ⟨h, hI⟩
    exact Finset.mem_map.2 ⟨⟨b, h⟩, hI, rfl⟩

theorem upSet_subset {ι : Type} {S : Set ι} {I J : Finset ↥S} (h : I ⊆ J) :
    upSet S I ⊆ upSet S J := Finset.map_subset_map.2 h

/-- The covering groups and obstruction spaces indexed by `S`, by inclusion. -/
def Labels.restrict {ι : Type} (L : Labels.{0, 0} ι) (S : Set ι) : Labels.{0, 0} ↥S where
  Γ a := L.Γ a.val
  group a := L.group a.val
  finiteGroup a := L.finiteGroup a.val
  E a := L.E a.val
  normed a := L.normed a.val
  normedSpace a := L.normedSpace a.val
  finiteDimensional a := L.finiteDimensional a.val
  ρ a := L.ρ a.val

variable {ι : Type} {L : Labels.{0, 0} ι} {S : Set ι}

/-- An element of `Γ I` (for `I ⊆ S`) as an element of `Γ (up I)`. -/
def gammaUp {I : Finset ↥S} (g : Gamma (L.restrict S) I) : Gamma L (upSet S I) :=
  fun b => g ⟨⟨b.val, (mem_upSet.1 b.property).1⟩, (mem_upSet.1 b.property).2⟩

/-- An element of `Γ (up I)` as an element of `Γ I`. -/
def gammaDown {I : Finset ↥S} (g : Gamma L (upSet S I)) : Gamma (L.restrict S) I :=
  fun a => g ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩

theorem gammaUp_one (I : Finset ↥S) : gammaUp (1 : Gamma (L.restrict S) I) = 1 := rfl

theorem gammaUp_mul {I : Finset ↥S} (g h : Gamma (L.restrict S) I) :
    gammaUp (g * h) = gammaUp g * gammaUp h := rfl

theorem gammaUp_down {I : Finset ↥S} (g : Gamma L (upSet S I)) : gammaUp (gammaDown g) = g := rfl

theorem gammaUp_res {I J : Finset ↥S} (h : I ⊆ J) (g : Gamma (L.restrict S) J) :
    gammaUp (gammaRes (L.restrict S) h g) = gammaRes L (upSet_subset h) (gammaUp g) := rfl

/-- The thickenings indexed by `S`: `X'_I := X_{up I}`, with the same actions, coordinates,
footprints, regular loci and boundaries. -/
def Charts.restrict (C : Charts.{0, 0, 0} L) (S : Set ι) : Charts.{0, 0, 0} (L.restrict S) where
  space I := C.space (upSet S I)
  act I g x := C.act (upSet S I) (gammaUp g) x
  act_continuous I g := C.act_continuous _ _
  act_one I x := by
    show C.act (upSet S I) (gammaUp (1 : Gamma (L.restrict S) I)) x = x
    rw [gammaUp_one]; exact C.act_one _ x
  act_mul I g h x := by
    show C.act (upSet S I) (gammaUp (g * h)) x =
      C.act (upSet S I) (gammaUp g) (C.act (upSet S I) (gammaUp h) x)
    rw [gammaUp_mul]; exact C.act_mul _ _ _ x
  coord I a x := C.coord (upSet S I) ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩ x
  continuous_coord I a := C.continuous_coord _ _
  coord_act I a g x := C.coord_act _ _ _ x
  foot I J := C.foot (upSet S I) (upSet S J)
  foot_open I J h := C.foot_open _ _ (upSet_subset h)
  foot_act I J h g x hx := C.foot_act _ _ (upSet_subset h) _ x hx
  reg I := C.reg (upSet S I)
  reg_act I g x hx := C.reg_act _ _ x hx
  bd I := C.bd (upSet S I)
  bd_closed I := C.bd_closed _
  bd_act I g x hx := C.bd_act _ _ x hx

theorem extraZero_restrict (C : Charts.{0, 0, 0} L) (I J : Finset ↥S) :
    extraZero (C.restrict S) I J = extraZero C (upSet S I) (upSet S J) := by
  ext y
  constructor
  · intro hy b hb
    obtain ⟨hS, hJ⟩ := mem_upSet.1 b.property
    have hI : (⟨b.val, hS⟩ : ↥S) ∉ I := fun h => hb (mem_upSet.2 ⟨hS, h⟩)
    exact hy ⟨⟨b.val, hS⟩, hJ⟩ hI
  · intro hy a ha
    refine hy ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩ (fun h => ha ?_)
    obtain ⟨hS, hI⟩ := mem_upSet.1 h
    exact hI

/-- The footprint maps indexed by `S`: `ψ'_{IJ} := ψ_{up I, up J}`. -/
def Footprints.restrict {C : Charts.{0, 0, 0} L} (P : Footprints C) (S : Set ι) :
    Footprints (C.restrict S) where
  psi I J h y := P.psi (upSet S I) (upSet S J) (upSet_subset h)
    (Homeomorph.setCongr (extraZero_restrict C I J) y)
  cont I J h := (P.cont _ _ _).comp (Homeomorph.setCongr (extraZero_restrict C I J)).continuous
  opn I J h := (P.opn _ _ _).comp (Homeomorph.setCongr (extraZero_restrict C I J)).isOpenMap
  surj I J h := (P.surj _ _ _).comp (Homeomorph.setCongr (extraZero_restrict C I J)).surjective
  orbit I J h y z := by
    constructor
    · intro hyz
      obtain ⟨g, hg, hact⟩ := (P.orbit _ _ (upSet_subset h) _ _).1 hyz
      refine ⟨gammaDown g, ?_, hact⟩
      funext a
      exact congrFun hg ⟨a.val.val, mem_upSet.2 ⟨a.val.property, a.property⟩⟩
    · rintro ⟨g, hg, hact⟩
      refine (P.orbit _ _ (upSet_subset h) _ _).2 ⟨gammaUp g, ?_, hact⟩
      funext b
      obtain ⟨hS, hI⟩ := mem_upSet.1 b.property
      exact congrFun hg ⟨⟨b.val, hS⟩, hI⟩
  equivariant I J h g y :=
    P.equivariant _ _ (upSet_subset h) (gammaUp g)
      (Homeomorph.setCongr (extraZero_restrict C I J) y)

end Restrict

section RestrictAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ}

/-- The data of the restriction of `A` to the subset `S`, re-indexed by the inclusion `S → ι`. -/
def Atlas.restrictPre (A : Atlas X ι d) (S : Set ι) : PreAtlas X (A.lab.restrict S) where
  charts := A.charts.restrict S
  transitions := A.transitions.restrict S
  base := A.base

/-- **Pardon 5.2.1** (statement): the restriction to `S` satisfies all axioms of an atlas of the
same dimension. -/
def RestrictionValid (A : Atlas X ι d) (S : Set ι) : Prop :=
  (A.restrictPre S).Valid d

/-- **Pardon 5.1.1** (statement): the restriction to `S` is an atlas exactly when the covering
condition holds, that is, when `S` is a subatlas. -/
def RestrictionIffSubatlas (A : Atlas X ι d) (S : Set ι) : Prop :=
  RestrictionValid A S ↔ IsSubatlas A S

/-- The subatlas of `A` indexed by `S`, given that the restricted data satisfy the axioms. -/
def Atlas.restrict (A : Atlas X ι d) (S : Set ι) (h : RestrictionValid A S) :
    Atlas X ↥S d :=
  Atlas.ofPre (A.restrictPre S) h

end RestrictAtlas

/-! ### Shrinking along open subspaces (Pardon Lemma 5.2.2) -/

section Shrink

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ}

/-- **Pardon Lemma 5.2.2**: open invariant subsets `X'_I ⊆ X_I`, open invariant footprints
`U'_{IJ} ⊆ U_{IJ} ∩ X'_I` and invariant regular loci `X'^reg_I ⊆ X^reg_I ∩ X'_I`, with `X'_∅ = X_∅`,
such that `ψ_{IJ}` restricts to a surjection from `(s_{J\I}|X'_J)⁻¹(0)` onto `U'_{IJ}`.
That the result is an atlas is *not* part of the data (`ShrinkValid`). -/
structure Shrinking (A : Atlas X ι d) where
  space : ∀ I : Finset ι, Set (A.charts.space I)
  space_open : ∀ I, IsOpen (space I)
  space_act : ∀ (I : Finset ι) (g : Gamma A.lab I) (x : A.charts.space I),
    x ∈ space I → A.charts.act I g x ∈ space I
  space_empty : space ∅ = Set.univ
  foot : ∀ I J : Finset ι, Set (A.charts.space I)
  foot_open : ∀ I J : Finset ι, I ⊆ J → IsOpen (foot I J)
  foot_sub : ∀ I J : Finset ι, foot I J ⊆ A.charts.foot I J ∩ space I
  foot_act : ∀ (I J : Finset ι), I ⊆ J → ∀ (g : Gamma A.lab I) (x : A.charts.space I),
    x ∈ foot I J → A.charts.act I g x ∈ foot I J
  reg : ∀ I : Finset ι, Set (A.charts.space I)
  reg_sub : ∀ I : Finset ι, reg I ⊆ A.charts.reg I ∩ space I
  reg_act : ∀ (I : Finset ι) (g : Gamma A.lab I) (x : A.charts.space I),
    x ∈ reg I → A.charts.act I g x ∈ reg I
  /-- `ψ_{IJ}` maps the zeros of the added coordinates lying in `X'_J` into `U'_{IJ}`. -/
  maps_to : ∀ (I J : Finset ι) (h : I ⊆ J) (y : ↥(extraZero A.charts I J)),
    y.val ∈ space J → (A.transitions.psi I J h y).val ∈ foot I J
  /-- ... and onto `U'_{IJ}`. -/
  surj : ∀ (I J : Finset ι) (h : I ⊆ J) (x : A.charts.space I), x ∈ foot I J →
    ∃ y : ↥(extraZero A.charts I J), y.val ∈ space J ∧ (A.transitions.psi I J h y).val = x

namespace Shrinking

variable {A : Atlas X ι d} (Sh : Shrinking A)

/-- The shrunken thickenings `X'_I` with the restricted actions, coordinates, footprints, regular
loci and boundaries. -/
def charts : Charts.{0, 0, 0} A.lab where
  space I := ↥(Sh.space I)
  act I g x := ⟨A.charts.act I g x.val, Sh.space_act I g x.val x.property⟩
  act_continuous I g :=
    ((A.charts.act_continuous I g).comp continuous_subtype_val).subtype_mk _
  act_one I x := Subtype.ext (A.charts.act_one I x.val)
  act_mul I g h x := Subtype.ext (A.charts.act_mul I g h x.val)
  coord I a x := A.charts.coord I a x.val
  continuous_coord I a := (A.charts.continuous_coord I a).comp continuous_subtype_val
  coord_act I a g x := A.charts.coord_act I a g x.val
  foot I J := Subtype.val ⁻¹' Sh.foot I J
  foot_open I J h := (Sh.foot_open I J h).preimage continuous_subtype_val
  foot_act I J h g x hx := Sh.foot_act I J h g x.val hx
  reg I := Subtype.val ⁻¹' Sh.reg I
  reg_act I g x hx := Sh.reg_act I g x.val hx
  bd I := Subtype.val ⁻¹' A.charts.bd I
  bd_closed I := (A.charts.bd_closed I).preimage continuous_subtype_val
  bd_act I g x hx := A.charts.bd_act I g x.val hx

/-- The zero set of the shrunken charts maps to the original zero set. -/
def zeroToZero (I J : Finset ι) : ↥(extraZero Sh.charts I J) → ↥(extraZero A.charts I J) :=
  fun y => ⟨y.val.val, y.property⟩

/-- The shrunken footprint maps to the original footprint. -/
def footToFoot (I J : Finset ι) : ↥(Sh.charts.foot I J) → ↥(A.charts.foot I J) :=
  fun x => ⟨x.val.val, (Sh.foot_sub I J x.property).1⟩

theorem continuous_zeroToZero (I J : Finset ι) : Continuous (Sh.zeroToZero I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem continuous_footToFoot (I J : Finset ι) : Continuous (Sh.footToFoot I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem footToFoot_injective (I J : Finset ι) : Function.Injective (Sh.footToFoot I J) :=
  fun x y h => by
    have h2 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h2)

/-- The restricted footprint maps `ψ_{IJ} : (s_{J\I}|X'_J)⁻¹(0) → U'_{IJ}`. -/
def psi (I J : Finset ι) (h : I ⊆ J) :
    ↥(extraZero Sh.charts I J) → ↥(Sh.charts.foot I J) :=
  fun y =>
    ⟨⟨(A.transitions.psi I J h (Sh.zeroToZero I J y)).val,
      (Sh.foot_sub I J (Sh.maps_to I J h (Sh.zeroToZero I J y) y.val.property)).2⟩,
      Sh.maps_to I J h (Sh.zeroToZero I J y) y.val.property⟩

theorem psi_spec (I J : Finset ι) (h : I ⊆ J) (y : ↥(extraZero Sh.charts I J)) :
    Sh.footToFoot I J (Sh.psi I J h y) = A.transitions.psi I J h (Sh.zeroToZero I J y) := rfl

/-- The footprint maps of the shrunken atlas. -/
def transitions : Footprints Sh.charts where
  psi := Sh.psi
  cont I J h := by
    have : Continuous (fun y => Sh.footToFoot I J (Sh.psi I J h y)) :=
      (A.transitions.cont I J h).comp (Sh.continuous_zeroToZero I J)
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp this
  opn I J h := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hO : IsOpen (A.transitions.psi I J h ''
        {y' : ↥(extraZero A.charts I J) | y'.val ∈ W ∩ Sh.space J}) :=
      A.transitions.opn I J h _
        (((hW.inter (Sh.space_open J))).preimage continuous_subtype_val)
    have key : Sh.psi I J h '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' W)) =
        Sh.footToFoot I J ⁻¹' (A.transitions.psi I J h ''
          {y' : ↥(extraZero A.charts I J) | y'.val ∈ W ∩ Sh.space J}) := by
      ext x'
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Sh.zeroToZero I J y, ⟨hy, y.val.property⟩, rfl⟩
      · rintro ⟨y', ⟨hyW, hyS⟩, hxy⟩
        refine ⟨⟨⟨y'.val, hyS⟩, y'.property⟩, hyW, ?_⟩
        exact Sh.footToFoot_injective I J hxy
    rw [key]
    exact hO.preimage (Sh.continuous_footToFoot I J)
  surj I J h := by
    intro x'
    obtain ⟨y', hyS, hy'⟩ := Sh.surj I J h x'.val.val x'.property
    refine ⟨⟨⟨y'.val, hyS⟩, y'.property⟩, ?_⟩
    apply Sh.footToFoot_injective I J
    exact Subtype.ext hy'
  orbit I J h y z := by
    constructor
    · intro hyz
      obtain ⟨g, hg, hact⟩ := (A.transitions.orbit I J h (Sh.zeroToZero I J y)
        (Sh.zeroToZero I J z)).1 (congrArg (Sh.footToFoot I J) hyz)
      exact ⟨g, hg, Subtype.ext hact⟩
    · rintro ⟨g, hg, hact⟩
      have := (A.transitions.orbit I J h (Sh.zeroToZero I J y) (Sh.zeroToZero I J z)).2
        ⟨g, hg, congrArg Subtype.val hact⟩
      exact Sh.footToFoot_injective I J this
  equivariant I J h g y :=
    Subtype.ext (A.transitions.equivariant I J h g (Sh.zeroToZero I J y))

/-- The base homeomorphism `X ≃ₜ X'_∅`, using `X'_∅ = X_∅`. -/
def base : X ≃ₜ Sh.charts.space ∅ :=
  (A.base.trans (Homeomorph.Set.univ _).symm).trans (Homeomorph.setCongr Sh.space_empty.symm)

/-- The data of the shrunken atlas. -/
def toPre : PreAtlas X A.lab where
  charts := Sh.charts
  transitions := Sh.transitions
  base := Sh.base

end Shrinking

/-- **Pardon Lemma 5.2.2** (statement): the shrunken data satisfy the axioms of an atlas of the same
dimension.  Arbitrary shrinkings do not satisfy this automatically. -/
def ShrinkValid {A : Atlas X ι d} (Sh : Shrinking A) : Prop :=
  Sh.toPre.Valid d

/-- The atlas obtained from `A` by shrinking, given that the shrunken data are valid. -/
def Atlas.shrink (A : Atlas X ι d) (Sh : Shrinking A) (h : ShrinkValid Sh) : Atlas X ι d :=
  Atlas.ofPre Sh.toPre h

end Shrink

/-! ### Disjoint unions over the same labels (Pardon Lemma 5.2.3) -/

section Union

section SumTopology

variable {α β γ δ : Type} [TopologicalSpace α] [TopologicalSpace β]
  [TopologicalSpace γ] [TopologicalSpace δ]

/-- The subset of `α ⊕ β` with prescribed parts `s` and `t`. -/
def sumSet (s : Set α) (t : Set β) : Set (α ⊕ β) :=
  {x | Sum.elim (fun a => a ∈ s) (fun b => b ∈ t) x}

theorem isOpen_sumSet {s : Set α} {t : Set β} (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (sumSet s t) :=
  isOpen_sum_iff.2 ⟨hs, ht⟩

theorem isClosed_sumSet {s : Set α} {t : Set β} (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (sumSet s t) :=
  isClosed_sum_iff.2 ⟨hs, ht⟩

theorem isOpenMap_sumMap {f : α → γ} {g : β → δ} (hf : IsOpenMap f) (hg : IsOpenMap g) :
    IsOpenMap (Sum.map f g) := by
  have h : Sum.map f g = Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g) := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact isOpenMap_sum.2 ⟨isOpenMap_inl.comp hf, isOpenMap_inr.comp hg⟩

omit [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ] in
theorem surjective_sumMap {f : α → γ} {g : β → δ} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (Sum.map f g) := by
  rintro (x | x)
  · obtain ⟨a, rfl⟩ := hf x
    exact ⟨Sum.inl a, rfl⟩
  · obtain ⟨b, rfl⟩ := hg x
    exact ⟨Sum.inr b, rfl⟩

/-- A subtype of a sum is the sum of the subtypes. -/
def sumSubtypeEquiv (p : α ⊕ β → Prop) :
    {a // p (Sum.inl a)} ⊕ {b // p (Sum.inr b)} ≃ {z // p z} where
  toFun := Sum.elim (fun a => ⟨Sum.inl a.1, a.2⟩) (fun b => ⟨Sum.inr b.1, b.2⟩)
  invFun z := match z with
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  left_inv s := by rcases s with ⟨a, h⟩ | ⟨b, h⟩ <;> rfl
  right_inv z := by rcases z with ⟨a | b, h⟩ <;> rfl

theorem continuous_sumSubtypeEquiv (p : α ⊕ β → Prop) : Continuous (sumSubtypeEquiv p) := by
  have h1 : Continuous (fun a : {a // p (Sum.inl a)} => (⟨Sum.inl a.1, a.2⟩ : {z // p z})) :=
    Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
  have h2 : Continuous (fun b : {b // p (Sum.inr b)} => (⟨Sum.inr b.1, b.2⟩ : {z // p z})) :=
    Continuous.subtype_mk (continuous_inr.comp continuous_subtype_val) _
  exact Continuous.sum_elim h1 h2

theorem isOpenMap_sumSubtypeEquiv (p : α ⊕ β → Prop) : IsOpenMap (sumSubtypeEquiv p) := by
  refine isOpenMap_sum.2 ⟨?_, ?_⟩
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    have hopen : IsOpen (Subtype.val ⁻¹' (Sum.inl '' W) : Set {z // p z}) :=
      (isOpenMap_inl W hW).preimage continuous_subtype_val
    convert hopen using 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, ha, rfl⟩
    · rintro ⟨a', ha', hz⟩
      exact ⟨⟨a', by rw [hz]; exact z.2⟩, ha', Subtype.ext hz⟩
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    have hopen : IsOpen (Subtype.val ⁻¹' (Sum.inr '' W) : Set {z // p z}) :=
      (isOpenMap_inr W hW).preimage continuous_subtype_val
    convert hopen using 1
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.1, hb, rfl⟩
    · rintro ⟨b', hb', hz⟩
      exact ⟨⟨b', by rw [hz]; exact z.2⟩, hb', Subtype.ext hz⟩

/-- A subtype of a sum is homeomorphic to the sum of the subtypes. -/
def sumSubtypeHomeo (p : α ⊕ β → Prop) :
    {a // p (Sum.inl a)} ⊕ {b // p (Sum.inr b)} ≃ₜ {z // p z} :=
  Homeomorph.homeomorphOfContinuousOpen (sumSubtypeEquiv p) (continuous_sumSubtypeEquiv p)
    (isOpenMap_sumSubtypeEquiv p)

end SumTopology

variable {ι : Type} {lab : Labels.{0, 0} ι}

/-- The disjoint union of two families of thickenings over the same labels:
`(X ⊔ Y)_I := X_I ⊔ Y_I`. -/
def Charts.sum (C D : Charts.{0, 0, 0} lab) : Charts.{0, 0, 0} lab where
  space I := C.space I ⊕ D.space I
  act I g x := Sum.map (C.act I g) (D.act I g) x
  act_continuous I g := (C.act_continuous I g).sum_map (D.act_continuous I g)
  act_one I x := by
    rcases x with x | x
    · exact congrArg Sum.inl (C.act_one I x)
    · exact congrArg Sum.inr (D.act_one I x)
  act_mul I g h x := by
    rcases x with x | x
    · exact congrArg Sum.inl (C.act_mul I g h x)
    · exact congrArg Sum.inr (D.act_mul I g h x)
  coord I a x := Sum.elim (C.coord I a) (D.coord I a) x
  continuous_coord I a := (C.continuous_coord I a).sum_elim (D.continuous_coord I a)
  coord_act I a g x := by
    rcases x with x | x
    · exact C.coord_act I a g x
    · exact D.coord_act I a g x
  foot I J := sumSet (C.foot I J) (D.foot I J)
  foot_open I J h := isOpen_sumSet (C.foot_open I J h) (D.foot_open I J h)
  foot_act I J h g x hx := by
    rcases x with x | x
    · exact C.foot_act I J h g x hx
    · exact D.foot_act I J h g x hx
  reg I := sumSet (C.reg I) (D.reg I)
  reg_act I g x hx := by
    rcases x with x | x
    · exact C.reg_act I g x hx
    · exact D.reg_act I g x hx
  bd I := sumSet (C.bd I) (D.bd I)
  bd_closed I := isClosed_sumSet (C.bd_closed I) (D.bd_closed I)
  bd_act I g x hx := by
    rcases x with x | x
    · exact C.bd_act I g x hx
    · exact D.bd_act I g x hx

variable {C D : Charts.{0, 0, 0} lab} (P : Footprints C) (Q : Footprints D)

/-- The footprint maps of the disjoint union: `ψ_{IJ} ⊔ ψ'_{IJ}`. -/
def sumPsi (I J : Finset ι) (h : I ⊆ J) :
    ↥(extraZero (C.sum D) I J) → ↥((C.sum D).foot I J) :=
  fun y => sumSubtypeEquiv (· ∈ (C.sum D).foot I J)
    (Sum.map (P.psi I J h) (Q.psi I J h)
      ((sumSubtypeHomeo (· ∈ extraZero (C.sum D) I J)).symm y))

theorem sumPsi_inl (I J : Finset ι) (h : I ⊆ J) (a : C.space J)
    (ha : Sum.inl a ∈ extraZero (C.sum D) I J) :
    sumPsi P Q I J h ⟨Sum.inl a, ha⟩ =
      ⟨Sum.inl (P.psi I J h ⟨a, ha⟩).val, (P.psi I J h ⟨a, ha⟩).property⟩ := rfl

theorem sumPsi_inr (I J : Finset ι) (h : I ⊆ J) (b : D.space J)
    (hb : Sum.inr b ∈ extraZero (C.sum D) I J) :
    sumPsi P Q I J h ⟨Sum.inr b, hb⟩ =
      ⟨Sum.inr (Q.psi I J h ⟨b, hb⟩).val, (Q.psi I J h ⟨b, hb⟩).property⟩ := rfl

/-- The footprint maps of the disjoint union of two atlases over the same labels. -/
def Footprints.sum : Footprints (C.sum D) where
  psi := sumPsi P Q
  cont I J h :=
    (continuous_sumSubtypeEquiv _).comp
      (((P.cont I J h).sum_map (Q.cont I J h)).comp (sumSubtypeHomeo _).symm.continuous)
  opn I J h :=
    (isOpenMap_sumSubtypeEquiv _).comp
      ((isOpenMap_sumMap (P.opn I J h) (Q.opn I J h)).comp
        (sumSubtypeHomeo _).symm.isOpenMap)
  surj I J h :=
    (sumSubtypeEquiv _).surjective.comp
      ((surjective_sumMap (P.surj I J h) (Q.surj I J h)).comp
        (sumSubtypeHomeo _).symm.surjective)
  orbit I J h y z := by
    rcases y with ⟨a | b, ha⟩ <;> rcases z with ⟨a' | b', ha'⟩
    · constructor
      · intro hyz
        have h1 : (P.psi I J h ⟨a, ha⟩).val = (P.psi I J h ⟨a', ha'⟩).val :=
          Sum.inl.inj (congrArg Subtype.val hyz)
        obtain ⟨g, hg, hact⟩ := (P.orbit I J h ⟨a, ha⟩ ⟨a', ha'⟩).1 (Subtype.ext h1)
        exact ⟨g, hg, congrArg Sum.inl hact⟩
      · rintro ⟨g, hg, hact⟩
        have hact' : C.act J g a = a' := Sum.inl.inj hact
        have := (P.orbit I J h ⟨a, ha⟩ ⟨a', ha'⟩).2 ⟨g, hg, hact'⟩
        exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val this))
    · constructor
      · intro hyz
        exact absurd (congrArg Subtype.val hyz) Sum.inl_ne_inr
      · rintro ⟨g, _, hact⟩
        exact absurd hact Sum.inl_ne_inr
    · constructor
      · intro hyz
        exact absurd (congrArg Subtype.val hyz) Sum.inr_ne_inl
      · rintro ⟨g, _, hact⟩
        exact absurd hact Sum.inr_ne_inl
    · constructor
      · intro hyz
        have h1 : (Q.psi I J h ⟨b, ha⟩).val = (Q.psi I J h ⟨b', ha'⟩).val :=
          Sum.inr.inj (congrArg Subtype.val hyz)
        obtain ⟨g, hg, hact⟩ := (Q.orbit I J h ⟨b, ha⟩ ⟨b', ha'⟩).1 (Subtype.ext h1)
        exact ⟨g, hg, congrArg Sum.inr hact⟩
      · rintro ⟨g, hg, hact⟩
        have hact' : D.act J g b = b' := Sum.inr.inj hact
        have := (Q.orbit I J h ⟨b, ha⟩ ⟨b', ha'⟩).2 ⟨g, hg, hact'⟩
        exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val this))
  equivariant I J h g y := by
    rcases y with ⟨a | b, ha⟩
    · exact congrArg Sum.inl (P.equivariant I J h g ⟨a, ha⟩)
    · exact congrArg Sum.inr (Q.equivariant I J h g ⟨b, ha⟩)

end Union

section UnionAtlas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type} [DecidableEq ι]
  {lab : Labels.{0, 0} ι}

/-- The data of the disjoint union of two atlases over the same labels. -/
def PreAtlas.union (P : PreAtlas X lab) (Q : PreAtlas Y lab) : PreAtlas (X ⊕ Y) lab where
  charts := P.charts.sum Q.charts
  transitions := P.transitions.sum Q.transitions
  base := Homeomorph.sumCongr P.base Q.base

/-- **Pardon Lemma 5.2.3** (statement): over the same labels and of the same virtual dimension, the
disjoint union is an atlas exactly when both summands are. -/
def DisjointUnionStructure (d : ℤ) (P : PreAtlas X lab) (Q : PreAtlas Y lab) : Prop :=
  (P.union Q).Valid d ↔ P.Valid d ∧ Q.Valid d

end UnionAtlas

section UnionOfAtlases

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι] {d : ℤ}

/-- The data of the disjoint union of two atlases with the same covering groups and obstruction
representations (`B.lab = A.lab`). -/
def Atlas.unionPre (A : Atlas X ι d) (B : Atlas Y ι d) (h : B.lab = A.lab) :
    PreAtlas (X ⊕ Y) A.lab :=
  A.toPre.union (h ▸ B.toPre)

/-- **Pardon Lemma 5.2.3** (statement): for atlases with the same labels and the same virtual
dimension, the data of the disjoint union satisfy all axioms of an atlas of that dimension. -/
def AtlasUnionValid (A : Atlas X ι d) (B : Atlas Y ι d) (h : B.lab = A.lab) : Prop :=
  (A.unionPre B h).Valid d

/-- The disjoint union of two atlases, an atlas on `X ⊔ Y` with `(X ⊔ Y)_I = X_I ⊔ Y_I`. -/
def Atlas.union (A : Atlas X ι d) (B : Atlas Y ι d) (h : B.lab = A.lab)
    (hv : AtlasUnionValid A B h) : Atlas (X ⊕ Y) ι d :=
  Atlas.ofPre (A.unionPre B h) hv

end UnionOfAtlases

end ImplicitAtlas.Full.GA

end
