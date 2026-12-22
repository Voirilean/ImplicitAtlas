import ImplicitAtlas.Specs.PhaseOne

/-!
# Unordered partitions and the nerve of their closed coverings

Pardon, *Constructing smooth virtual fundamental cycles for almost complex manifolds*
(arXiv:1309.2370), Def. A.9.9 and Lemma A.9.10 (pp. 132–133, (A.9.8)).

* `Pieces X`: an unordered finite partition of `X` into (possibly empty) pairwise disjoint subsets,
  ordered by refinement `P ≤ Q` ("`Q` refines `P`": every piece of `Q` is contained in a piece of
  `P`), so the order runs coarse ≤ fine. No topology is involved.
* `nerveFaces P p`: the `p`-simplices of the nerve `N(X; {E_i})` of the closed covering by the
  closures of the pieces: finite sets of `p + 1` pieces whose closures have a common point.
* `Pieces.commonRefinement`, `Pieces.comap`, `Pieces.coarseOf`, `Pieces.comapVertex`: the minimal
  common refinement, the pullback along a map, and the nerve maps of a refinement and of a pullback
  (face level).
* `NerveRealization`, `lemA910Statement`: the data of a geometric realization of the nerves and the
  **statement** of Lemma A.9.10 (the natural map from the inverse limit of the nerves to a compact
  Hausdorff `X`, determined by the correspondence `Pieces.correspondence`). Nothing about it is
  proven or asserted here.

This file is the inverse-system interface consumed by SA04 (Def. A.9.11, Steenrod chains).
-/

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X : Type}

/-- An unordered finite partition of `X` (Pardon, Def. A.9.9): a finite set `parts` of pairwise
disjoint subsets covering `X`. No topology is involved. Empty pieces are allowed: they cover
nothing and meet nothing, so they never occur in a face of the nerve, and allowing them makes the
minimal common refinement and the pullback along a map literal definitions. Consequently the
refinement order is a preorder (a partition is determined by its nonempty pieces only), not a
partial order. -/
structure Pieces (X : Type) where
  /-- The pieces, an unordered finite set of subsets of `X`. -/
  parts : Finset (Set X)
  pairwiseDisjoint : ∀ ⦃E⦄, E ∈ parts → ∀ ⦃F⦄, F ∈ parts → E ≠ F → Disjoint E F
  covers : ∀ x : X, ∃ E ∈ parts, x ∈ E

/-- The `p`-simplices of the nerve `N(X; {E_i})` of the closed covering associated to a partition
(Pardon, Def. A.9.9): finite sets of `p + 1` pieces whose closures have a point in common. This is a
subtype (a `Type`), so that a simplex coerces to a `Finset ↥P.parts`. -/
def nerveFaces [TopologicalSpace X] (P : Pieces X) (p : ℕ) : Type :=
  {T : Finset ↥P.parts // T.card = p + 1 ∧ ∃ x : X, ∀ E ∈ T, x ∈ closure E.val}

namespace Pieces

variable {X : Type} (P Q : Pieces X)

theorem exists_mem (x : X) : ∃ E ∈ P.parts, x ∈ E := P.covers x

theorem union_eq_univ : ⋃ E ∈ P.parts, E = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨E, hE, hxE⟩ := P.covers x
  exact Set.mem_iUnion₂.mpr ⟨E, hE, hxE⟩

theorem disjoint_of_mem {E F : Set X} (hE : E ∈ P.parts) (hF : F ∈ P.parts) (h : E ≠ F) :
    Disjoint E F :=
  P.pairwiseDisjoint hE hF h

/-- The refinement order (Pardon, Def. A.9.9): `P ≤ Q` iff every piece of `Q` is contained in a
piece of `P`, i.e. `Q` refines `P`. Thus the order runs **coarse ≤ fine**. -/
def le (P Q : Pieces X) : Prop := ∀ F ∈ Q.parts, ∃ E ∈ P.parts, F ⊆ E

instance : Preorder (Pieces X) where
  le := Pieces.le
  le_refl := by
    intro P F hF
    exact ⟨F, hF, subset_rfl⟩
  le_trans := by
    intro P Q R hPQ hQR F hF
    obtain ⟨E, hE, hEF⟩ := hQR F hF
    obtain ⟨D, hD, hDE⟩ := hPQ E hE
    exact ⟨D, hD, hEF.trans hDE⟩

theorem le_iff (P Q : Pieces X) : P ≤ Q ↔ ∀ F ∈ Q.parts, ∃ E ∈ P.parts, F ⊆ E := Iff.rfl

/-- The set of pairwise intersections `E ∩ F`, `E ∈ P.parts`, `F ∈ Q.parts` (Pardon, Def. A.9.9),
as a `Set` of subsets of `X` (no decidability instance is needed at this level). -/
def commonRefinementSet (P Q : Pieces X) : Set (Set X) :=
  {E | ∃ E₁ ∈ P.parts, ∃ F₁ ∈ Q.parts, E = E₁ ∩ F₁}

theorem commonRefinementSet_finite (P Q : Pieces X) : (P.commonRefinementSet Q).Finite := by
  have h : P.commonRefinementSet Q ⊆
      ⋃ E₁ ∈ (P.parts : Set (Set X)), ⋃ F₁ ∈ (Q.parts : Set (Set X)), {E₁ ∩ F₁} := by
    intro E h
    have h' : ∃ E₁ ∈ P.parts, ∃ F₁ ∈ Q.parts, E = E₁ ∩ F₁ := h
    obtain ⟨E₁, hE₁, F₁, hF₁, rfl⟩ := h'
    exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, Set.mem_iUnion₂.mpr ⟨F₁, hF₁, rfl⟩⟩
  refine Set.Finite.subset ?_ h
  exact P.parts.finite_toSet.biUnion fun E₁ _ =>
    Q.parts.finite_toSet.biUnion fun F₁ _ => Set.finite_singleton (E₁ ∩ F₁)

/-- The pieces of a minimal common refinement of `P` and `Q` (Pardon, Def. A.9.9): the pairwise
intersections `E ∩ F`, `E ∈ P.parts`, `F ∈ Q.parts` (possibly empty). -/
def commonRefinementParts (P Q : Pieces X) : Finset (Set X) :=
  (P.commonRefinementSet_finite Q).toFinset

theorem mem_commonRefinementParts {E : Set X} :
    E ∈ P.commonRefinementParts Q ↔ ∃ E₁ ∈ P.parts, ∃ F₁ ∈ Q.parts, E = E₁ ∩ F₁ :=
  (P.commonRefinementSet_finite Q).mem_toFinset

/-- A minimal common refinement of `P` and `Q` (Pardon, Def. A.9.9). -/
def commonRefinement (P Q : Pieces X) : Pieces X where
  parts := P.commonRefinementParts Q
  pairwiseDisjoint := by
    intro E hE F hF hne
    obtain ⟨E₁, hE₁, F₁, hF₁, rfl⟩ := (mem_commonRefinementParts P Q).mp hE
    obtain ⟨E₂, hE₂, F₂, hF₂, rfl⟩ := (mem_commonRefinementParts P Q).mp hF
    by_cases hEE : E₁ = E₂
    · subst hEE
      have hFF : F₁ ≠ F₂ := by rintro rfl; exact hne rfl
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (Q.pairwiseDisjoint hF₁ hF₂ hFF) (Set.mem_of_mem_inter_right hx1)
        (Set.mem_of_mem_inter_right hx2)
    · refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hE₁ hE₂ hEE) (Set.mem_of_mem_inter_left hx1)
        (Set.mem_of_mem_inter_left hx2)
  covers := by
    intro x
    obtain ⟨E₁, hE₁, hx1⟩ := P.covers x
    obtain ⟨F₁, hF₁, hx2⟩ := Q.covers x
    exact ⟨_, (mem_commonRefinementParts P Q).mpr ⟨E₁, hE₁, F₁, hF₁, rfl⟩,
      (Set.mem_inter_iff _ _ _).mpr ⟨hx1, hx2⟩⟩

theorem le_commonRefinement_left (P Q : Pieces X) : P ≤ P.commonRefinement Q := by
  intro F hF
  obtain ⟨E₁, hE₁, F₁, hF₁, rfl⟩ := (mem_commonRefinementParts P Q).mp hF
  exact ⟨E₁, hE₁, Set.inter_subset_left⟩

theorem le_commonRefinement_right (P Q : Pieces X) : Q ≤ P.commonRefinement Q := by
  intro F hF
  obtain ⟨E₁, hE₁, F₁, hF₁, rfl⟩ := (mem_commonRefinementParts P Q).mp hF
  exact ⟨F₁, hF₁, Set.inter_subset_right⟩

/-- Any two partitions admit a common refinement, so `(Pieces X, ≤)` is directed. -/
theorem exists_commonRefinement (P Q : Pieces X) : ∃ R : Pieces X, P ≤ R ∧ Q ≤ R :=
  ⟨P.commonRefinement Q, P.le_commonRefinement_left Q, P.le_commonRefinement_right Q⟩

/-- The set of preimages `f ⁻¹' F`, `F ∈ Q.parts`, as a `Set` of subsets of `X`. -/
def comapSet {X Y : Type} (f : X → Y) (Q : Pieces Y) : Set (Set X) :=
  {E | ∃ F₁ ∈ Q.parts, E = f ⁻¹' F₁}

theorem comapSet_finite {X Y : Type} (f : X → Y) (Q : Pieces Y) : (comapSet f Q).Finite := by
  have h : comapSet f Q ⊆ ⋃ F₁ ∈ (Q.parts : Set (Set Y)), {f ⁻¹' F₁} := by
    intro E h
    have h' : ∃ F₁ ∈ Q.parts, E = f ⁻¹' F₁ := h
    obtain ⟨F₁, hF₁, rfl⟩ := h'
    exact Set.mem_iUnion₂.mpr ⟨F₁, hF₁, rfl⟩
  refine Set.Finite.subset
    (Q.parts.finite_toSet.biUnion fun F₁ _ => Set.finite_singleton (f ⁻¹' F₁)) h

/-- The pieces of the pullback of a partition `Q` of `Y` along `f : X → Y` (Pardon, Def. A.9.9):
the preimages `f ⁻¹' F`, `F ∈ Q.parts` (possibly empty). -/
def comapParts {X Y : Type} (f : X → Y) (Q : Pieces Y) : Finset (Set X) :=
  (comapSet_finite f Q).toFinset

theorem mem_comapParts {X Y : Type} (f : X → Y) (Q : Pieces Y) {E : Set X} :
    E ∈ comapParts f Q ↔ ∃ F₁ ∈ Q.parts, E = f ⁻¹' F₁ :=
  (comapSet_finite f Q).mem_toFinset

/-- Pullback of a partition of `Y` along a map `f : X → Y` (Pardon, Def. A.9.9): the pieces are the
preimages `f ⁻¹' F`, `F ∈ Q.parts`. Empty preimages are allowed by `Pieces` and contribute no vertex
to the nerve, so this is the pullback partition with the empty pieces removed. -/
def comap {X Y : Type} (f : X → Y) (Q : Pieces Y) : Pieces X where
  parts := comapParts f Q
  pairwiseDisjoint := by
    intro E hE F hF hne
    obtain ⟨E₁, h1, rfl⟩ := (mem_comapParts f Q).mp hE
    obtain ⟨F₁, h2, rfl⟩ := (mem_comapParts f Q).mp hF
    have hFF : E₁ ≠ F₁ := by rintro rfl; exact hne rfl
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    exact Set.disjoint_left.mp (Q.pairwiseDisjoint h1 h2 hFF) (show f x ∈ E₁ from hx1)
      (show f x ∈ F₁ from hx2)
  covers := by
    intro x
    obtain ⟨F₁, hF₁, hx⟩ := Q.covers (f x)
    exact ⟨_, (mem_comapParts f Q).mpr ⟨F₁, hF₁, rfl⟩, hx⟩

/-- The piece of `P` containing a piece `F` of a finer partition `Q` (Pardon, Def. A.9.9; it is
unique as soon as the closure of `F` is nonempty, since distinct pieces of `P` are disjoint). This
is the vertex map of the nerve map `N(X; Q) → N(X; P)`. -/
def coarseOf {P Q : Pieces X} (hPQ : Pieces.le P Q) (F : ↥Q.parts) : ↥P.parts :=
  ⟨(hPQ F.1 F.2).choose, (hPQ F.1 F.2).choose_spec.1⟩

theorem subset_coarseOf {P Q : Pieces X} (hPQ : Pieces.le P Q) (F : ↥Q.parts) :
    (F : Set X) ⊆ (coarseOf hPQ F : Set X) :=
  (hPQ F.1 F.2).choose_spec.2

variable [TopologicalSpace X]

/-- Face level of the nerve map of a refinement (Pardon, Def. A.9.9): the common point of the
closures of the pieces of a face of `N(X; Q)` lies in the closure of every image vertex, so a face
of `N(X; Q)` is sent to a face of `N(X; P)`. -/
theorem coarseOf_face {P Q : Pieces X} (hPQ : Pieces.le P Q) {p : ℕ} (T : nerveFaces Q p) :
    ∃ x : X, ∀ F ∈ T.val, x ∈ closure (coarseOf hPQ F : Set X) :=
  ⟨T.2.2.choose, fun F hF => closure_mono (subset_coarseOf hPQ F) (T.2.2.choose_spec F hF)⟩

/-- The vertex map of the nerve map `N(X; f ⁻¹' Q) → N(Y; Q)` of a pullback: the piece `f ⁻¹' F` of
`comap f Q` is sent to the piece `F` of `Q`. -/
def comapVertex {X Y : Type} (f : X → Y) (Q : Pieces Y) (E : ↥(comap f Q).parts) : ↥Q.parts :=
  ⟨((mem_comapParts f Q).mp E.2).choose, ((mem_comapParts f Q).mp E.2).choose_spec.1⟩

theorem preimage_comapVertex {X Y : Type} (f : X → Y) (Q : Pieces Y) (E : ↥(comap f Q).parts) :
    f ⁻¹' (comapVertex f Q E : Set Y) = (E : Set X) :=
  ((mem_comapParts f Q).mp E.2).choose_spec.2.symm

/-- Face level of the nerve map of a pullback along a continuous `f` (Pardon, Def. A.9.9): a face of
`N(X; f ⁻¹' Q)` is sent to a face of `N(Y; Q)`. -/
theorem comapVertex_face {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (Q : Pieces Y) {p : ℕ} (T : nerveFaces (comap f Q) p) :
    ∃ y : Y, ∀ E ∈ T.val, y ∈ closure (comapVertex f Q E : Set Y) := by
  obtain ⟨x, hx⟩ := T.2.2
  refine ⟨f x, fun E hE => ?_⟩
  have h2 : f '' (f ⁻¹' (comapVertex f Q E : Set Y)) ⊆ (comapVertex f Q E : Set Y) :=
    Set.image_preimage_subset f _
  rw [preimage_comapVertex] at h2
  have h1 : Set.MapsTo f (closure (E : Set X)) (closure (f '' (E : Set X))) :=
    Set.MapsTo.closure (Set.mapsTo_image f (E : Set X)) hf
  exact closure_mono h2 (h1 (hx E hE))

/-- The correspondence of Pardon's proof of Lemma A.9.10: a subset of `X × N(X; {E_i})` consisting
of the pairs `(x, T)` where `T` is a face all of whose pieces have `x` in their closure. The fiber
over `x` is the complete simplex on the pieces whose closure contains `x`. -/
def correspondence (P : Pieces X) : Set (X × Σ p : ℕ, nerveFaces P p) :=
  {c | ∀ E ∈ c.2.2.val, c.1 ∈ closure E.val}

theorem mem_correspondence {P : Pieces X} {p : ℕ} {x : X} {T : nerveFaces P p} :
    (x, ⟨p, T⟩) ∈ P.correspondence ↔ ∀ E ∈ T.val, x ∈ closure E.val := Iff.rfl

/-- Interface to `ImplicitAtlas.CompactCover` (statement only): for compact Hausdorff `X` the
closures of the pieces of `P` form a finite closed covering of `X` in the sense of
`CompactCover X P.parts.card`, indexed by `Fin P.parts.card`. -/
def compactCoverStatement [T2Space X] [CompactSpace X] (P : Pieces X) : Prop :=
  ∃ C : CompactCover X P.parts.card,
    ∀ i : Fin P.parts.card, (C.piece i).1 = closure (P.parts.equivFin.symm i : Set X)

/-- Pardon, Def. A.9.9: the poset of partitions is cofinite — a partition refines only finitely many
other partitions (statement only). Partitions are counted through their nonempty pieces: the set of
partitions with no empty piece that `P` refines (i.e. `Q ≤ P`) is finite. -/
def cofiniteStatement (P : Pieces X) : Prop :=
  {Q : Pieces X | Q ≤ P ∧ ∀ E ∈ Q.parts, E.Nonempty}.Finite

end Pieces

/-- Data of a geometric realization of the nerves of the partitions of `X`, as needed for Pardon's
Lemma A.9.10: a topological space for each partition, the simplicial maps of refinements (from the
nerve of the finer partition to that of the coarser one) and the carrier simplex of each point.
This is only data: nothing here constructs it or asserts that it exists. -/
structure NerveRealization (X : Type) [TopologicalSpace X] where
  /-- The realization of the nerve of the partition `P`. -/
  space : Pieces X → Type
  [topology : ∀ P : Pieces X, TopologicalSpace (space P)]
  /-- The simplicial map `N(X; Q) → N(X; P)` of a refinement `P ≤ Q` (`P` coarse, `Q` fine). -/
  toCoarse : {P Q : Pieces X} → P ≤ Q → space Q → space P
  toCoarse_continuous : ∀ {P Q : Pieces X} (h : P ≤ Q), Continuous (toCoarse h)
  toCoarse_id : ∀ (P : Pieces X) (z : space P), toCoarse le_rfl z = z
  toCoarse_comp : ∀ {P Q S : Pieces X} (hPQ : P ≤ Q) (hQS : Q ≤ S) (z : space S),
      toCoarse hPQ (toCoarse hQS z) = toCoarse (hPQ.trans hQS) z
  /-- The carrier simplex of a point of a realization: a face of the nerve. -/
  carrier : (P : Pieces X) → space P → Σ p : ℕ, nerveFaces P p
  /-- Refinement maps send carriers onto carriers: the carrier of an image consists exactly of the
  images under `Pieces.coarseOf` of the pieces of the original carrier. -/
  carrier_toCoarse : ∀ {P Q : Pieces X} (h : P ≤ Q) (z : space Q),
      (∀ E ∈ (carrier Q z).2.val, Pieces.coarseOf h E ∈ (carrier P (toCoarse h z)).2.val) ∧
        ∀ F ∈ (carrier P (toCoarse h z)).2.val, ∃ E ∈ (carrier Q z).2.val, Pieces.coarseOf h E = F

namespace NerveRealization

variable {X : Type} [TopologicalSpace X] (R : NerveRealization X)

/-- The inverse limit of the realizations: the compatible families, with the topology induced by
the product topology (the explicit form of `lim_← N(X; {E_i})` in (A.9.8)). -/
def invLimit : Type :=
  {v : (P : Pieces X) → R.space P // ∀ ⦃P Q : Pieces X⦄ (h : P ≤ Q), R.toCoarse h (v Q) = v P}

instance : TopologicalSpace R.invLimit :=
  @TopologicalSpace.induced _ _ (fun v : R.invLimit => (v.1 : (P : Pieces X) → R.space P))
    (@Pi.topologicalSpace (Pieces X) (fun P => R.space P) R.topology)

end NerveRealization

/-- Pardon, Lemma A.9.10 (p. 132, (A.9.8)), **statement only**: for compact Hausdorff `X` there is a
realization of the nerves and a continuous natural map `φ` from its inverse limit to `X` which is
determined by the correspondence `Pieces.correspondence` — the image of a compatible family lies in
the closure of every piece of the carrier simplex of each of its components — and which induces an
isomorphism on Čech cohomology. Neither the existence of `φ` nor the Čech statement is proven or
asserted here; the Čech part is to be phrased with the rigid Čech complex of
`ImplicitAtlas.Specs.PhaseOne` once the inverse system of SA04 is available. -/
def lemA910Statement [TopologicalSpace X] [CompactSpace X] [T2Space X] : Prop :=
  ∃ (R : NerveRealization X) (φ : R.invLimit → X),
    Continuous φ ∧
    ∀ (v : R.invLimit) (P : Pieces X) (E : ↥P.parts) (_hE : E ∈ (R.carrier P (v.1 P)).2.val),
      φ v ∈ closure E.val

end ImplicitAtlas.Full.SA
end
