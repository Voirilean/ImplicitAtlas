import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Rigidified image neighborhoods and the forgotten image (Pardon Def. 9.1.3, footnotes 30, 34)

John Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370): §9.1, p. 95 (Def. 9.1.3 and footnote 30) and §9.2,
p. 97 (Def. 9.2.4 and footnote 34).

* Def. 9.1.3 describes the Gromov topology on `M̄^β_{g,n}(X)` through a neighborhood base: choose
  `ℓ` extra marked points on `C` "so that it has no automorphisms fixing these points", and take
  all `J`-holomorphic maps from curves in `M̄_{g,n+ℓ}` whose graph is close to `Γ_u` in the
  Hausdorff topology, then forget the `ℓ` extra marked points.  This is `markedNeighborhood`.
* "Choosing different `ℓ'` marked points yields an equivalent neighborhood base": the families
  attached to two rigidifications are `mutuallyCofinal`.
* Footnote 30: a nonempty filtered family of subsets, each containing the point, defines a unique
  topology in which it is a neighborhood base (`NeighborhoodSystem`, `topologyStatement`).
* Footnote 34: for `I ≠ ∅` the topology on `M̄^β_{g,n}(X)_I` is "simply given by using the
  Hausdorff distance on the image `C ⊆ X × ∏_{α∈I} C_α`", with the obvious topology on the
  `e_α` (`thickenedNeighborhood`, `ThickenedTopologyStatement`).

The statements marked **to be proved** are handed to GW03 (stable maps) and GW05 (thickened
equation); nothing below presupposes their conclusions.
-/

noncomputable section
namespace ImplicitAtlas.Full.DM
open GW Metric

/-! ### Def. 9.1.3: image neighborhoods of rigidified representatives -/

variable {R M Y : Type}

/-- Def. 9.1.3 (p. 95): "A neighborhood base at `(C, u)` is obtained taking all `J`-holomorphic
maps from curves in `M̄_{g,n+ℓ}` whose graph is close to `Γ_u` in the Hausdorff topology (and
forgetting the `ℓ` extra marked points)."

`R` is a type of *rigidified representatives* (curves of type `(g, n+ℓ)` carrying a map to `X`),
`forget : R → M` forgets the `ℓ` extra marked points and passes to the isomorphism class in `M`,
`image z : Set Y` is the graph `Γ_u` of a representative inside the metric space `Y`
(`Y = X × C_{g,n+ℓ}`), and `ball : Set (Set Y)` is a Hausdorff ball about the graph of the
centre.  A point `m` belongs to the neighborhood when **some** representative `z` of `m` has its
graph in the ball: the quantifier ranges over all representatives; membership is *not* a demand
that every representative of `m` lie in the ball. -/
def markedNeighborhood (forget : R → M) (image : R → Set Y) (ball : Set (Set Y)) : Set M :=
  {m | ∃ z : R, image z ∈ ball ∧ forget z = m}

/-- Def. 9.1.3 (p. 95): "Choosing different `ℓ'` marked points yields an equivalent neighborhood
base."  Two neighborhood families are *mutually cofinal* when every member of either family
contains a member of the other. -/
def mutuallyCofinal (N P : Set (Set M)) : Prop :=
  (∀ U ∈ N, ∃ V ∈ P, V ⊆ U) ∧ (∀ V ∈ P, ∃ U ∈ N, U ⊆ V)

/-! ### Hausdorff balls about the graph of the centre -/

section Hausdorff

variable {Y : Type} [MetricSpace Y]

/-- A Hausdorff open ball about a subset `K` of a metric space `Y`: the compact subsets `L` whose
Hausdorff distance to `K` is less than `ε` (Def. 9.1.3: "whose graph is close to `Γ_u` in the
Hausdorff topology"). -/
def hausdorffBall (K : Set Y) (ε : ℝ) : Set (Set Y) :=
  {L | IsCompact L ∧ Metric.hausdorffDist L K < ε}

/-- The family of Hausdorff balls about `K`, indexed by the positive radii: a neighborhood base
of `K` in the Hausdorff topology on the compact subsets of `Y`. -/
def hausdorffBalls (K : Set Y) : Set (Set (Set Y)) :=
  {B | ∃ ε > 0, B = hausdorffBall K ε}

theorem hausdorffBalls_nonempty (K : Set Y) : (hausdorffBalls K).Nonempty :=
  ⟨hausdorffBall K 1, ⟨1, one_pos, rfl⟩⟩

theorem mem_hausdorffBall_self {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    K ∈ hausdorffBall K ε :=
  ⟨hK, by rw [Metric.hausdorffDist_self_zero]; exact hε⟩

theorem hausdorffBalls_nested {K : Set Y} {B B' : Set (Set Y)} (hB : B ∈ hausdorffBalls K)
    (hB' : B' ∈ hausdorffBalls K) : ∃ B'' ∈ hausdorffBalls K, B'' ⊆ B ∩ B' := by
  obtain ⟨ε, hε, rfl⟩ := hB
  obtain ⟨ε', hε', rfl⟩ := hB'
  refine ⟨hausdorffBall K (min ε ε'), ⟨min ε ε', lt_min hε hε', rfl⟩, ?_⟩
  rintro L ⟨hL, hd⟩
  exact ⟨⟨hL, lt_of_lt_of_le hd (min_le_left _ _)⟩, ⟨hL, lt_of_lt_of_le hd (min_le_right _ _)⟩⟩

end Hausdorff

/-! ### Footnote 30: neighborhood systems and the topology they define -/

/-- Footnote 30 (p. 95), the data in its converse direction: "given a set `X` and for every
`x ∈ X` a nonempty filtered collection of subsets `{N_α^x}` each containing `x`, there is a
unique topology on `X` such that `{N_α^x}` is a neighborhood base at `x` for all `x ∈ X`". -/
structure NeighborhoodSystem (X : Type) (N : X → Set (Set X)) : Prop where
  /-- "A neighborhood base is necessarily nonempty". -/
  nonempty : ∀ x : X, (N x).Nonempty
  /-- Each member is a neighborhood of `x`: it contains `x`. -/
  contains : ∀ x : X, ∀ U ∈ N x, x ∈ U
  /-- "filtered, i.e. for all `α, β`, there exists `γ` with `N_γ ⊆ N_α ∩ N_β`". -/
  filtered : ∀ x : X, ∀ U ∈ N x, ∀ V ∈ N x, ∃ W ∈ N x, W ⊆ U ∩ V

/-- Footnote 30 (p. 95): the unique topology on `X` in which `N x` is a neighborhood base at each
`x`, i.e. every member of `N x` is a neighborhood of `x` and every neighborhood of `x` contains a
member. -/
def NeighborhoodSystem.topologyStatement {X : Type} (N : X → Set (Set X)) : Prop :=
  ∃! t : TopologicalSpace X, ∀ x : X, (@nhds X t x).HasBasis (fun s : Set X => s ∈ N x) id

/-! ### Rigidifying a marked curve (Def. 9.1.3: "ℓ additional marked points … so that it has no automorphisms fixing these points") -/

section Rigidification

variable {g n : ℕ}

/-- The curve of type `(g, n+ℓ)` obtained from `Γ` by adding `ℓ` extra marked points `y`: the
first `n` marks are those of `Γ` and the last `ℓ` marks are `y` (Def. 9.1.3: "We choose some `ℓ`
additional marked points on `C`"). -/
def addMarks (Γ : MarkedCurve g n) (ℓ : ℕ) (y : Fin ℓ → Γ.curve.C)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)) : MarkedCurve g (n + ℓ) :=
  ⟨Γ.curve, Sum.elim Γ.mark y ∘ finSumFinEquiv.symm, hy, Γ.genus_eq⟩

theorem addMarks_old (Γ : MarkedCurve g n) (ℓ : ℕ) (y : Fin ℓ → Γ.curve.C)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)) (i : Fin n) :
    (addMarks Γ ℓ y hy).mark (finSumFinEquiv (Sum.inl i)) = Γ.mark i := by
  simp [addMarks]

theorem addMarks_new (Γ : MarkedCurve g n) (ℓ : ℕ) (y : Fin ℓ → Γ.curve.C)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)) (j : Fin ℓ) :
    (addMarks Γ ℓ y hy).mark (finSumFinEquiv (Sum.inr j)) = y j := by
  simp [addMarks]

/-- A **rigidification** of a curve `Γ` of type `(g, n)` (Def. 9.1.3, p. 95: "We choose some `ℓ`
additional marked points on `C` so that it has no automorphisms fixing these points"): `ℓ` points
`y` on `Γ` such that the re-marked curve `addMarks Γ ℓ y` of type `(g, n+ℓ)` has **trivial
automorphism group** `Aut(C, l, y)` (Def. 9.1.1). -/
structure Rigidification (Γ : MarkedCurve g n) where
  /-- The number `ℓ` of extra marked points. -/
  ℓ : ℕ
  /-- The extra marked points `y₁, …, y_ℓ` on `C`. -/
  y : Fin ℓ → Γ.curve.C
  /-- The extra points are legal marks: distinct from the old marks and from the nodes. -/
  hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)
  /-- The re-marked curve has no automorphism: "it has no automorphisms fixing these points". -/
  rigid : Subsingleton (automorphismGroup (markedRelation g (n + ℓ)) (addMarks Γ ℓ y hy))

end Rigidification

/-! ### The Gromov topology: to be proved (GW03, DM05) -/

section Gromov

/-- A **rigidified image family** at a point `m : M` (Def. 9.1.3): a type `R` of rigidified
representatives, the forgetful map `forget : R → M`, the graph `image z ⊆ Y` of every
representative inside a metric space `Y` (in the application `Y = X × C_{g,n+ℓ}`), and the
representative `centre` of `m` itself, with compact graph. -/
structure RigidifiedFamily (M : Type) (m : M) where
  /-- The rigidified representatives: curves of type `(g, n+ℓ)` carrying a `J`-holomorphic map. -/
  R : Type
  /-- The ambient metric space of the graphs, `X × C_{g,n+ℓ}`. -/
  Y : Type
  [instMetric : MetricSpace Y]
  /-- Forgetting the `ℓ` extra marked points and passing to the isomorphism class. -/
  forget : R → M
  /-- The graph `Γ_u ⊆ Y` of a representative. -/
  image : R → Set Y
  /-- The rigidified representative of `m` at the centre. -/
  centre : R
  /-- The centre represents `m`. -/
  centre_forget : forget centre = m
  /-- The graph of the centre is compact (`C` is compact). -/
  centre_compact : IsCompact (image centre)

attribute [instance] RigidifiedFamily.instMetric

/-- The image neighborhood family at `m` cut out by the Hausdorff balls about the graph of the
centre: `markedNeighborhood forget image B` for `B` a Hausdorff ball about `image centre`
(Def. 9.1.3). -/
def RigidifiedFamily.neighborhoods {M : Type} {m : M} (F : RigidifiedFamily M m) : Set (Set M) :=
  (markedNeighborhood F.forget F.image) '' hausdorffBalls (F.image F.centre)

/-- **To be proved** (Def. 9.1.3, p. 95, with footnote 30) — handed to **GW03** (instantiation
with stable maps) and **DM05** (neighborhood base, separation, compactness).  Let `M` be the
moduli space `M̄^β_{g,n}(X)` of stable maps and, for each `m : M`, let `rig m` be the collection
of rigidified image families obtained from the rigidifications `ρ` of a representative `(C, u)`
of `m` (so `R` = the `J`-holomorphic maps from curves of type `(g, n + ρ.ℓ)`, `forget` forgets
the `ρ.ℓ` extra marked points, `image` is the graph in `X × C_{g,n+ρ.ℓ}`).  Then:
* every point admits a rigidification (`rig m` is nonempty);
* different rigidifications of the same point yield *equivalent* neighborhood bases: their
  families are `mutuallyCofinal` ("Choosing different `ℓ'` marked points yields an equivalent
  neighborhood base");
* the union of the families is a neighborhood system in the sense of footnote 30 and defines a
  unique topology on `M`, the **Gromov topology** (Def. 9.1.3: "which is well-known to be compact
  Hausdorff" — compactness and Hausdorffness are DM05's).

Nothing here presupposes these conclusions. -/
def GromovTopologyStatement (M : Type) (rig : ∀ m : M, Set (RigidifiedFamily M m)) : Prop :=
  (∀ m : M, (rig m).Nonempty) ∧
    (∀ m : M, ∀ F ∈ rig m, ∀ G ∈ rig m, mutuallyCofinal F.neighborhoods G.neighborhoods) ∧
    NeighborhoodSystem.topologyStatement (X := M) (fun m => ⋃ F ∈ rig m, F.neighborhoods)

end Gromov

/-- The image pullback is the Def. 9.1.3 neighborhood with the identity forgetful map: when the
image is defined on classes there is nothing left to forget. -/
theorem markedNeighborhood_id (image : M → Set Y) (B : Set (Set Y)) :
    markedNeighborhood id image B = image ⁻¹' B := by
  ext m
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨m, h, rfl⟩

/-! ### Footnote 34: the thickened topology — to be proved (GW05) -/

section Thickened

variable {E : Type} [TopologicalSpace E] [MetricSpace Y]

/-- Footnote 34 (p. 97): "When `I ≠ ∅`, this topology is easy to define: it is simply given by
using the Hausdorff distance on the image `C ⊆ X × ∏_{α∈I} C_α`", combined with "the obvious
topology for `e_α`" (Def. 9.2.4).  For `M = M̄^β_{g,n}(X)_I`, `Y = X × ∏_{α∈I} C_α`,
`image m` the image of `(u, φ_α) : C → Y` (well defined on the isomorphism class because
`φ_α` identifies `C` with an actual fibre of `C_α → M_α`, Def. 9.2.3 (iii)) and
`coord m = (e_α)_α ∈ E = ∏_{α∈I} E_α`, a neighborhood of `m` is: a Hausdorff ball `B` about
`image m`, pulled back along `image`, intersected with the pullback of an ordinary neighborhood
`V` of `coord m`. -/
def thickenedNeighborhood (image : M → Set Y) (coord : M → E) (m : M) : Set (Set M) :=
  {N | ∃ B ∈ hausdorffBalls (image m), ∃ V ∈ nhds (coord m), N = image ⁻¹' B ∩ coord ⁻¹' V}

/-- **To be proved** (Def. 9.2.4 + footnote 34, p. 97) — handed to **GW05**: for `I ≠ ∅` the
topology on `M̄^β_{g,n}(X)_I` — "the Gromov topology for `(u, φ_α)` and the obvious topology for
`e_α`" — is the unique topology in which, at every `m`, the thickened neighborhoods
`thickenedNeighborhood image coord m` form a neighborhood base. -/
def ThickenedTopologyStatement (image : M → Set Y) (coord : M → E) : Prop :=
  ∃! t : TopologicalSpace M, ∀ m : M,
    (@nhds M t m).HasBasis (fun N : Set M => N ∈ thickenedNeighborhood image coord m) id

end Thickened

end ImplicitAtlas.Full.DM
end
