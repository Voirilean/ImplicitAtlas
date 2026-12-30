import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.FA.CornerAtlas

/-! Open restriction of the geometric atlas, with a change of index set.
Pardon, arXiv:1309.2370v6, Definitions 3.1.1 and 3.2.1, Remark 3.1.5.
The label and coordinate comparisons follow the conventions of FA.IsRestriction. -/

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}

/-- The open chart domains lie over exactly the prescribed part of the base.
Saturation is required along the whole graph of each footprint map. -/
def IsSaturatedOpenFamily (A : Atlas X ι d) (j : X₀ → X)
    (V : ∀ I : Finset ι, Set (A.charts.space I)) : Prop :=
  (∀ I, IsOpen (V I)) ∧
  (∀ (I : Finset ι) (g : Gamma A.lab I) (y : A.charts.space I),
    y ∈ V I → A.charts.act I g y ∈ V I) ∧
  (∀ (I J : Finset ι) (y : A.charts.space J) (x : A.charts.space I),
    Foot A.transitions I J y x → (y ∈ V J ↔ x ∈ V I)) ∧
  V ∅ = A.base '' Set.range j

/-- Chartwise comparison with the specified open subspaces of an atlas.
Validity of the new atlas is a separate assertion. -/
structure OpenRestriction (A : Atlas X ι d) (f : ι₀ → ι) {lab₀ : Labels.{0, 0} ι₀}
    (P : PreAtlas X₀ lab₀) (j : X₀ → X)
    (V : ∀ I : Finset ι, Set (A.charts.space I)) where
  label : ∀ a, FA.labelAt A.lab (f a) = FA.labelAt lab₀ a
  e : ∀ I : Finset ι₀, P.charts.space I → A.charts.space (I.image f)
  openEmbedding : ∀ I, Topology.IsOpenEmbedding (e I)
  range_eq : ∀ I, Set.range (e I) = V (I.image f)
  act : ∀ (I : Finset ι₀) (g : Gamma lab₀ I) (g' : Gamma A.lab (I.image f)),
    (∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a)) →
      ∀ y, e I (P.charts.act I g y) = A.charts.act (I.image f) g' (e I y)
  coord : ∀ (I : Finset ι₀) (a : ↥I) (y : P.charts.space I),
    HEq (A.charts.coord (I.image f) ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ (e I y))
      (P.charts.coord I a y)
  foot : ∀ (I J : Finset ι₀), I ⊆ J → ∀ y : P.charts.space I,
    y ∈ P.charts.foot I J ↔ e I y ∈ A.charts.foot (I.image f) (J.image f)
  reg : ∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.reg I ↔ e I y ∈ A.charts.reg (I.image f)
  bd : ∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.bd I ↔ e I y ∈ A.charts.bd (I.image f)
  foot_iff : ∀ (I J : Finset ι₀) (y : P.charts.space J) (x : P.charts.space I),
    Foot P.transitions I J y x ↔
      Foot A.transitions (I.image f) (J.image f) (e J y) (e I x)
  base : ∀ x : X₀, HEq (e ∅ (P.base x)) (A.base (j x))

/-- Restrict a geometric atlas to a prescribed saturated open family and
transport its labels along a bijection, preserving the virtual dimension. -/
def AtlasOpenRestrictStatement : Prop :=
  ∀ {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
    (A : Atlas X ι d) (f : ι₀ ≃ ι) (j : X₀ → X)
    (V : ∀ I : Finset ι, Set (A.charts.space I)),
    Continuous j → Function.Injective j → IsSaturatedOpenFamily A j V →
      ∃ (lab₀ : Labels.{0, 0} ι₀) (P : PreAtlas X₀ lab₀),
        P.Valid d ∧ Nonempty (OpenRestriction A f P j V)

end ImplicitAtlas.Full.GA

end
