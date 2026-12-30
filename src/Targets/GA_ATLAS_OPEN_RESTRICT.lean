import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Proof

noncomputable section
namespace ImplicitAtlas.Full.GA

/-- Check existence and validity directly from the four domain conditions. -/
theorem verify_GA_ATLAS_OPEN_RESTRICT
    {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
    (A : Atlas X ι d) (f : ι₀ ≃ ι) (j : X₀ → X)
    (V : ∀ I : Finset ι, Set (A.charts.space I))
    (hj : Continuous j) (hinj : Function.Injective j)
    (ho : ∀ I, IsOpen (V I))
    (ha : ∀ (I : Finset ι) (g : Gamma A.lab I) (y : A.charts.space I),
      y ∈ V I → A.charts.act I g y ∈ V I)
    (hs : ∀ (I J : Finset ι) (y : A.charts.space J) (x : A.charts.space I),
      Foot A.transitions I J y x → (y ∈ V J ↔ x ∈ V I))
    (hb : V ∅ = A.base '' Set.range j) :
    ∃ (lab₀ : Labels.{0, 0} ι₀) (P : PreAtlas X₀ lab₀),
      P.Valid d ∧ Nonempty (OpenRestriction A f P j V) :=
  atlas_open_restrict A f j V hj hinj ⟨ho, ha, hs, hb⟩

example {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
    (A : Atlas X ι d) (f : ι₀ → ι) {lab₀ : Labels.{0, 0} ι₀}
    (P : PreAtlas X₀ lab₀) (j : X₀ → X) (V : ∀ I : Finset ι, Set (A.charts.space I))
    (R : OpenRestriction A f P j V) :
    (∀ a, FA.labelAt A.lab (f a) = FA.labelAt lab₀ a) ∧
    (∀ I, Topology.IsOpenEmbedding (R.e I)) ∧
    (∀ I, Set.range (R.e I) = V (I.image f)) ∧
    (∀ (I : Finset ι₀) (g : Gamma lab₀ I) (g' : Gamma A.lab (I.image f)),
    (∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a)) →
      ∀ y, R.e I (P.charts.act I g y) = A.charts.act (I.image f) g' (R.e I y)) ∧
    (∀ (I : Finset ι₀) (a : ↥I) (y : P.charts.space I),
    HEq (A.charts.coord (I.image f) ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ (R.e I y))
      (P.charts.coord I a y)) ∧
    (∀ (I J : Finset ι₀), I ⊆ J → ∀ y : P.charts.space I,
    y ∈ P.charts.foot I J ↔ R.e I y ∈ A.charts.foot (I.image f) (J.image f)) ∧
    (∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.reg I ↔ R.e I y ∈ A.charts.reg (I.image f)) ∧
    (∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.bd I ↔ R.e I y ∈ A.charts.bd (I.image f)) ∧
    (∀ (I J : Finset ι₀) (y : P.charts.space J) (x : P.charts.space I),
    Foot P.transitions I J y x ↔
      Foot A.transitions (I.image f) (J.image f) (R.e J y) (R.e I x)) ∧
    (∀ x : X₀, HEq (R.e ∅ (P.base x)) (A.base (j x))) :=
  ⟨R.label, R.openEmbedding, R.range_eq, R.act, R.coord,
    R.foot, R.reg, R.bd, R.foot_iff, R.base⟩

end ImplicitAtlas.Full.GA
end
