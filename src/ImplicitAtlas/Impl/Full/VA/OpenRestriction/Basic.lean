import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Basic
import ImplicitAtlas.Specs.Full.VA.CellStrata

/-! Open restriction with cell-like stratifications.
Pardon, arXiv:1309.2370v6, Definitions 6.1.1, 6.1.2 and 6.1.6, diagram (6.1.1).
The underlying atlas and all chart embeddings are fixed by the geometric input. -/

noncomputable section

namespace ImplicitAtlas.Full.VA

variable {X X₀ S S₀ : Type}
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}

/-- Comparison over the specified open chart embeddings. Orientation lines agree
as graded lines, and the odd maps agree on every codimension-one incidence. -/
def StratifiedRestriction (A : StratifiedAtlas X S ι d) (f : ι₀ → ι)
    {lab₀ : GA.Labels.{0, 0} ι₀} (P : GA.PreAtlas X₀ lab₀) (hP : P.Valid d)
    (j : X₀ → X) (V : ∀ I : Finset ι, Set (A.atlas.charts.space I))
    (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S)
    (B : StratifiedAtlas X₀ S₀ ι₀ d) : Prop :=
  ∃ hA : GA.Atlas.ofPre P hP = B.atlas,
    (∀ (I : Finset ι₀) (y : P.charts.space I),
      φ (B.chartLevel I (cast (congrArg (fun C : GA.Atlas X₀ ι₀ d => C.charts.space I) hA) y)) =
        A.chartLevel (I.image f) (R.e I y)) ∧
    (∀ x : X₀, φ (B.baseStrata.level x) = A.baseStrata.level (j x)) ∧
    B.baseStrata.boundary = φ ⁻¹' A.baseStrata.boundary ∧
    ∃ hdim : ∀ s : S₀, B.baseStrata.dim s = A.baseStrata.dim (φ s),
      (∀ s : S₀, B.orientData.line s = A.orientData.line (φ s)) ∧
      ∀ (s t : S₀) (hst : s ≤ t) (hd : B.baseStrata.dim t = B.baseStrata.dim s + 1),
        HEq (B.orientData.coboundary hst hd)
          (A.orientData.coboundary (φ.monotone hst)
            ((hdim t).symm.trans (hd.trans (congrArg (fun n : ℤ => n + 1) (hdim s)))))

/-- Lift each valid geometric open restriction to a stratified atlas, keeping
the given index equivalence, base map and chart embeddings. -/
def StratifiedAtlasOpenRestrictStatement : Prop :=
  ∀ {X X₀ S S₀ : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
    (A : StratifiedAtlas X S ι d) (f : ι₀ ≃ ι)
    {lab₀ : GA.Labels.{0, 0} ι₀} (P : GA.PreAtlas X₀ lab₀) (hP : P.Valid d)
    (j : X₀ → X) (V : ∀ I : Finset ι, Set (A.atlas.charts.space I))
    (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S),
    IsUpperSet (Set.range φ) →
    (∀ (I : Finset ι) (y : A.atlas.charts.space I), y ∈ V I →
      A.chartLevel I y ∈ Set.range φ) →
    ∃ B : StratifiedAtlas X₀ S₀ ι₀ d, StratifiedRestriction A f P hP j V R φ B

end ImplicitAtlas.Full.VA

end
