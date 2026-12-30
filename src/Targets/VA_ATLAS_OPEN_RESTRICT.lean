import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Basic
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Proof

noncomputable section
namespace ImplicitAtlas.Full.VA

/-- Verify the full comparison over the supplied geometric restriction. -/
theorem verify_VA_ATLAS_OPEN_RESTRICT
    {X X₀ S S₀ : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
    (A : StratifiedAtlas X S ι d) (f : ι₀ ≃ ι)
    {lab₀ : GA.Labels.{0, 0} ι₀} (P : GA.PreAtlas X₀ lab₀) (hP : P.Valid d)
    (j : X₀ → X) (V : ∀ I : Finset ι, Set (A.atlas.charts.space I))
    (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S)
    (hu : IsUpperSet (Set.range φ))
    (hv : ∀ (I : Finset ι) (y : A.atlas.charts.space I), y ∈ V I →
      A.chartLevel I y ∈ Set.range φ) :
    ∃ B : StratifiedAtlas X₀ S₀ ι₀ d,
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
                ((hdim t).symm.trans (hd.trans (congrArg (fun n : ℤ => n + 1) (hdim s))))) :=
  stratified_atlas_open_restrict A f P hP j V R φ hu hv

end ImplicitAtlas.Full.VA
end
