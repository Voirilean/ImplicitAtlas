import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.VA.CellStrata

noncomputable section
namespace ImplicitAtlas.Full.VA

variable {X S : Type} [TopologicalSpace X] [PartialOrder S] (σ : Stratification X S)
example (s : S) : closedStratum σ s = {x | σ.level x ≤ s} := rfl
example (s : S) : lowerStrata σ s = {x | σ.level x < s} := rfl
example (s t : S) : incidences σ s t ↔ s ≤ t ∧ σ.dim t = σ.dim s + 1 := Iff.rfl
example [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}
    (A : GA.Atlas X ι d) (u : ∀ I, A.charts.space I → S) :
    strataAgree σ A u ↔ σ.level ⁻¹' σ.boundary = A.boundary ∧
      (∀ x, u ∅ (A.base x) = σ.level x) ∧
      ∀ I J y x, GA.Foot A.transitions I J y x → u J y = u I x := Iff.rfl

end ImplicitAtlas.Full.VA
end
