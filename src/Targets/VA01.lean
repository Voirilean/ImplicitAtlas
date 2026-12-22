import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation

noncomputable section
namespace ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)
example (p : GA.E A.lab Finset.univ × (ι → ℝ) × A.charts.space J) :
    p ∈ deform A I J ↔ I ⊆ J ∧ p.2.2 ∈ A.charts.reg J ∧ (∀ a, 0 ≤ p.2.1 a) ∧
    (∀ a, a ∉ I → p.2.1 a = 0) ∧
    (∀ a : ↥J, A.charts.coord J a p.2.2 =
      p.2.1 a.val • p.1 ⟨a.val, Finset.mem_univ _⟩) ∧
    ∃ y ∈ A.charts.reg (positiveIndex p.2.1),
      GA.Foot A.transitions (positiveIndex p.2.1) J p.2.2 y := Iff.rfl
example (K : KSet X) (p : ↥(deform A I J)) :
    p ∈ supp A I J K ↔ p.val.1 = 0 ∧
      ∃ x ∈ K.val, GA.Foot A.transitions ∅ J p.val.2.2 (A.base x) := Iff.rfl
example (p : ↥(deform A I J)) : p ∈ boundaryPart A I J ↔
    p.val.2.2 ∈ A.charts.bd J := Iff.rfl

end ImplicitAtlas.Full.VA
end
