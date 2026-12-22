import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Specs.Full.HF.FloerThickening

noncomputable section
namespace ImplicitAtlas.Full.HF

example {C V : Type} [Zero V] (D : Set C) (t : ↥D → V) (x : C) (h : x ∈ D) :
    extendedTerm D t x = t ⟨x, h⟩ := by
  unfold extendedTerm
  exact dif_pos h
example {C V : Type} [Zero V] (D : Set C) (t : ↥D → V) (x : C) (h : x ∉ D) :
    extendedTerm D t x = 0 := by
  unfold extendedTerm
  exact dif_neg h
example {ι C V : Type} [AddCommMonoid V] (I : Finset ι)
    (D : ι → Set C) (t : (i : ι) → ↥(D i) → V) (cr : C → V) :
    floerThickEquation I D t cr ↔ ∀ x, cr x + ∑ i ∈ I, extendedTerm (D i) (t i) x = 0 :=
  Iff.rfl

end ImplicitAtlas.Full.HF
end
