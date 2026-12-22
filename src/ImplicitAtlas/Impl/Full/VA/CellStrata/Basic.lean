/-
Impl layer of card VA06 (Pardon, Def. 6.1.1–2, Lemma 6.1.5, Def. 6.1.6).

All primary definitions, directly verified topological / algebraic properties, and
downstream statements live in `Specs.Full.VA.CellStrata`. This module records additional
immediate helper lemmas for downstream consumers (VA07, VA08).
-/
import ImplicitAtlas.Specs.Full.VA.CellStrata

noncomputable section

namespace ImplicitAtlas.Full.VA

section StratificationHelpers

variable {X S : Type} [TopologicalSpace X] [PartialOrder S] (σ : Stratification X S)

theorem mem_closedStratum_iff (s : S) (x : X) :
    x ∈ closedStratum σ s ↔ σ.level x ≤ s := Iff.rfl

theorem mem_lowerStrata_iff (s : S) (x : X) :
    x ∈ lowerStrata σ s ↔ σ.level x < s := Iff.rfl

theorem mem_openStratum_iff (s : S) (x : X) :
    x ∈ openStratum σ s ↔ σ.level x = s := Iff.rfl

theorem mem_upperStrata_iff (s : S) (x : X) :
    x ∈ upperStrata σ s ↔ s ≤ σ.level x := Iff.rfl

theorem mem_boundarySet_iff (x : X) :
    x ∈ boundarySet σ ↔ σ.level x ∈ σ.boundary := Iff.rfl

theorem closedStratum_mono {s t : S} (hst : s ≤ t) :
    closedStratum σ s ⊆ closedStratum σ t :=
  fun _ hx => le_trans hx hst

theorem lowerStrata_mono {s t : S} (hst : s ≤ t) :
    lowerStrata σ s ⊆ lowerStrata σ t :=
  fun _ hx => lt_of_lt_of_le hx hst

theorem closedStratum_eq_lower_union_open (s : S) :
    closedStratum σ s = lowerStrata σ s ∪ openStratum σ s := by
  ext x
  simp only [closedStratum, lowerStrata, openStratum, Set.mem_union, Set.mem_setOf_eq]
  exact le_iff_lt_or_eq

theorem incidences_lt {s t : S} (h : incidences σ s t) : s < t :=
  lt_of_le_of_ne h.1 (fun heq => by
    have hd := h.2
    rw [heq] at hd
    omega)

end StratificationHelpers

section OrientationHelpers

theorem oR_parity : GradedOrientationLine.oR.parity = 1 := rfl

theorem tensor_parity (L₁ L₂ : GradedOrientationLine) :
    (L₁.tensor L₂).parity = L₁.parity + L₂.parity := rfl

theorem dual_parity (L : GradedOrientationLine) :
    L.dual.parity = L.parity := rfl

end OrientationHelpers

end ImplicitAtlas.Full.VA

end
