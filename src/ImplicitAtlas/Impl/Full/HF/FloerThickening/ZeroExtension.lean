import ImplicitAtlas.Specs.Full.HF.FloerThickening

/-!
# The zero-extension formula and the general thickened equation (card HF04)

Pardon (10.3.1): a term defined only on a subset of the domain is extended by zero.  Elementary
properties of `extendedTerm` and of `floerThickEquation`: the two defining equations, support,
linearity, the empty index set, and invariance of the equation under adding indices whose terms
vanish identically (the compatibility used when forgetting thickening data, `J \ I` with `e_α = 0`).
-/

noncomputable section
namespace ImplicitAtlas.Full.HF

section ZeroExtension

variable {C V : Type*}

theorem extendedTerm_of_mem [Zero V] (D : Set C) (t : ↥D → V) {x : C} (h : x ∈ D) :
    extendedTerm D t x = t ⟨x, h⟩ := by
  unfold extendedTerm
  exact dif_pos h

theorem extendedTerm_of_not_mem [Zero V] (D : Set C) (t : ↥D → V) {x : C} (h : x ∉ D) :
    extendedTerm D t x = 0 := by
  unfold extendedTerm
  exact dif_neg h

/-- The extension by zero is supported in the domain of definition. -/
theorem mem_of_extendedTerm_ne_zero [Zero V] (D : Set C) (t : ↥D → V) {x : C}
    (h : extendedTerm D t x ≠ 0) : x ∈ D := by
  by_contra hx
  exact h (extendedTerm_of_not_mem D t hx)

theorem extendedTerm_zero [Zero V] (D : Set C) (x : C) :
    extendedTerm D (fun _ => (0 : V)) x = 0 := by
  by_cases h : x ∈ D
  · exact extendedTerm_of_mem D _ h
  · exact extendedTerm_of_not_mem D _ h

theorem extendedTerm_add [AddZeroClass V] (D : Set C) (t t' : ↥D → V) (x : C) :
    extendedTerm D (fun y => t y + t' y) x = extendedTerm D t x + extendedTerm D t' x := by
  by_cases h : x ∈ D
  · rw [extendedTerm_of_mem D _ h, extendedTerm_of_mem D _ h, extendedTerm_of_mem D _ h]
  · rw [extendedTerm_of_not_mem D _ h, extendedTerm_of_not_mem D _ h,
      extendedTerm_of_not_mem D _ h, add_zero]

theorem extendedTerm_smul {R : Type*} [Zero V] [SMulZeroClass R V] (c : R) (D : Set C)
    (t : ↥D → V) (x : C) : extendedTerm D (fun y => c • t y) x = c • extendedTerm D t x := by
  by_cases h : x ∈ D
  · rw [extendedTerm_of_mem D _ h, extendedTerm_of_mem D _ h]
  · rw [extendedTerm_of_not_mem D _ h, extendedTerm_of_not_mem D _ h, smul_zero]

/-- Extension by zero is compatible with restriction to a larger domain. -/
theorem extendedTerm_mono [Zero V] {D D' : Set C} (h : D ⊆ D') (t : ↥D' → V) (x : C) (hx : x ∈ D) :
    extendedTerm D (fun y => t ⟨y.1, h y.2⟩) x = extendedTerm D' t x := by
  rw [extendedTerm_of_mem D _ hx, extendedTerm_of_mem D' t (h hx)]

end ZeroExtension

section Equation

variable {ι C V : Type*} [AddCommMonoid V]

/-- The thickened equation unfolds to the pointwise formula. -/
theorem floerThickEquation_iff (I : Finset ι) (D : ι → Set C) (t : (i : ι) → ↥(D i) → V)
    (cr : C → V) :
    floerThickEquation I D t cr ↔ ∀ x, cr x + ∑ i ∈ I, extendedTerm (D i) (t i) x = 0 :=
  Iff.rfl

/-- With no thickening terms the equation is `cr = 0`. -/
theorem floerThickEquation_empty (D : ι → Set C) (t : (i : ι) → ↥(D i) → V) (cr : C → V) :
    floerThickEquation (∅ : Finset ι) D t cr ↔ ∀ x, cr x = 0 := by
  unfold floerThickEquation
  simp

/-- Adding indices whose terms vanish identically does not change the equation. -/
theorem floerThickEquation_of_zero {I J : Finset ι} (h : I ⊆ J) (D : ι → Set C)
    (t : (i : ι) → ↥(D i) → V) (cr : C → V)
    (hz : ∀ i ∈ J, i ∉ I → ∀ x, extendedTerm (D i) (t i) x = 0) :
    floerThickEquation J D t cr ↔ floerThickEquation I D t cr := by
  unfold floerThickEquation
  refine forall_congr' fun x => ?_
  rw [Finset.sum_subset h (fun i hi hni => hz i hi hni x)]

/-- A term vanishing outside the domain only matters on the domain: an index whose term is
identically zero on its domain does not contribute. -/
theorem extendedTerm_eq_zero_of_zero [Zero V] (D : Set C) (t : ↥D → V) (h : ∀ y, t y = 0)
    (x : C) : extendedTerm D t x = 0 := by
  by_cases hx : x ∈ D
  · rw [extendedTerm_of_mem D t hx, h]
  · exact extendedTerm_of_not_mem D t hx

end Equation

end ImplicitAtlas.Full.HF
end
