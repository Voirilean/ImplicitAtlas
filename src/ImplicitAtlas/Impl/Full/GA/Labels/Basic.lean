import ImplicitAtlas.Specs.Full.GA.Labels

/-!
# Basic interface for covering-group labels (GA01)

Interface lemmas for the data of `ImplicitAtlas.Specs.Full.GA.Labels` (Pardon, Def. 3.1.1 and
Convention 4.0.1): the coordinate formulas for `obsAction`, `gammaRes`, `eRes`, the complement
maps and the extensions by units / zero. Everything here is definitional (`rfl`, `dif_pos`,
`dif_neg`); no mathematical content is added.
-/

noncomputable section

namespace ImplicitAtlas.Full.GA

universe u v

-- The `Monoid` structure on `E a →L[ℝ] E a` is found by a long instance search (see Specs file).
set_option synthInstance.maxHeartbeats 1000000

section Classical
open Classical

variable {ι : Type u} (L : Labels ι) {I J : Finset ι}

/-- The `a`-th coordinate of the action of `Γ I` on `E I`. -/
@[simp] theorem obsAction_apply (I : Finset ι) (g : Gamma L I) (e : E L I) (a : ↥I) :
    obsAction L I g e a = L.ρ a.val (g a) (e a) := rfl

/-- Restriction of a group element to the smaller index set, in coordinates. -/
@[simp] theorem gammaRes_apply (h : I ⊆ J) (g : Gamma L J) (a : ↥I) :
    gammaRes L h g a = g ⟨a.val, h a.property⟩ := rfl

/-- The complement of a group element, in coordinates. -/
@[simp] theorem gammaCompl_apply (h : I ⊆ J) [DecidableEq ι] (g : Gamma L J) (b : ↥(J \ I)) :
    gammaCompl L h g b = g ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩ := rfl

/-- Extension by the unit agrees with the given element on `I`. -/
theorem gammaExtend_apply_of_mem (h : I ⊆ J) (g : Gamma L I) (b : ↥J) (hb : b.val ∈ I) :
    gammaExtend L h g b = g ⟨b.val, hb⟩ := dif_pos hb

/-- Extension by the unit is trivial off `I`. -/
theorem gammaExtend_apply_of_not_mem (h : I ⊆ J) (g : Gamma L I) (b : ↥J) (hb : b.val ∉ I) :
    gammaExtend L h g b = 1 := dif_neg hb

/-- Restriction of an obstruction vector to the smaller index set, in coordinates. -/
@[simp] theorem eRes_apply (h : I ⊆ J) (e : E L J) (a : ↥I) :
    eRes L h e a = e ⟨a.val, h a.property⟩ := rfl

/-- The complement of an obstruction vector, in coordinates. -/
@[simp] theorem eCompl_apply (h : I ⊆ J) [DecidableEq ι] (e : E L J) (b : ↥(J \ I)) :
    eCompl L h e b = e ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩ := rfl

/-- Extension by zero agrees with the given vector on `I`. -/
theorem eExtend_apply_of_mem (h : I ⊆ J) (e : E L I) (b : ↥J) (hb : b.val ∈ I) :
    eExtend L h e b = e ⟨b.val, hb⟩ := dif_pos hb

/-- Extension by zero vanishes off `I`. -/
theorem eExtend_apply_of_not_mem (h : I ⊆ J) (e : E L I) (b : ↥J) (hb : b.val ∉ I) :
    eExtend L h e b = 0 := dif_neg hb

/-- Restriction of a group element to a singleton picks the corresponding coordinate. -/
theorem gammaRes_singleton (a : ι) (ha : a ∈ J) (g : Gamma L J) :
    gammaRes L (Finset.singleton_subset_iff.2 ha) g ⟨a, Finset.mem_singleton_self a⟩ =
      g ⟨a, ha⟩ := rfl

/-- Restriction of an obstruction vector to a singleton picks the corresponding coordinate. -/
theorem eRes_singleton (a : ι) (ha : a ∈ J) (e : E L J) :
    eRes L (Finset.singleton_subset_iff.2 ha) e ⟨a, Finset.mem_singleton_self a⟩ = e ⟨a, ha⟩ := rfl

end Classical

/-- The dimension of the obstruction space over the empty set. -/
theorem dimE_empty : dimE L ∅ = 0 := by simp [dimE]

/-- The dimension of the obstruction space over a singleton. -/
theorem dimE_singleton (a : ι) : dimE L {a} = L.dim a := by simp [dimE]

end ImplicitAtlas.Full.GA

end

