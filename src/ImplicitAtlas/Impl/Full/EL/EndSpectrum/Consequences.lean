import ImplicitAtlas.Specs.Full.EL.EndSpectrum

/-! Consequences of the definitions in B.5.2 and C.1.6, C.11.1. -/
noncomputable section
namespace ImplicitAtlas.Full.EL

variable {H : Type*} [AddCommGroup H] [Module ℝ H]
    {dom : Submodule ℝ H} {A : ↥dom →ₗ[ℝ] H} {δ : ℝ}

/-- A witness at the exact rate, with either sign possible. -/
theorem isEndGap.attained (h : isEndGap dom A δ) :
    ∃ a : ℝ, ∃ u : ↥dom, u.val ≠ 0 ∧ A u = a • u.val ∧ |a| = δ := by
  obtain ⟨a, ⟨u, hu, he⟩, ha⟩ := h.2.1
  exact ⟨a, u, hu, he, ha⟩

/-- At either sign of any subcritical weight there is no eigenvector.
In particular the unshifted kernel vanishes if a positive gap exists. -/
theorem isEndGap.no_shifted_kernel (h : isEndGap dom A δ) {a : ℝ}
    (ha : |a| < δ) (u : ↥dom) (hu : A u = a • u.val) : u = 0 := by
  apply Subtype.ext
  change u.val = 0
  by_contra hn
  exact isEndGap.excludes dom A h ha ⟨u, hn, hu⟩

theorem isEndGap.injective (h : isEndGap dom A δ) : Function.Injective A := by
  intro u v huv
  apply sub_eq_zero.mp
  apply h.no_shifted_kernel (a := 0) (by simpa using h.1)
  rw [map_sub, huv, sub_self, zero_smul]

/-- B.5.2 uses precisely this elementary implication of the integer spectrum. -/
theorem bubble_weight_excluded
    (h : endEigenvalues dom A = Set.range (fun n : ℤ => (n : ℝ)))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : δ ∉ endEigenvalues dom A := by
  rw [h]
  rintro ⟨n, rfl⟩
  change 0 < (n : ℝ) ∧ (n : ℝ) < 1 at hδ
  have hp : (0 : ℤ) < n := by exact_mod_cast hδ.1
  have hl : n < (1 : ℤ) := by exact_mod_cast hδ.2
  omega

end ImplicitAtlas.Full.EL
end
