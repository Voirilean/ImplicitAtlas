import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.EL.EndSpectrum.Consequences

/-!
# Weights against the spectrum of the asymptotic operators (card EL04W)

Pardon B.5.2 (p. 145–146) uses that the weight `δ ∈ (0,1)` is not an eigenvalue of the asymptotic
operator of any end; with the weight `e^{δ s}` on a positive end the conjugated asymptotic
operator is `A - δ`, on a negative end `A + δ`, so both `δ` and `-δ` must stay out of the
spectrum.  These are the elementary consequences of the admissibility conditions of
`CylindricalEllipticData.Admissible`.  They are only *necessary* inputs of Lockhart–McOwen; they do
not give the Fredholm property of any operator (that is the content of
`CylindricalEllipticAnalysis`).
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

section Weights

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A weight below the gap of a main orbit is not an eigenvalue, with either sign. -/
theorem MainOrbitData.pm_weight_not_eigenvalue (m : MainOrbitData ι) {δ : ℝ} (h0 : 0 < δ)
    (h : δ < m.gap) :
    δ ∉ endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) m.A ∧
      -δ ∉ endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) m.A := by
  refine ⟨isEndGap.excludes _ _ m.isGap ?_, isEndGap.excludes _ _ m.isGap ?_⟩
  · rwa [abs_of_pos h0]
  · rwa [abs_neg, abs_of_pos h0]

/-- `-δ` is not an integer for `δ ∈ (0,1)`; this is the other sign of
`bubble_weight_excluded`. -/
theorem neg_bubble_weight_excluded {H : Type*} [AddCommGroup H] [Module ℝ H]
    {dom : Submodule ℝ H} {A : ↥dom →ₗ[ℝ] H} {δ : ℝ}
    (h : endEigenvalues dom A = Set.range (fun n : ℤ => (n : ℝ)))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : -δ ∉ endEigenvalues dom A := by
  rw [h]
  rintro ⟨n, hn⟩
  have h1 : 0 < δ := hδ.1
  have h2 : δ < 1 := hδ.2
  have hn' : (n : ℝ) = -δ := hn
  have h3 : (-1 : ℝ) < (n : ℝ) := by linarith
  have h4 : (n : ℝ) < 0 := by linarith
  have h5 : (-1 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < 0 := by exact_mod_cast h4
  omega

/-- **The weight of every end avoids the spectrum of its asymptotic operator, with both signs.**
On a bubble end this is the integer spectrum and `δ_b ∈ (0,1)`; on a main end it is the gap
`δ_m < min |spec|`. -/
theorem CylindricalEllipticData.Admissible.weight_not_eigenvalue
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm) (e : D.E) :
    D.endWeight δb δm e ∉
        endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) (D.endData e).spectral.operator ∧
      -D.endWeight δb δm e ∉
        endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) (D.endData e).spectral.operator := by
  have hb := h.weights.1
  have hm := h.weights.2.1
  have hgap : (D.endData e).spectral.isMain → δm < (D.endData e).spectral.gap :=
    fun hmn => h.weights.2.2 ⟨e, hmn⟩
  have hs := (h.ends e).spectral
  unfold CylindricalEllipticData.endWeight
  generalize (D.endData e).spectral = sp at hs hgap ⊢
  cases sp with
  | bubble J A =>
    obtain ⟨-, -, -, hspec, -⟩ := hs
    exact ⟨bubble_weight_excluded hspec hb, neg_bubble_weight_excluded hspec hb⟩
  | main m =>
    exact m.pm_weight_not_eigenvalue hm.1 (hgap trivial)

/-- The weights are positive and below one, on bubble and on main ends alike. -/
theorem CylindricalEllipticData.Admissible.weight_mem_Ioo
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm) (e : D.E) :
    D.endWeight δb δm e ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold CylindricalEllipticData.endWeight
  generalize (D.endData e).spectral = sp
  cases sp with
  | bubble J A => exact h.weights.1
  | main m => exact h.weights.2.1

/-- A main weight is below the gap of its own orbit. -/
theorem CylindricalEllipticData.Admissible.main_weight_lt_gap
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm) (e : D.E)
    (hmn : (D.endData e).spectral.isMain) : δm < (D.endData e).spectral.gap :=
  h.weights.2.2 ⟨e, hmn⟩

end Weights

section Comparison

/-- The weighted model of the comparison has the bubble weight in the first slot. -/
theorem comparisonWeights_true_fst (bubble main : ℝ) :
    (comparisonWeights bubble main true).1 = some bubble := rfl

/-- The disc model has no bubble exponent at all; it is not the exponent `0`. -/
theorem comparisonWeights_false_fst (bubble main : ℝ) :
    (comparisonWeights bubble main false).1 = none := rfl

theorem comparisonWeights_false_ne_zero (bubble main : ℝ) :
    (comparisonWeights bubble main false).1 ≠ some 0 := by
  simp [comparisonWeights]

/-- The main weight is the same in the two rows. -/
theorem comparisonWeights_snd (bubble main : ℝ) (b : Bool) :
    (comparisonWeights bubble main b).2 = main := by
  cases b <;> rfl

/-- With no main end the main weight is unconstrained except for `δ_m ∈ (0,1)`: the condition on
the gaps is vacuous, so the compact and the only-bubble cases are admissible. -/
theorem admissibleEndWeights_of_isEmpty {I : Type*} [IsEmpty I] (gap : I → ℝ) {δb δm : ℝ}
    (hb : δb ∈ Set.Ioo (0 : ℝ) 1) (hm : δm ∈ Set.Ioo (0 : ℝ) 1) :
    AdmissibleEndWeights gap δb δm :=
  ⟨hb, hm, fun i => (IsEmpty.false i).elim⟩

end Comparison

end ImplicitAtlas.Full.EL
end
