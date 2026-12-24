import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Basic

/-!
# PR_ANALYSIS_EL2-ASY-SPEC-GAP: the gap is a genuine least absolute eigenvalue (assembly)

Pardon, arXiv:1309.2370v6, Proposition C.11.1 (p.188) and §C.1.6 (pp.169–170).

The analytic content (closed graph, coercivity, compact self-adjoint inverse, norm-attaining
eigenvalue) was integrated by the sibling cards `…GAP-CLOSED`, `…GAP-INVERSE` and
`…GAP-NORMEIG` and assembled as `gapOfCompactGraph` in `Gap/Basic.lean` (card
`PR_ANALYSIS_EL2-ASY-GAP-ASSEMBLE`).  This file does not re-prove any of it: it re-exports the
result under this card's name and unpacks `isEndGap` into the forms the spectrum cards consume —
the gap is *attained* by an actual eigenvector of `A`, it bounds *every* eigenvalue from below in
absolute value (either sign), and it is a coercivity constant (C.11.7).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Card target `verify_PR_ANALYSIS_EL2_ASY_SPEC_GAP`, verbatim: the least absolute eigenvalue of
a self-adjoint injective orbit operator with compact graph is positive and is a coercivity
constant (Pardon C.11.1, (C.11.7)). -/
theorem gapOfCompactGraph_spec [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    ∃ gap : ℝ, isEndGap (orbitH1 V) A gap ∧
      ∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖ :=
  gapOfCompactGraph A hs hi hcompact

/-- `isEndGap` is *attained* (C.1.6: "precisely, `δ` is the smallest magnitude of any eigenvalue";
C.11.1: "the smallest magnitude of any of its eigenvalues"): some nonzero vector of the domain is
an eigenvector with eigenvalue of absolute value exactly `δ`.  Either sign of the eigenvalue is
allowed, since only its magnitude is constrained. -/
theorem isEndGap_attained {H : Type*} [AddCommGroup H] [Module ℝ H]
    {dom : Submodule ℝ H} {A : ↥dom →ₗ[ℝ] H} {δ : ℝ} (h : isEndGap dom A δ) :
    ∃ (v : ↥dom) (a : ℝ), v.val ≠ 0 ∧ A v = a • v.val ∧ |a| = δ := by
  obtain ⟨a, ha, habs⟩ := h.2.1
  have ha' : ∃ v : ↥dom, v.val ≠ 0 ∧ A v = a • v.val := ha
  obtain ⟨v, hv, hAv⟩ := ha'
  exact ⟨v, a, hv, hAv, habs⟩

/-- `isEndGap` bounds *every* eigenvalue from below in absolute value. -/
theorem isEndGap_le_abs {H : Type*} [AddCommGroup H] [Module ℝ H]
    {dom : Submodule ℝ H} {A : ↥dom →ₗ[ℝ] H} {δ : ℝ} (h : isEndGap dom A δ)
    {b : ℝ} (hb : b ∈ endEigenvalues dom A) : δ ≤ |b| :=
  h.2.2 ⟨b, hb, rfl⟩

/-- The gap of `gapOfCompactGraph` is realized by an actual eigenvalue: there is a nonzero `v`
in the domain and a real `a` with `A v = a • v` whose absolute value is the gap, is a coercivity
constant (C.11.7), and is at most the absolute value of every eigenvalue of `A`. -/
theorem gapOfCompactGraph_attained [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    ∃ (v : ↥(orbitH1 V)) (a : ℝ), v.val ≠ 0 ∧ A v = a • v.val ∧
      (∀ u : ↥(orbitH1 V), |a| * ‖u.val‖ ≤ ‖A u‖) ∧
      ∀ b ∈ endEigenvalues (orbitH1 V) A, |a| ≤ |b| := by
  obtain ⟨gap, hgap, hco⟩ := gapOfCompactGraph A hs hi hcompact
  obtain ⟨v, a, hv, hAv, habs⟩ := isEndGap_attained hgap
  refine ⟨v, a, hv, hAv, ?_, fun b hb => ?_⟩
  · rw [habs]; exact hco
  · have hle := isEndGap_le_abs hgap hb
    rwa [← habs] at hle

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
end
