import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Basic

/-!
# Fredholmness of the realized Floer derivative (Pardon, arXiv:1309.2370v6, C.11 and C.13.4)

Every bounded operator which realizes the linearized Floer equation on arbitrary source and target
models is Fredholm.

For a nontrivial target fibre the proof composes the three ingredients: a compact perturbation
reduces to a smooth cylinder which is exactly equal to the orbits near both ends
(`Approximation`), such a cylinder has a cylindrical elliptic presentation (`Presentation`), and a
presentation gives Fredholmness through the comparison with the model operator (`Assembly`).

If the target fibre is trivial, both models are trivial spaces, so there is nothing to prove.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm

open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

/-- A realization of a subsingleton space of representatives is a subsingleton. -/
theorem subsingleton_of_realization {T : Type} [AddCommGroup T] [Module ℝ T] [Subsingleton T]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {rel : X → T → Prop} {carrier : Set T}
    {nrm : T → ℝ} (h : IsClassRealization X rel carrier nrm) : Subsingleton X := by
  refine ⟨fun w₁ w₂ => ?_⟩
  obtain ⟨s, hs⟩ := h.exists_rep w₁
  obtain ⟨t, ht⟩ := h.exists_rep w₂
  have hst : s = t := Subsingleton.elim _ _
  exact h.unique _ _ _ hs (hst ▸ ht)

/-- A real vector space all of whose elements vanish is finite-dimensional. -/
theorem finite_of_forall_zero {V : Type} [AddCommGroup V] [Module ℝ V] (h : ∀ v : V, v = 0) :
    Module.Finite ℝ V := by
  refine Module.Finite.mk ⟨∅, ?_⟩
  rw [Finset.coe_empty, Submodule.span_empty]
  exact ((Submodule.eq_bot_iff _).2 fun v _ => h v).symm

/-- Any operator between subsingleton spaces satisfies `fredholmCondition`. -/
theorem fredholmCondition_of_subsingleton {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hW : ∀ w w' : W, w = w') (hY : ∀ y y' : Y, y = y') (A : W →L[ℝ] Y) :
    fredholmCondition A := by
  have hrange : Set.range A = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨0, hY _ _⟩
  refine ⟨hrange ▸ isClosed_univ, ?_, ?_⟩
  · exact finite_of_forall_zero fun v => Subtype.ext (hW _ _)
  · refine finite_of_forall_zero fun v => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hY y 0]
    exact Submodule.Quotient.mk_zero _

/-- Every bounded operator realizing the linearized Floer equation on arbitrary models satisfies
`fredholmCondition`. -/
theorem proved :
    ∀ (x : FloerOperatorDatum) (W Y : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
      RealizesFloerDerivativeOn ms mt A → fredholmCondition A := by
  intro x W Y _ _ _ _ _ _ ms mt A hA
  by_cases hn : Nontrivial x.raw.target.E
  · refine Approximation.proved x hn ?_ W Y ms mt A hA
    intro U hU hsmooth hR W' Y' _ _ _ _ _ _ ms' mt' A' hA'
    obtain ⟨ι, _, _, D, d, δb, hadm, C, hC⟩ :=
      Presentation.proved ⟨{ x.raw with map := U }, hU⟩ hn hsmooth hR
    exact Assembly.proved _ ι D d δb hadm C hC W' Y' ms' mt' A' hA'
  · haveI : Subsingleton x.raw.target.E := not_nontrivial_iff_subsingleton.mp hn
    have hW : Subsingleton W := subsingleton_of_realization ms.isRealization
    have hY : Subsingleton Y := subsingleton_of_realization mt.isRealization
    exact fredholmCondition_of_subsingleton hW.elim hY.elim A

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm
end
