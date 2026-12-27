import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic

/-! Pardon, Appendix C, (C.13.2–4): the unthickened Floer derivative.

The statement is assembled from the section models (existence and uniqueness), the
boundedness of the derivative on any pair of models, its Fredholm property, and the
weak bridge with the cylindrical rows. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection

/-- On any pair of models the spaces are complete and the derivative is a bounded
Fredholm operator. -/
theorem onModels : FloerDerivativeOnModels := by
  intro x W Y _ _ _ _ ms mt
  obtain ⟨W', _, _, hW', ms', _⟩ := FloerModels.proved.1 x ms.choice
  obtain ⟨Y', _, _, hY', mt', _⟩ := FloerModels.proved.2.1 x mt.choice
  obtain ⟨e, _, _⟩ := FloerModels.proved.2.2.1 x W' W ms' ms
  obtain ⟨f, _, _⟩ := FloerModels.proved.2.2.2 x Y' Y mt' mt
  have hW : CompleteSpace W :=
    (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isUniformEmbedding).mp hW'
  have hY : CompleteSpace Y :=
    (completeSpace_congr (e := f.toLinearEquiv.toEquiv) f.isUniformEmbedding).mp hY'
  obtain ⟨A, hA⟩ := FloerOperatorBound.proved x W Y ms mt
  exact ⟨hW, hY, A, hA, FloerOperatorFredholm.proved x W Y ms mt A hA⟩

/-- Every legal input has complete models with a bounded derivative. -/
theorem existence : FloerDerivativeExistence := by
  intro x
  obtain ⟨c⟩ := Norm.floerNormChoice_nonempty x.raw
  obtain ⟨W, hW₁, hW₂, _, ms, _⟩ := FloerModels.proved.1 x c
  obtain ⟨Y, hY₁, hY₂, _, mt, _⟩ := FloerModels.proved.2.1 x c
  obtain ⟨hW, hY, A, hA, _⟩ := onModels x W Y ms mt
  exact ⟨W, Y, hW₁, hW₂, hY₁, hY₂, A, hW, hY, ms, mt, hA⟩

/-- Two realizations are identified by the unique isomorphisms of the models. -/
theorem comparison : FloerDerivativeComparison := by
  intro x W Y V Z _ _ _ _ _ _ _ _ ms mt ns nt A B ha hb
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.1 x W V ms ns
  obtain ⟨f, hf, _⟩ := FloerModels.proved.2.2.2 x Y Z mt nt
  exact ⟨e, f, he, hf, ha.commutes hb he hf⟩

theorem proved : FloerDerivativeAnalysis :=
  ⟨existence, onModels, onModels.fredholm, comparison, FloerThickening.proved.1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative
