import ImplicitAtlas.Specs.Full.EL.SectionExpTransport

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
example : Prop := SectionExpAnalysis
variable {ι : Type} [Fintype ι]
example (h : SectionExpAnalysis) : ∀ (r : ℕ) (κ : Type) [Fintype κ] (D : Set (ι → ℝ)) (x : ι → ℝ),
    TrueTangentSpaceIsKernel r κ D x :=
  sectionExpAnalysis_spec h

end ImplicitAtlas.Full.EL
end
