import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic

/-!
# Existence of a `FloerModelledDatum` over any `FloerStage`

Packages `FloerDerivative.existence` and `FloerDerivative.onModels` as an opaque existential
theorem so downstream pregluing assembly never unfolds `Classical.choose` witnesses.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

/-- Any `FloerStage` admits a `FloerModelledDatum` with the same path and cylinder map. -/
theorem exists_modelledDatum {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a : FloerStage T p r k δ R) :
    ∃ m : FloerModelledDatum T p r k δ, m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, hW₁, hW₂, hY₁, hY₂, _, _, _, ms, mt, _⟩ := FloerDerivative.existence a.includeData.1
  letI : NormedAddCommGroup W := hW₁
  letI : NormedSpace ℝ W := hW₂
  letI : NormedAddCommGroup Y := hY₁
  letI : NormedSpace ℝ Y := hY₂
  obtain ⟨cW, cY, D, hmod, hfred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  exact ⟨{
    R := R
    stage := a
    W := W
    Y := Y
    completeW := cW
    completeY := cY
    op := D
    src := ms
    tgt := mt
    models := hmod
    fredholm := hfred }, rfl, rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
