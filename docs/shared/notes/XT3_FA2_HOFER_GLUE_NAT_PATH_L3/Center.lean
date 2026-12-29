import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.StabView
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.WeightInclusion
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Fixed
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport


noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
theorem compare_weights {d : ℝ} (m : FloerModelledDatum T p q k δ)
    (D : FloerModelledDatum T p q k d) (hle : d ≤ δ)
    (hp : D.stage.path = m.stage.path) (hm : D.stage.map = m.stage.map)
    {n : ℕ} (L : Aux n →ₗ[ℝ] m.Y) (M : Aux n →ₗ[ℝ] D.Y)
    (h : ∀ a, ∃ η, m.tgt.rel (L a) η ∧ D.tgt.rel (M a) η) :
    Function.Surjective (stabilizedValue m.op L) ↔ Function.Surjective (stabilizedValue D.op M) := by
  haveI := m.completeW
  haveI := m.completeY
  haveI := D.completeW
  haveI := D.completeY
  have hd := D.stage.small.2.1
  have hA := m.models
  have hB := D.models
  cases m with | mk R S =>
    cases D with | mk R' S' =>
      cases S
      cases S'
      dsimp only at hp hm
      subst hp
      subst hm
      exact ⟨descend_surjectivity (hδ := hd) (hle := hle) hA hB h,
        lift_surjectivity (hδ := hd) (hle := hle) hA hB h⟩

private theorem weak_transfer {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k δ R') (hp : S.path = S'.path) (hm : S.map = S'.map)
    (C : FloerConnectionData S.includeData.1.raw) :
    ∃ C' : FloerConnectionData S'.includeData.1.raw, ∀ ξ η,
      FloerWeakEquation C .trajectory ξ η → FloerWeakEquation C' .trajectory ξ η := by
  cases S
  cases S'
  dsimp only at hp hm
  subst hp
  subst hm
  exact ⟨C,fun _ _ h => h⟩

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

theorem matrix_diag (s : unitInterval) (y : PlaneCoord) (v : T.E) :
    standardMatrix F s s y v = v := by
  let J := (F.stage s).path.J (y 1)
  let z := floerPoint (F.stage s).map y
  change (1/2 : ℝ) • (v - (J.endo z (J.endo z v) : T.E)) = v
  rw [J.sq]
  module

theorem center_surj (U : UniformCompactStab t F) (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    {R : ℕ} (X : unitInterval → FloerStage T p q k d R)
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (B : unitInterval → (Aux U.n →L[ℝ] D.Y))
    (hle : d ≤ F.weight (γ 0))
    (hp : D.stage.path = (F.stage (γ 0)).path)
    (hm : D.stage.map = (F.stage (γ 0)).map)
    (hX : (X 0).path = (F.stage (γ 0)).path)
    (hX' : (X 0).map = (F.stage (γ 0)).map)
    (hσ : ∀ y, (σ 0 y).toContinuousLinearMap = standardMatrix F (γ 0) (γ 0) y)
    (hA : RealizesOp D X σ A) (hB : RealizesStab F U γ D σ B) :
    A 0 = D.op ∧ Function.Surjective (stabilizedValue D.op (B 0).toLinearMap) := by
  have hpush (η : Form T) : push (σ 0) η = η := by
    funext y
    ext v
    simp only [push, hσ, ContinuousLinearMap.comp_apply, matrix_diag]
  constructor
  · ext w
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep w
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (A 0 w)
    obtain ⟨C,hC⟩ := hA 0
    obtain ⟨C',hC'⟩ := weak_transfer (X 0) D.stage (hX.trans hp.symm) (hX'.trans hm.symm) C
    have hw := (hC w ξ η hξ hη).2
    rw [hpush η] at hw
    exact D.tgt.rel_injective hη ((D.models.2 C' w ξ hξ η
      (D.tgt.isRealization.rep_mem _ _ hη)).mpr (hC' ξ η hw))
  · refine (compare_weights (datum t F (γ 0)) D hle hp hm
      (compactAt U (γ 0)).L (B 0).toLinearMap ?_).mp (compactAt U (γ 0)).surj
    intro a
    obtain ⟨η,hη,hη',_⟩ := hB 0 a
    rw [hpush η] at hη'
    exact ⟨η,hη',hη⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
