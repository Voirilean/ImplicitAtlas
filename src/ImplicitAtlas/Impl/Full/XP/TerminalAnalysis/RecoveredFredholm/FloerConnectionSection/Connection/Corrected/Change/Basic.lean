import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JTrans.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JDiff.Basic

noncomputable section
set_option maxHeartbeats 800000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

/-- The corrected Christoffel symbols obey the second order transformation law of a connection. -/
theorem corrected_changes_coordinates :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F), F.ChangesCoordinates C.corrected := by
  intro F C s a b y hy hys
  intro f A v w
  have hov : y ∈ correctedOverlap F a b := ⟨hy, hys⟩
  obtain ⟨-, -, hmaps, htrans⟩ := corrected_complex_geometry.2 F a b
  have hz : f y ∈ (F.localChart b).target := hmaps hov
  have hLJ : ∀ x, A (F.complexAt s a y x) = F.complexAt s b (f y) (A x) := fun x =>
    htrans s y hov x
  have hsq : ∀ x, F.complexAt s b (f y) (F.complexAt s b (f y) x) = -x := fun x =>
    corrected_complex_geometry.1 F s b (f y) hz x
  have hlc : ∀ v w, A (C.lc s a y v w) =
      fderiv ℝ (fderiv ℝ f) y v w + C.lc s b (f y) (A v) (A w) :=
    C.changes s a b y hy hys
  have hdJ : A (fderiv ℝ (F.complexAt s a) y v w) +
        fderiv ℝ (fderiv ℝ f) y v (F.complexAt s a y w) =
      fderiv ℝ (F.complexAt s b) (f y) (A v) (A w) +
        F.complexAt s b (f y) (fderiv ℝ (fderiv ℝ f) y v w) :=
    corrected_complex_transition_deriv F s a b y hov v w
  have hdJ' := eq_sub_of_add_eq hdJ
  have e : ∀ p q r : F.target.E, p - q + (q + r) = p + r := fun p q r => by abel
  rw [C.corrected_apply, C.corrected_apply, map_smul, map_sub, hLJ, map_add, hlc, hlc, hLJ,
    hdJ', e]
  simp only [map_add, hsq]
  module

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
