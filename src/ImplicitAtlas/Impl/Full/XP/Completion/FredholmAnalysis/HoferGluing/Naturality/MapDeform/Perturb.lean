import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Leg
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Window

/-! # Perturbation bounds and actual compact stabilizations in moving fibers -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction

section
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {D D' : W →L[ℝ] Y} {L : Aux n →ₗ[ℝ] Y} {Q : Y →L[ℝ] Aux n × W}

theorem aug_diff_le (L : Aux n →ₗ[ℝ] Y) (D D' : W →L[ℝ] Y) (z : Aux n × W) :
    ‖augmented D' L z - augmented D L z‖ ≤ ‖D' - D‖ * ‖z‖ := by
  change ‖(L z.1 + D' z.2) - (L z.1 + D z.2)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact ((D' - D).le_opNorm z.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))

theorem split_error (hs : SplitBy (augmented D L) Q) (D' : W →L[ℝ] Y) :
    ‖(augmented D' L).comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ ‖D' - D‖ * ‖Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖augmented D' L (Q y) - y‖ ≤ _
  calc
    _ = ‖augmented D' L (Q y) - augmented D L (Q y)‖ := by rw [hs y]
    _ ≤ ‖D' - D‖ * ‖Q y‖ := aug_diff_le L D D' _
    _ ≤ ‖D' - D‖ * (‖Q‖ * ‖y‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm y) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem nearly_split [CompleteSpace Y] (hs : SplitBy (augmented D L) Q)
    (hd : ‖D' - D‖ * ‖Q‖ ≤ 1 / 2) :
    CanCorrect (augmented D' L) Q := by
  apply canCorrect_of_norm_lt
  rw [norm_sub_rev]
  exact (split_error hs D').trans_lt (hd.trans_lt (by norm_num))

theorem proj_close (hs : SplitBy (augmented D L) Q)
    (hd : ‖D' - D‖ * ‖Q‖ ≤ 1 / 2) (hc : CanCorrect (augmented D' L) Q)
    (z : stabilizedKernel D L) :
    ‖z.1 - proj (augmented D' L) Q z.1‖ ≤ 2 * (‖D' - D‖ * ‖Q‖) * ‖z‖ := by
  have h := aug_diff_le L D D' z.1
  have hz : augmented D L z.1 = 0 := z.2
  rw [hz, sub_zero] at h
  refine (proj_error hc ((split_error hs D').trans hd) z.1).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * ‖Q‖)).trans_eq ?_
  change 2 * ‖Q‖ * (‖D' - D‖ * ‖z‖) = _
  ring
end

namespace Window

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n n' : FloerModelledDatum T p q k δ} (X : Window m)

def moveStab (C : FloerCompactStabilization m) (h : n.stage.includeData ∈ X.V)
    {Q : m.Y →L[ℝ] Aux C.n × m.W}
    (hc : CanCorrect (augmented (X.op ⟨n.stage.includeData,h⟩) C.L) Q) :
    FloerCompactStabilization n where
  n := C.n
  L := (X.leave h).symm.toLinearMap.comp C.L
  surj := by
    intro y
    obtain ⟨⟨a,w⟩,hw⟩ := hc.split.onto (X.leave h y)
    refine ⟨(a,(X.enter h).symm w), (X.leave h).injective ?_⟩
    change X.leave h ((X.leave h).symm (C.L a) + n.op ((X.enter h).symm w)) = _
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, X.op_comm]
    exact hw
  away := by
    intro a
    obtain ⟨η,hη,R,hR⟩ := C.away a
    refine ⟨_,X.leave_rep h (C.L a) η hη,R,fun y hy => ?_⟩
    rw [hR y hy]
    exact ContinuousLinearMap.comp_zero _

theorem moveStab_eq (C : FloerCompactStabilization m) (h : n.stage.includeData ∈ X.V)
    {Q : m.Y →L[ℝ] Aux C.n × m.W}
    (hc : CanCorrect (augmented (X.op ⟨n.stage.includeData,h⟩) C.L) Q) (a : Aux C.n) :
    X.leave h ((X.moveStab C h hc).L a) = C.L a :=
  (X.leave h).apply_symm_apply _

end Window
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
