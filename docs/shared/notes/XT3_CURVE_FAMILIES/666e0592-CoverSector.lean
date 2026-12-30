import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCentral
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverInitialMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCollarPoint

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

open Metric

def endWeight : Site C → ℝ
  | .inr (.inl (e,_)) => ‖C.σ b e‖
  | _ => 0

def sector (l : Site C) := {w : ℂ | ‖w‖ ≤ 3*C.ρ/4 ∧ endWeight C b l ≤ C.ρ/2 * ‖w‖}

def cut {d : ℕ} (D : Decoration C d) (k : LiftedSite C D) :=
  (fun z : ℂ => z ^ exponent C D k) ⁻¹' sector C b k.1

theorem weight_small (l : Site C) : endWeight C b l < C.ρ^2/4 := by
  rcases l with l|⟨e,v⟩|l
  · exact div_pos (pow_pos C.H.pos _) (by norm_num)
  · exact C.hσ b e
  exact div_pos (pow_pos C.H.pos _) (by norm_num)

theorem cut_compact {d : ℕ} (D : Decoration C d) (k : LiftedSite C D) :
    IsCompact (cut C b D k) := by
  have h : IsClosed (sector C b k.1) :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_norm))
  apply (closedCap_compact (degreeAt_pos (cycles C D k.1) k.2.val) (3*C.ρ/4)).of_isClosed_subset
  · exact h.preimage (continuous_id.pow _)
  exact fun _ hz => hz.1

theorem cut_nonempty {d : ℕ} (D : Decoration C d) (k : LiftedSite C D) :
    (cut C b D k).Nonempty := by
  have hn := sample_norm C.H.pos (degreeAt_pos (cycles C D k.1) k.2.val)
  refine ⟨sampleZ C.ρ (exponent C D k),?_⟩
  change ‖sampleZ C.ρ (exponent C D k) ^ exponent C D k‖ = 3*C.ρ/4 at hn
  exact ⟨hn.le,by rw [hn];nlinarith [weight_small C b k.1,C.H.pos]⟩

theorem sector_small {l : Site C} {w : ℂ} (hw : w ∈ sector C b l) : ‖w‖ < C.ρ :=
  hw.1.trans_lt (by linarith [C.H.pos])

theorem sector_disc {l : Site C} {w : ℂ} (hw : w ∈ sector C b l) :
    w ∈ ball 0 (2*C.ρ) :=
  mem_ball_zero_iff.mpr ((sector_small C b hw).trans (by linarith [C.H.pos]))

theorem sector_node {e : Fin C.δ} {v : Bool} {w : ℂ}
    (hw : w ∈ sector C b (.inr (.inl (e,v)))) (he : C.σ b e ≠ 0) :
    w ∈ band C b ⟨e,he⟩ ∧ ‖C.σ b e / w‖ ≤ C.ρ/2 := by
  have h : ‖C.σ b e‖ ≤ C.ρ/2 * ‖w‖ := hw.2
  have hw₀ : 0 < ‖w‖ := pos_of_mul_pos_right ((norm_pos_iff.mpr he).trans_le h)
    (half_pos C.H.pos).le
  refine ⟨⟨(div_lt_iff₀ C.H.pos).mpr ?_,sector_small C b hw⟩,?_⟩
  · change ‖C.σ b e‖ < ‖w‖ * C.ρ
    nlinarith [C.H.pos]
  rw [norm_div,div_le_iff₀ hw₀]
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
