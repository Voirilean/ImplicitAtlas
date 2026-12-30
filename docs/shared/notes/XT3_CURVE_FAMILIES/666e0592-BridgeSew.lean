import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Fibres

/-! Holomorphic maps out of a normalization are determined by compatible maps on the
outer part and the annuli. The two outer collars are the only overlaps. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace Sew
variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ,ℂ) ω N] {m d : ℕ} {S : Setup N m} {br : Fin d × Bool → N} {ρ : ℝ}
  {t : S.B} {σ : Fin d → ℂ} (H : Discs S br ρ) (Q : Nrm S br ρ t σ)
  {T : Type}
  (f : Fib S t → T) (w : Fin d → ℂ → T)


variable
  (left : ∀ (j : Fin d) (z : ℂ), ρ / 2 < ‖z‖ → ‖z‖ < ρ →
    w j z = f (show Fib S t from (nodeChart S (br (j,true))).symm z))
  (right : ∀ (j : Fin d) (z : ℂ), ρ / 2 < ‖z‖ → ‖z‖ < ρ →
    w j (σ j / z) = f (show Fib S t from (nodeChart S (br (j,false))).symm z))


theorem reps (y : Q.Y) : y ∈ Q.f.target ∨ ∃ j, y ∈ (Q.h j).target := by
  have h : y ∈ Q.f.target ∪ (⋃ j, (Q.h j).target) := Q.cover.symm ▸ mem_univ y
  exact h.imp_right mem_iUnion.mp

open Classical in
def glue (y : Q.Y) : T :=
  if h : y ∈ Q.f.target then f (Q.f.symm y) else
    let j := ((reps Q y).resolve_left h).choose
    w j.val ((Q.h j).symm y)

theorem glue_f {x : Fib S t} (hx : x ∈ Q.f.source) : glue Q f w (Q.f x) = f x := by
  rw [glue,dif_pos (Q.f.map_source hx),Q.f.left_inv hx]

variable (j : {i : Fin d // σ i ≠ 0})
theorem glue_middle {z : ℂ} (hz : z ∈ (Q.h j).source)
    (hy : Q.h j z ∉ Q.f.target) :
    glue Q f w (Q.h j z) = w j.val z := by
  let k := ((reps Q (Q.h j z)).resolve_left hy).choose
  have hk : Q.h j z ∈ (Q.h k).target := ((reps Q (Q.h j z)).resolve_left hy).choose_spec
  have he : k = j := by
    by_contra h
    exact disjoint_left.mp (Q.h_disj h) hk ((Q.h j).map_source hz)
  rw [glue,dif_neg hy]
  change w k.val ((Q.h k).symm (Q.h j z)) = _
  rw [he,(Q.h j).left_inv hz]

include H left right in
theorem glue_h {z : ℂ} (hz : z ∈ (Q.h j).source) :
    glue Q f w (Q.h j z) = w j.val z := by
  have hz' := hz
  rw [Q.h_source] at hz'
  obtain ⟨hz₁,hz₂⟩ := hz'
  obtain ⟨h0,hflip⟩ := Nrm.flip_lt H j hz₁
  by_cases hz₃ : ρ / 2 < ‖z‖
  · rw [Q.h_true j z hz₃ hz₂,glue_f Q f w (Q.outer_true H j hz₃ hz₂ true),left _ _ hz₃ hz₂]
  by_cases hz₄ : ρ / 2 < ‖σ j.val / z‖
  · have he : σ j.val / (σ j.val / z) = z := by
      have hj := j.property
      field_simp
    have hh := Q.h_false j _ hz₄ hflip
    have hh' := right j.val _ hz₄ hflip
    rw [he] at hh hh'
    rw [hh,glue_f Q f w (Q.outer_true H j hz₄ hflip false),hh']
  exact glue_middle Q f w j hz (Q.middle j z hz₁ (le_of_not_gt hz₃) (le_of_not_gt hz₄))

end Sew

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

