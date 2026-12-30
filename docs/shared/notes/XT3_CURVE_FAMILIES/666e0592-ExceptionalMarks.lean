import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ExceptionalFibre
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

/-! Marks and contraction agree with those of the explicit exceptional fibre. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} {F : CurveFamilyData g n}
variable {a : F.B} {i : Fin n}
namespace Tube
variable (S : Tube F a i) (hg : stableRange g n)
open Attach Attach.Joint
variable (b : S.Base hg)

variable (hb : S.value hg b = 0)

theorem inner_prior (j : Fin n) : S.innerMap hg b hb ((S.attach hg b).marks j.castSucc) =
    S.prior hg j b := by
  have h : S.down hg (S.innerMap hg b hb ((S.attach hg b).marks j.castSucc)) = S.old hg j b :=
    (congrArg (S.atOld hg b) ((S.attach hg b).proj_marks j)).trans (S.atOld_mark hg b j)
  by_cases hj : j = i
  · subst j
    rw [prior,if_pos rfl]
    exact S.total_ext hg h (sphere_first (S.original hg b) i)
  exact (S.window hg).unique (S.off hg j hj b) h (S.prior_down hg j b)

theorem inner_last : S.innerMap hg b hb ((S.attach hg b).marks (Fin.last n)) = S.last hg b := by
  rw [(S.attach hg b).marks_last]
  exact S.total_ext hg ((S.atOld_mark hg b i).trans (S.coincide hg b hb).symm) rfl

theorem inner_mark (j : Fin (n+1)) :
    (S.innerHomeo hg b hb (((S.attach hg b).object hg).val.mark j)).val = S.mark hg j b := by
  induction j using Fin.lastCases with
  | last => rw [S.mark_last]; exact S.inner_last hg b hb
  | cast j => rw [S.mark_cast]; exact S.inner_prior hg b hb j

include hb in
theorem inner_forget :
    forgetLast hg (DMcoarsePoint _ ((S.attach hg b).object hg)) =
      Quotient.mk _ (⟨S.original hg b,S.position hg b⟩ : UniversalCurve (markedRelation g n)) := by
  rw [forgetLast_apply hg _ ((S.attach hg b).stabilization hg),S.position_zero hg b hb]
  have h : (S.attach hg b).proj ((S.attach hg b).marks (Fin.last n)) =
      (S.original hg b).val.mark i := by
    rw [(S.attach hg b).marks_last]
    rfl
  exact congrArg (fun t => (Quotient.mk _
    (⟨S.original hg b,t⟩ : UniversalCurve (markedRelation g n)) : PointedClasses g n)) h

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
