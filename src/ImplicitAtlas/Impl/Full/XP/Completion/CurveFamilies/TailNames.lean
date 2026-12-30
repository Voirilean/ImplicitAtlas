import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OldSections

/-! The old and new marks lift to slopes zero and one. -/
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

theorem at_zero (b : S.Base hg) : (S.window hg).record (S.old hg i b) (OnePoint.some 0) := by
  rw [(S.window hg).at_centre (S.old_in hg b) (S.old_zero hg b)]
  exact (zero_mul _).symm

theorem at_one (b : S.Base hg) : (S.window hg).record (S.moving hg b) (OnePoint.some 1) := by
  have hc : (S.window hg).c (S.moving hg b) = 1 :=
    S.moving_one _ (S.base_mem hg b) _ (Pad.right (baseChange hg 1) S.U b).property
  rw [(S.window hg).near_centre (S.moving_in hg b) hc, S.moving_value hg b]
  change S.value hg b = 1 * S.value hg (S.project hg (S.moving hg b))
  rw [one_mul, S.moving_proj]

def first (b : S.Base hg) : S.Total hg :=
  ⟨(S.old hg i b,OnePoint.some 0), S.at_zero hg b⟩

def last (b : S.Base hg) : S.Total hg :=
  ⟨(S.moving hg b,OnePoint.some 1), S.at_one hg b⟩

theorem first_hol : ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω (S.first hg) :=
  fun b => (S.frame hg).hol ⟨S.old_hol hg i b,fun _ => contMDiffAt_const⟩

theorem last_hol : ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω (S.last hg) :=
  fun b => (S.frame hg).hol ⟨S.moving_hol hg b,fun _ => contMDiffAt_const⟩

theorem distinct (b : S.Base hg) : S.first hg b ≠ S.last hg b :=
  fun e => zero_ne_one (OnePoint.coe_injective (congrArg (S.line hg) e))

def prior (j : Fin n) (b : S.Base hg) : S.Total hg :=
  if j = i then S.first hg b else (S.window hg).lift (S.old hg j b)

theorem prior_hol (j : Fin n) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω (S.prior hg j) := by
  by_cases hj : j = i
  · have h : S.prior hg j = S.first hg := funext fun b => if_pos hj
    rw [h]
    exact S.first_hol hg
  intro b
  have hc := ((S.frame hg).hol_lift (S.off hg j hj b)).comp b (S.old_hol hg j b)
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => if_neg hj)

theorem prior_down (j : Fin n) (b : S.Base hg) : S.down hg (S.prior hg j b) = S.old hg j b := by
  unfold prior
  split_ifs with hj
  · subst j
    rfl
  exact (S.window hg).down_lift _

theorem prior_ne_last (j : Fin n) (b : S.Base hg) : S.prior hg j b ≠ S.last hg b := by
  intro e
  have h : S.moving hg b = S.old hg j b :=
    (congrArg (S.down hg) e.symm).trans (S.prior_down hg j b)
  have hi := S.moving_avoid hg b h
  subst j
  exact S.distinct hg b (by simpa only [prior,if_true] using e)

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
