import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailNames

/-! A proper holomorphic projection with n+1 disjoint marked sections. -/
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

def mark : Fin (n+1) → S.Base hg → S.Total hg :=
  Fin.snoc (α := fun _ => S.Base hg → S.Total hg) (S.prior hg) (S.last hg)

theorem mark_cast (j : Fin n) : S.mark hg j.castSucc = S.prior hg j := by
  simp only [mark, Fin.snoc_castSucc]

theorem mark_last : S.mark hg (Fin.last n) = S.last hg := by
  simp only [mark, Fin.snoc_last]

theorem mark_hol (j : Fin (n+1)) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω (S.mark hg j) := by
  induction j using Fin.lastCases with
  | last => rw [S.mark_last]; exact S.last_hol hg
  | cast j => rw [S.mark_cast]; exact S.prior_hol hg j

theorem mark_proj (j : Fin (n+1)) (b : S.Base hg) : S.proj hg (S.mark hg j b) = b := by
  induction j using Fin.lastCases with
  | last => rw [S.mark_last]; exact S.moving_proj hg b
  | cast j => rw [S.mark_cast,proj,S.prior_down,S.old_proj]

theorem mark_inj (b : S.Base hg) : Function.Injective (fun j => S.mark hg j b) := by
  intro j k h
  change S.mark hg j b = S.mark hg k b at h
  induction j using Fin.lastCases with
  | last =>
    induction k using Fin.lastCases with
    | last => rfl
    | cast k =>
      rw [S.mark_last,S.mark_cast] at h
      exact absurd h.symm (S.prior_ne_last hg k b)
  | cast j =>
    induction k using Fin.lastCases with
    | last =>
      rw [S.mark_last,S.mark_cast] at h
      exact absurd h (S.prior_ne_last hg j b)
    | cast k =>
      rw [S.mark_cast,S.mark_cast] at h
      have e := congrArg (S.down hg) h
      rw [S.prior_down,S.prior_down] at e
      exact congrArg Fin.castSucc (F.F.distinct (S.basePt hg b) (congrArg (S.drop hg) e))

def family : AN.NodalCurveFamily (S.Base hg) (S.Total hg) (n+1) where
  proj := S.proj hg
  mark := S.mark hg
  mark_section := S.mark_proj hg
  distinct := S.mark_inj hg
  proj_continuous := (S.hol hg).continuous
  mark_continuous j := (S.mark_hol hg j).continuous

abbrev smooth := (S.family hg).smoothLocus
  𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1))

theorem marks_smooth (j : Fin (n+1)) (b : S.Base hg) : S.mark hg j b ∈ S.smooth hg :=
  Pad.section_regular (S.family hg) (S.hol hg) _ (S.mark_hol hg j) (S.mark_proj hg j) b

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
