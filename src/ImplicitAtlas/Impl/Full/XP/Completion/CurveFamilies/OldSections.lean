import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailFrame

/-! Before resolution, exactly two of the sections can meet. -/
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

def old (j : Fin n) : S.Base hg → S.Old hg :=
  Move.lift F hg S.V S.U (fun b => F.F.mark j (S.basePt hg b))
    (fun _ => F.F.mark_section _ _)

theorem old_hol (j : Fin n) : ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω
    (S.old hg j) :=
  Move.lift_hol F hg S.V S.U _ _ ((F.sections j).comp (loc_hol F hg S.V S.U))

theorem old_proj (j : Fin n) (b : S.Base hg) : S.project hg (S.old hg j b) = b :=
  Move.lift_proj F hg S.V S.U _ _ b

theorem old_drop (j : Fin n) (b : S.Base hg) : S.drop hg (S.old hg j b) = F.F.mark j (S.basePt hg b) :=
  rfl

theorem old_in (b : S.Base hg) : S.old hg i b ∈ (S.window hg).D :=
  S.section_in _ (S.base_mem hg b)

theorem old_zero (b : S.Base hg) : (S.window hg).z (S.old hg i b) = 0 := by
  apply (S.center.2 _ (S.section_in _ (S.base_mem hg b))).mpr
  rw [F.F.mark_section]

theorem off (j : Fin n) (hj : j ≠ i) (b : S.Base hg) :
    S.old hg j b ∉ (S.window hg).centre := by
  intro e
  have h : F.F.mark j (S.basePt hg b) = F.F.mark i (F.F.proj (F.F.mark j (S.basePt hg b))) :=
    (S.center.2 _ e.1).mp e.2.1
  rw [F.F.mark_section] at h
  exact hj (F.F.distinct _ h)

theorem ok_base (b : S.Base hg) : ok F a S.φ (S.basePt hg b) (S.value hg b) :=
  S.coords _ (S.base_mem hg b) _ (Pad.right (baseChange hg 1) S.U b).property

def moving : S.Base hg → S.Old hg :=
  Move.lift F hg S.V S.U (fun b => point F a S.φ (S.basePt hg b) (S.value hg b))
    (fun b => point_proj F S.center.1 (S.ok_base hg b))

theorem moving_hol : ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω
    (S.moving hg) :=
  Move.lift_hol F hg S.V S.U _ _
    (Move.moving_hol F hg S.V S.U S.center.1 0 (S.ok_base hg))

theorem moving_proj (b : S.Base hg) : S.project hg (S.moving hg b) = b :=
  Move.lift_proj F hg S.V S.U _ _ b

theorem moving_drop (b : S.Base hg) : S.drop hg (S.moving hg b) =
    point F a S.φ (S.basePt hg b) (S.value hg b) := rfl

theorem moving_in (b : S.Base hg) : S.moving hg b ∈ (S.window hg).D :=
  S.φ.map_target (S.ok_base hg b).2

theorem moving_value (b : S.Base hg) : (S.window hg).z (S.moving hg b) = S.value hg b :=
  congrArg Prod.snd (S.φ.right_inv (S.ok_base hg b).2)

theorem moving_avoid (b : S.Base hg) {j : Fin n} (h : S.moving hg b = S.old hg j b) : i = j :=
  S.avoid _ (S.base_mem hg b) _ (Pad.right (baseChange hg 1) S.U b).property j
    (congrArg (S.drop hg) h)

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
