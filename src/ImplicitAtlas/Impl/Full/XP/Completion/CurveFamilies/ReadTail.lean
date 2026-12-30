import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerMoving
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Encode

/-! Read off the position of the varying last marking near an old section. -/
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


theorem read_position :
    ∃ f : F.T → S.Base hg, ContinuousAt f (F.F.mark i a) ∧
      ∀ᶠ x in 𝓝 (F.F.mark i a),
        (F.realise (S.basePt hg (f x)) (S.position hg (f x))).val = x := by
  obtain ⟨D,f,ho,hz,hc,_,he⟩ := Move.encode F hg S.V S.U F.F.proj
    (fun x _ => x) (F.F.mark i a) (fun _ => S.φ)
    F.F.proj_continuous (fun _ => continuous_id) (fun _ _ => rfl)
    (fun _ => by rw [F.F.mark_section];exact S.center.1)
    (by rw [F.F.mark_section];exact S.ha) S.hz
  refine ⟨f,hc.continuousAt (ho.mem_nhds hz),?_⟩
  filter_upwards [ho.mem_nhds hz] with x hx
  rw [← S.drop_old,S.position_val,S.moving_drop]
  have hb : S.basePt hg (f x) = F.F.proj x := (he x hx).1
  have h := (he x hx).2 0
  rw [F.F.mark_section] at h
  rw [hb]
  exact h

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail

