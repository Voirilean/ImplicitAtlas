import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerMoving
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

/-! Nonzero parameter gives the original fibre with the new smooth point added.
The stabilization is the identity, as in DM.UniversalProjection.Surjectivity.SmoothPoint. -/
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

open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
variable (b : S.Base hg) (hb : S.value hg b ≠ 0)

def ordinaryObj : StableMarked g (n+1) :=
  ⟨addMark (S.original hg b) (S.position hg b) (S.position_smooth hg b)
    (S.position_unmarked hg b hb),stable_addMark _ _ _ _⟩

include hb in
theorem away {x : S.Old hg} (hx : S.project hg x = b) : x ∉ (S.window hg).centre :=
  fun h => hb (((S.centre_iff hg b hx).mp h).1)

def outerHomeo : (S.original hg b).val.curve.C ≃ₜ ↥((S.family hg).fibre b) where
  toFun x := ⟨(S.exterior hg).symm (S.atOld hg b x),by
    change S.project hg ((S.window hg).down ((S.window hg).lift (S.atOld hg b x))) = b
    rw [(S.window hg).down_lift,S.atOld_proj]⟩
  invFun p := (S.former hg b).symm ⟨S.down hg p.val,p.property⟩
  left_inv x := by
    apply (S.former hg b).injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext ((S.window hg).down_lift _)
  right_inv p := by
    apply Subtype.ext
    change (S.exterior hg).symm
      ((S.former hg b ((S.former hg b).symm ⟨S.down hg p.val,p.property⟩)).val) = p.val
    rw [Homeomorph.apply_symm_apply]
    exact (S.exterior hg).left_inv (S.away hg b hb p.property)
  continuous_toFun := by
    have h : Continuous ((S.exterior hg).symm ∘ S.atOld hg b) := continuous_iff_continuousAt.mpr
      (fun x => ((S.inverse_hol hg (S.away hg b hb (S.atOld_proj hg b x))).continuousAt).comp
        (S.atOld_cont hg b).continuousAt)
    exact h.subtype_mk _
  continuous_invFun := (S.former hg b).symm.continuous.comp
    (((S.down_hol hg).continuous.comp continuous_subtype_val).subtype_mk _)

theorem outer_down (x : (S.original hg b).val.curve.C) :
    S.down hg (S.outerHomeo hg b hb x).val = S.atOld hg b x :=
  (S.window hg).down_lift _

theorem outer_mark (j : Fin (n+1)) :
    (S.outerHomeo hg b hb ((S.ordinaryObj hg b hb).val.mark j)).val = S.mark hg j b := by
  apply (S.window hg).unique (S.away hg b hb (S.atOld_proj hg b _)) (S.outer_down hg b hb _)
  change S.down hg (S.mark hg j b) = S.atOld hg b (Fin.snoc
    (α := fun _ => (S.original hg b).val.curve.C) (S.original hg b).val.mark (S.position hg b) j)
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last,S.mark_last,S.position_val];rfl
  | cast j => rw [Fin.snoc_castSucc,S.mark_cast,S.prior_down,S.atOld_mark]

theorem outer_forget : forgetLast hg (DMcoarsePoint _ (S.ordinaryObj hg b hb)) =
    Quotient.mk _ (⟨S.original hg b,S.position hg b⟩ : UniversalCurve (markedRelation g n)) := by
  let Γ := S.original hg b
  let x := S.position hg b
  let C := S.ordinaryObj hg b hb
  let e : MarkedCurve.Iso (dropAux (n := n) (r := 1) C.val) Γ.val :=
    { lift := Diffeomorph.refl 𝓘(ℂ,ℂ) Γ.val.curve.N ω
      hom := Equiv.refl Γ.val.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun j => by
        change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x j.castSucc = Γ.val.mark j
        rw [Fin.snoc_castSucc] }
  let s : Stabilization (n := n) (r := 1) C.val :=
    ⟨hg,Γ,⇑(Equiv.refl Γ.val.curve.C),Contraction.iso e⟩
  rw [forgetLast_apply hg _ s]
  have hlast : (C.val.mark (Fin.last n) : Γ.val.curve.C) = x := by
    change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x (Fin.last n) = x
    rw [Fin.snoc_last]
  exact congrArg (fun y => (Quotient.mk _
    (⟨Γ,y⟩ : UniversalCurve (markedRelation g n)) : PointedClasses g n)) hlast

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
