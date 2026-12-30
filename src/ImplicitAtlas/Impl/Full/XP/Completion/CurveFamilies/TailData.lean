import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerRegular
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ImmersedFamily

/-! Assemble both kinds of fibres into a single analytic family with the required stabilization. -/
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

open Immerse

def point : PointedClasses g n :=
  Quotient.mk _ (⟨S.original hg b,S.position hg b⟩ : UniversalCurve (markedRelation g n))

theorem realized :
    ∃ (C : StableMarked g (n+1)) (r : C.val.curve.C ≃ₜ ↥((S.family hg).fibre b)),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (into (S.family hg) b C.val.curve r) ∧
      inj (TotalModel g (n+1)) (into (S.family hg) b C.val.curve r) ∧
      (∀ x, (r x).val ∈ S.smooth hg ↔ x ∉ C.val.curve.nodes) ∧
      (∀ j, (r (C.val.mark j)).val = S.mark hg j b) ∧
      forgetLast hg (DMcoarsePoint _ C) = S.point hg b := by
  by_cases hb : S.value hg b = 0
  · have h := S.inner_immersion hg b hb
    exact ⟨(S.attach hg b).object hg,S.innerHomeo hg b hb,h.1,h.2,S.inner_regular hg b hb,
      S.inner_mark hg b hb,S.inner_forget hg b hb⟩
  exact ⟨S.ordinaryObj hg b hb,S.outerHomeo hg b hb,S.outerMap_hol hg b hb,
    S.outerMap_inj hg b hb,S.outer_regular hg b hb,S.outer_mark hg b hb,S.outer_forget hg b hb⟩

theorem analytic_model :
    ∃ (Q : CurveFamilyData g (n+1)) (f : S.Base hg → Q.B), Continuous f ∧
      ∀ y, forgetLast hg (DMcoarsePoint _ (Q.obj (f y))) = S.point hg y := by
  choose C r h hi hr hm hf using S.realized hg
  haveI := (S.outer_geom hg).base_hausdorff
  haveI := (S.outer_geom hg).total_hausdorff
  let Q := Immerse.assembled (S.family hg) (S.hol hg) (S.mark_hol hg)
    (S.open_smooth hg) (S.nodes hg) C r h hi hr hm (S.proper hg)
  exact ⟨Q,id,continuous_id,hf⟩

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail

