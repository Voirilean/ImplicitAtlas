import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailSphere
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerMoving

/-! The central fibre is the rational tail, including its attaching point. -/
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

abbrev attach := Joint.tail (S.original hg b) i

variable (hb : S.value hg b = 0)

include hb in
theorem inner_record (p : (S.attach hg b).Glued) :
    (S.window hg).record (S.atOld hg b ((S.attach hg b).proj p)) (sphere (S.original hg b) i p) := by
  have hw : (S.window hg).w (S.atOld hg b ((S.attach hg b).proj p)) = 0 :=
    (congrArg (S.value hg) (S.atOld_proj hg b _)).trans hb
  rcases covered (S.original hg b) i p with h|h
  · change (S.attach hg b).proj p = (S.original hg b).val.mark i at h
    rw [h,S.atOld_mark] at hw ⊢
    rw [(S.window hg).at_centre (S.old_in hg b) (S.old_zero hg b),hw]
    exact inc_zero _
  rw [h]
  by_cases hd : S.atOld hg b ((S.attach hg b).proj p) ∈ (S.window hg).D
  · rw [(S.window hg).in_D hd,hw,mul_zero]
    rfl
  exact ((S.window hg).not_D hd _).mpr rfl

def innerMap (p : (S.attach hg b).Glued) : S.Total hg :=
  ⟨(S.atOld hg b ((S.attach hg b).proj p), sphere (S.original hg b) i p), S.inner_record hg b hb p⟩

theorem inner_proj (p : (S.attach hg b).Glued) : S.proj hg (S.innerMap hg b hb p) = b :=
  S.atOld_proj hg b _

theorem inner_cont : Continuous (S.innerMap hg b hb) :=
  (((S.atOld_cont hg b).comp (S.attach hg b).proj_continuous).prod_mk
    (sphere_continuous (S.original hg b) i)).subtype_mk _

theorem inner_inj : Function.Injective (S.innerMap hg b hb) :=
  fun _ _ e => sphere_ext (S.original hg b) i (S.atOld_inj hg b (congrArg (S.down hg) e))
    (congrArg (S.line hg) e)

theorem inner_onto (p : S.Total hg) (hp : S.proj hg p = b) :
    ∃ x, S.innerMap hg b hb x = p := by
  by_cases he : S.down hg p ∈ (S.window hg).centre
  · have h := ((S.centre_iff hg b (p := S.down hg p) hp).mp he).2
    exact ⟨(S.attach hg b).pt (Sum.inr (S.line hg p)),S.total_ext hg
      ((S.atOld_mark hg b i).trans h.symm) rfl⟩
  obtain ⟨x,hx⟩ := (S.former hg b).surjective ⟨S.down hg p,hp⟩
  obtain ⟨u,hu⟩ := (S.attach hg b).proj_surjective x
  refine ⟨u,(S.window hg).unique he ?_ rfl⟩
  exact (congrArg (S.atOld hg b) hu).trans (congrArg Subtype.val hx)

def innerHomeo : (S.attach hg b).Glued ≃ₜ ↥((S.family hg).fibre b) := by
  let f : (S.attach hg b).Glued → ↥((S.family hg).fibre b) :=
    fun x => ⟨S.innerMap hg b hb x,S.inner_proj hg b hb x⟩
  have hf : Continuous f := (S.inner_cont hg b hb).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => S.inner_inj hg b hb (congrArg Subtype.val e)
  have ho : Function.Surjective f := by
    rintro ⟨p,hp⟩
    obtain ⟨x,h⟩ := S.inner_onto hg b hb p hp
    exact ⟨x,Subtype.ext h⟩
  haveI := (S.outer_geom hg).total_hausdorff
  let e := Equiv.ofBijective f ⟨hi,ho⟩
  refine ⟨e,hf,(hf.isClosedMap.isQuotientMap hf ho).continuous_iff.mpr ?_⟩
  change Continuous (e.symm ∘ f)
  rw [show e.symm ∘ f = id from funext fun y => e.symm_apply_apply y]
  exact continuous_id

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
