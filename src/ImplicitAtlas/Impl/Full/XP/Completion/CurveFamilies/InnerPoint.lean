import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailNodes

/-! An old fibre is unchanged by the passive parameter. Locate the centre within it. -/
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

abbrev original (b : S.Base hg) := F.obj (S.basePt hg b)

def former (b : S.Base hg) : (S.original hg b).val.curve.C ≃ₜ ↥((S.outer hg).fibre b) :=
  ((res F S.V).realise (oldBase (res F S.V) hg S.U b)).trans
    (Pad.liftFibre (res F S.V) hg S.U (S.old hg) (S.old_hol hg) (S.old_proj hg) (S.injective_old hg) b)

def atOld (b : S.Base hg) (x : (S.original hg b).val.curve.C) : S.Old hg := (S.former hg b x).val

theorem atOld_cont (b : S.Base hg) : Continuous (S.atOld hg b) :=
  continuous_subtype_val.comp (S.former hg b).continuous

theorem atOld_inj (b : S.Base hg) : Function.Injective (S.atOld hg b) :=
  fun _ _ e => (S.former hg b).injective (Subtype.ext e)

theorem atOld_proj (b : S.Base hg) (x : (S.original hg b).val.curve.C) :
    S.project hg (S.atOld hg b x) = b := (S.former hg b x).property

theorem drop_old (b : S.Base hg) (x : (S.original hg b).val.curve.C) :
    S.drop hg (S.atOld hg b x) = (F.realise (S.basePt hg b) x).val := rfl

theorem old_ext {p q : S.Old hg} (he : S.project hg p = S.project hg q)
    (hd : S.drop hg p = S.drop hg q) : p = q := by
  have h := congrArg (fun b : S.Base hg => Pad.right (baseChange hg 1) S.U b) he
  exact Prod.ext (Subtype.ext hd) h

theorem atOld_mark (b : S.Base hg) (j : Fin n) :
    S.atOld hg b ((S.original hg b).val.mark j) = S.old hg j b :=
  S.old_ext hg ((S.atOld_proj hg _ _).trans (S.old_proj hg _ _).symm)
    (F.mark (S.basePt hg b) j)

theorem centre_iff (b : S.Base hg) {p : S.Old hg} (hp : S.project hg p = b) :
    p ∈ (S.window hg).centre ↔ S.value hg b = 0 ∧ p = S.old hg i b := by
  subst b
  constructor
  · intro h
    exact ⟨h.2.2,S.old_ext hg (S.old_proj hg _ _).symm ((S.center.2 _ h.1).mp h.2.1)⟩
  rintro ⟨hv,he⟩
  exact ⟨he.symm ▸ S.old_in hg _,(congrArg (S.window hg).z he).trans (S.old_zero hg _),hv⟩

theorem coincide (b : S.Base hg) (hb : S.value hg b = 0) :
    S.moving hg b = S.old hg i b :=
  S.old_ext hg ((S.moving_proj hg b).trans (S.old_proj hg i b).symm) (by
    have e := (S.center.2 _ (show S.drop hg (S.moving hg b) ∈ S.φ.source from S.moving_in hg b)).mp
      ((S.moving_value hg b).trans hb)
    have h : F.F.proj (S.drop hg (S.moving hg b)) = S.basePt hg b :=
      congrArg (S.basePt hg) (S.moving_proj hg b)
    rw [h] at e
    exact e)

theorem total_ext {p q : S.Total hg} (hd : S.down hg p = S.down hg q)
    (hl : S.line hg p = S.line hg q) : p = q :=
  Subtype.ext (Prod.ext hd hl)

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
