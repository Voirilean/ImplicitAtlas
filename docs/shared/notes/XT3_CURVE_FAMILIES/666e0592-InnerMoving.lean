import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerPoint

/-! The moving section determines an ordinary smooth point on every original fibre.
At parameter zero that point is the old mark. -/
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

def position (b : S.Base hg) :=
  (S.former hg b).symm ⟨S.moving hg b,S.moving_proj hg b⟩

theorem position_val (b : S.Base hg) : S.atOld hg b (S.position hg b) = S.moving hg b :=
  congrArg Subtype.val ((S.former hg b).apply_symm_apply _)

theorem position_zero (b : S.Base hg) (hb : S.value hg b = 0) :
    S.position hg b = (S.original hg b).val.mark i :=
  S.atOld_inj hg b ((S.position_val hg b).trans
    ((S.coincide hg b hb).trans (S.atOld_mark hg b i).symm))

theorem position_unmarked (b : S.Base hg) (hb : S.value hg b ≠ 0) :
    S.position hg b ∉ range (S.original hg b).val.mark := by
  rintro ⟨j,hj⟩
  have h : S.moving hg b = S.old hg j b := by
    rw [← S.position_val,← hj,S.atOld_mark]
  have he := S.moving_avoid hg b h
  subst j
  exact hb ((S.moving_value hg b).symm.trans ((congrArg (S.window hg).z h).trans (S.old_zero hg b)))

theorem old_descent (b : S.Base hg) (z : (S.original hg b).val.curve.N) :
    S.atOld hg b ((S.original hg b).val.curve.ν z) =
      (((S.outer_geom hg).norm b).ν (F.norm (S.basePt hg b) z)).val :=
  congrArg (fun q => (Pad.liftFibre (res F S.V) hg S.U (S.old hg) (S.old_hol hg)
    (S.old_proj hg) (S.injective_old hg) b q).val)
      ((res F S.V).descent (oldBase (res F S.V) hg S.U b) z)

theorem old_regular (b : S.Base hg) (x : (S.original hg b).val.curve.C) :
    S.atOld hg b x ∈ S.regular hg ↔ x ∉ (S.original hg b).val.curve.nodes := by
  let N := (S.outer_geom hg).norm b
  let X := S.original hg b
  let e := F.norm (S.basePt hg b)
  constructor
  · rintro hr ⟨z,w,hne,hz,hw⟩
    apply hne
    apply e.injective
    apply N.unique_lift
    · change (N.ν (e z)).val ∈ S.regular hg
      rw [show (N.ν (e z)).val = _ from (S.old_descent hg b z).symm,hz]
      exact hr
    exact Subtype.ext ((S.old_descent hg b z).symm.trans
      ((congrArg (S.atOld hg b) (hz.trans hw.symm)).trans (S.old_descent hg b w)))
  intro hn
  by_contra h
  obtain ⟨z,w,hne,hzw⟩ := N.two_lifts (S.former hg b x) h
  have hu (q : N.surface.carrier) (hq : N.ν q = S.former hg b x) :
      X.val.curve.ν (e.symm q) = x := by
    apply S.atOld_inj hg b
    refine (S.old_descent hg b _).trans ?_
    change (N.ν (e (e.symm q))).val = (S.former hg b x).val
    rw [e.apply_symm_apply,hq]
  exact hn ⟨e.symm z,e.symm w,e.symm.injective.ne hne,
    hu z ((hzw z).mpr (.inl rfl)),hu w ((hzw w).mpr (.inr rfl))⟩

theorem position_smooth (b : S.Base hg) : S.position hg b ∉ (S.original hg b).val.curve.nodes := by
  apply (S.old_regular hg b _).mp
  rw [S.position_val]
  exact Pad.section_regular (S.outer hg) (S.proj_hol hg) _ (S.moving_hol hg) (S.moving_proj hg) b

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
