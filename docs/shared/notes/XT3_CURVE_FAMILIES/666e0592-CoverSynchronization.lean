import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCoordinates

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

include h in
theorem end_coord (j : Fin R.δ) (v : Bool) (w : ℂ) :
    (nodeChart R.S (R.br (j,v))).symm w = g (nodeIndex C D (β j) v) w := by
  obtain ⟨_,_,hs,hg,_,hb,_⟩ := h
  rw [nodeChart_symm,hb,cap_origin C g hs hg,hg,add_zero]
  rfl

include h in
theorem shift_coord (i : Shift C d) (w : ℂ) :
    (R.S.uc (α.symm (.inl i))).symm w = g (schifferIndex C D i) w := by
  obtain ⟨_,_,hs,hg,_,_,hp,_⟩ := h
  rw [uc_symm_apply,hp,cap_origin C g hs hg,hg,add_zero]
  rfl

include ha in
theorem shift_param (i : Shift C d) :
    (R.t z).val (α.symm (.inl i)) = (C.t b).val i.1 := by
  rw [ha.1,shifted,α.apply_symm_apply]
  rfl

include ha in
theorem power_param (hroot : roots C (D := D) b t) (j : Fin R.δ) :
    R.σ z j ^ degreeAt (D (.inl (β j).1)).1 (β j).2.val = C.σ b (β j).1 := by
  rw [ha.2]
  exact hroot _ _

include ha in
theorem open_node (hroot : roots C (D := D) b t)
    (hn : ∀ i, C.σ b i ≠ 0) (j : Fin R.δ) : R.σ z j ≠ 0 := by
  intro h0
  have he := power_param C R β α ha hroot j
  rw [h0,zero_pow (degreeAt_pos _ _).ne'] at he
  exact hn _ he.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
