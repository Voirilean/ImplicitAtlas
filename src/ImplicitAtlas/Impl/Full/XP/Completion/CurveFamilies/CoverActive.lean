import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSynchronization
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExit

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
theorem inside_shift (i : Shift C d) {x : A.val.curve.N}
    (hx : x ∈ R.S.K (α.symm (.inl i))) :
    ∃ w : ℂ, ‖w‖ ≤ C.ρ/2 ∧ g (schifferIndex C D i) w = x := by
  have hh := R.S.mem_K_iff.mp hx
  refine ⟨R.S.uc (α.symm (.inl i)) x,?_,?_⟩
  · rw [← h.1]
    exact hh.2
  rw [← shift_coord C R g β α h]
  exact (R.S.uc _).left_inv hh.1

include h ha in
theorem exit_unshifted {x : A.val.curve.N}
    (hh : ∀ i w, ‖w‖ ≤ C.ρ/2 → g (schifferIndex C D i) w ≠ x) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) x := by
  apply exit_fibre
  intro j hj
  obtain ⟨k,rfl⟩ := α.symm.surjective j
  cases k with
  | inl i =>
    obtain ⟨w,hw,he⟩ := inside_shift C R g β α h i hj
    exact False.elim (hh i w hw he)
  | inr i =>
    rw [ha.1,shifted,α.apply_symm_apply]
    rfl

include h ha in
theorem exit_nonshift {k : LiftedSite C D} {w : ℂ}
    (hk : ∀ i, schifferIndex C D i ≠ k) (hw : w ∈ (g k).source) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) (g k w) := by
  obtain ⟨_,_,hs,_,hd,_⟩ := And.intro h.1 h.2
  apply exit_unshifted C R g β α h ha
  intro i v hv he
  have hs' : v ∈ (g (schifferIndex C D i)).source := by
    rw [hs,shift_degree]
    change v^1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
    rw [pow_one,mem_ball_zero_iff]
    linarith [C.H.pos]
  exact disjoint_left.mp (hd (hk i)) ((g _).map_source hs')
    (he.symm ▸ (g _).map_source hw)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
