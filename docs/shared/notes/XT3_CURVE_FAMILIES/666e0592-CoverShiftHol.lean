import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverMatchedPane
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExteriorHol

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

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha hl' in
theorem regular_shift [T2Space M]
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (k : Shift C d) {w : ℂ} (hw : ‖w‖ ≤ C.ρ/2) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (schifferIndex C D k) w) := by
  let j := α.symm (.inl k)
  have ht : ‖w‖ < R.S.ρ := by rw [h.1];linarith [C.H.pos]
  have hu := uc_target R.S j ht
  have hx : g (schifferIndex C D k) w ∈ R.S.D j := by
    rw [← shift_coord C R g β α h]
    exact ⟨(R.S.uc j).map_target hu,by rw [(R.S.uc j).right_inv hu]; exact ht⟩
  have hh := hs.1 k.1
  have hv := Finset.mem_univ k.2
  have hcap : cap (degreeAt (1 : Equiv.Perm (Fin d)) k.2) (2*C.ρ) =
      Metric.ball 0 (2*C.ρ) := by
    ext x
    change x ^ degreeAt (1 : Equiv.Perm (Fin d)) k.2 ∈ Metric.ball (0 : ℂ) (2*C.ρ) ↔ _
    rw [degree_one,pow_one]
  refine on_matched_pane (L := L) (u := a (.inl k.1) k.2)
    C b i R.S (R.t z) hb he k.1 j h.1 (shift_param C R β α ha k) hx hp hfin ?_ ?_ ?_ ?_
  · rw [← hcap]
    exact hh.1 _ hv
  · rw [← hcap]
    exact hh.2.2.1 _ hv
  · intro y hy
    have hn := hh.2.1 _ hv y (hcap.symm ▸ hy)
    rwa [degree_one,pow_one] at hn
  intro y hy
  have hc : R.S.uc j y ∈ (g (schifferIndex C D k)).source := by
    rw [h.2.2.1,shift_degree]
    change R.S.uc j y ^ 1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
    rw [pow_one,mem_ball_zero_iff]
    exact hy.2.trans (by rw [h.1];linarith [C.H.pos])
  have hl₀ := hl' (schifferIndex C D k) (R.S.uc j y) hc
  rw [← shift_coord C R g β α h] at hl₀
  exact (congrArg L ((R.S.uc j).left_inv hy.1).symm).trans hl₀

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
