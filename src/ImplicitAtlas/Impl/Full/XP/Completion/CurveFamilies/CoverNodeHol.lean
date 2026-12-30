import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverNonshift
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverValid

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

include h ha in
theorem end_in_neck {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hr' : C.ρ < 1) (j : Fin R.δ) (v : Bool)
    {w : ℂ} (hw : w ∈ (g (nodeIndex C D (β j) v)).source)
    (hx : g (nodeIndex C D (β j) v) w ∈ (R.Q z).f.source) :
    w ∈ neckDomain (C.σ b (β j).1) C.ρ
      (degreeAt (D (.inl (β j).1)).1 (β j).2.val) := by
  have ht : roots C (D := D) b t := fun e => (hs.2.2.1 e).1
  have hne := open_node C R β α ha ht (punctured C b i)
  have he : R.ρ/2 < ‖w‖ := by
    by_contra! hle
    rw [(R.Q z).f_source] at hx
    apply hx
    refine mem_iUnion.mpr ⟨(⟨j,hne j⟩,v),w,mem_closedBall_zero_iff.mpr hle,?_⟩
    exact end_coord C R g β α h j v w
  rw [h.2.2.1] at hw
  exact valid_end hr' R.H.pos (h.2.1.trans (half_lt_self C.H.pos))
    (degreeAt_pos _ _) (power_param C R β α ha ht j) (R.hσ z j) he
    (mem_ball_zero_iff.mp hw)

include h ha hf hl' in
theorem regular_node {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hr' : C.ρ < 1) (j : Fin R.δ) (v : Bool)
    {w : ℂ} (hw : w ∈ (g (nodeIndex C D (β j) v)).source)
    (hx : g (nodeIndex C D (β j) v) w ∈ (R.Q z).f.source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (nodeIndex C D (β j) v) w) := by
  apply regular_nonshift C R g β α h ha hf hl' (k := nodeIndex C D (β j) v)
    (fun _ hn => Sum.inl_ne_inr (congrArg Sigma.fst hn)) hw
  have hm := end_in_neck C R g β α h ha i hs hr' j v hw hx
  have hn := hs.2.2.1 (β j).1
  exact ⟨hn.2.2.2.2.1 _ v _ hm,_,(rootDomain_open (ringDomain_open _ _)).mem_nhds hm,
    hn.2.2.1 _ v⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
