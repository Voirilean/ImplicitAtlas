import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRegularOuter
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSewHol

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

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (hf : cap_record C f g (exterior (centres C) C.ρ (backdrop C b i) p) a)
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hr' : C.ρ < 1)

def neck_map (a : Site C → Fin d → ℂ → M) (j : Fin R.δ) :=
  tip C D a (nodeIndex C D (β j) true)

def glue_map (z : R.B) (a : Site C → Fin d → ℂ → M)
    (L : A.val.curve.N → M) (x : (R.Q z).Y) : M :=
  Bridge.Sew.glue (R.Q z) (fun y => L y) (neck_map C R β a) x

omit [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M] in
theorem restore_body {x : Fib R.S (R.t z)} (hx : x ∈ (R.Q z).f.source) :
    glue_map C R β z a L ((R.Q z).f x) = L x :=
  Bridge.Sew.glue_f (R.Q z) _ _ hx

include h hr' in
theorem new_neck_cap (j : Fin R.δ) (v : Bool) {w : ℂ} (hw : ‖w‖ < R.ρ) :
    w ∈ (g (nodeIndex C D (β j) v)).source := by
  rw [h.2.2.1]
  apply mem_ball_zero_iff.mpr
  exact small_power hr' (hw.trans (h.2.1.trans (half_lt_self C.H.pos))) (speed_ge C D _)

omit [T2Space M] in
include h ha hs hl' hr' in
theorem restore_neck (j : {e : Fin R.δ // R.σ z e ≠ 0}) {w : ℂ}
    (hw : w ∈ ((R.Q z).h j).source) :
    glue_map C R β z a L ((R.Q z).h j w) = neck_map C R β a j.val w := by
  refine Bridge.Sew.glue_h R.H (R.Q z) (fun y => L y) (neck_map C R β a) ?_ ?_ j hw
  · intro k y _ hy
    exact ((congrArg L (end_coord C R g β α h k true y)).trans
      (hl' _ y (new_neck_cap C R g β α h hr' k true hy))).symm
  intro k y _ hy
  have he := ((congrArg L (end_coord C R g β α h k false y)).trans
    (hl' _ y (new_neck_cap C R g β α h hr' k false hy))).symm
  rw [ha.2]
  exact ((hs.2.2.1 (β k).1).2.1 (β k).2.val y).symm.trans he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
