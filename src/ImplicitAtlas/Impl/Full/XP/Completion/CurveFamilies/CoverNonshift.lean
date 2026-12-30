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

include h ha hf hl' in
theorem regular_nonshift {k : LiftedSite C D} {w : ℂ}
    (hk : ∀ i, schifferIndex C D i ≠ k) (hw : w ∈ (g k).source)
    (hh : schlicht (tip C D a k) w) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g k w) := by
  have h1 : schlicht L (g k w) := local_chart (g k) (hf.2.2.2.1 k).2 (hl' k) hw hh
  have h2 : schlicht (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) (g k w) :=
    ⟨exit_nonshift C R g β α h ha hk hw,univ,univ_mem,fun _ _ _ _ he => he⟩
  exact local_compose (X := Fib R.S (R.t z)) (Y := A.val.curve.N) h2 h1

include h ha hf hl' in
theorem regular_mark {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {p : M → RiemannSphere} (hs : atlas_lifts C b i p D t a)
    (k : MarkIndex C D) {w : ℂ} (hw : w ∈ (g (markIndex C D k)).source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) (g (markIndex C D k) w) := by
  apply regular_nonshift C R g β α h ha hf hl' (k := markIndex C D k)
    (fun _ hn => Sum.inl_ne_inr (congrArg Sigma.fst hn)) hw
  rw [h.2.2.1] at hw
  exact ⟨(hs.2.1 k.1).2 _ k.2.property _ hw,_,cap_open.mem_nhds hw,
    (hs.2.1 k.1).1.2.2.1 k.2.val k.2.property⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
