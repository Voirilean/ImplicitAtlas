import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRestore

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

omit [T2Space M] in
include h ha hs hr' in
theorem mapped_annulus (j : {e : Fin R.δ // R.σ z e ≠ 0}) {w : ℂ}
    (hw : w ∈ ((R.Q z).h j).source) :
    w ∈ neckDomain (C.σ b (β j.val).1) C.ρ
      (degreeAt (D (.inl (β j.val).1)).1 (β j.val).2.val) := by
  rw [(R.Q z).h_source] at hw
  have ht : roots C (D := D) b t := fun e => (hs.2.2.1 e).1
  exact valid_annulus hr' R.H.pos (h.2.1.trans (half_lt_self C.H.pos))
    (degreeAt_pos _ _) (power_param C R β α ha ht j.val) hw.1 hw.2

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem regular_glue (x : (R.Q z).Y) : schlicht (glue_map C R β z a L) x := by
  rcases Bridge.Sew.reps (R.Q z) x with hx|⟨j,hx⟩
  · rw [← (R.Q z).f.image_source_eq_target] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact local_chart (f := fun y : Fib R.S (R.t z) => L y)
      (R.Q z).f (R.Q z).f_symm_hol (fun _ => restore_body C R β) hy
      (regular_outer C R g β α h ha hl hl' i hs hf hb he hp hfin hr' y hy)
  rw [← ((R.Q z).h j).image_source_eq_target] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  refine local_chart (f := neck_map C R β a j.val) ((R.Q z).h j)
    ((R.Q z).h_symm_hol j) (fun _ => restore_neck C R g β α h ha hl' i hs hr' j) hw ?_
  have hm := mapped_annulus C R g β α h ha i hs hr' j hw
  have hn := hs.2.2.1 (β j.val).1
  exact ⟨hn.2.2.2.2.1 _ true _ hm,_,(rootDomain_open (ringDomain_open _ _)).mem_nhds hm,
    hn.2.2.1 _ true⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
