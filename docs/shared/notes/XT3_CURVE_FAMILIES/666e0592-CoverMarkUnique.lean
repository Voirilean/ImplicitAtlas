import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverIsland

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
    {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
    (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {p : M → RiemannSphere} {a : Site C → Fin d → ℂ → M}
    {t : Fin C.δ → Fin d → ℂ} {D : Decoration C d}
    (hs : atlas_lifts C b i p D t a)

include hs in
theorem mark_exists (h : Function.Surjective p) : Nonempty (MarkIndex C D) := by
  let j : Fin r := ⟨0,by omega⟩
  obtain ⟨x,hx⟩ := h (q j)
  obtain ⟨φ,_,_⟩ := label_marks C b i hs (fun _ : Fin 1 => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨j,hx.symm⟩)
  exact ⟨φ 0⟩

include hs in
theorem mark_value (k : MarkIndex C D) :
    p (tip C D a (markIndex C D k) 0) = q k.1 := by
  have hm := (hs.2.1 k.1).1.2.1 _ k.2.property 0
    (cap_zero (degreeAt_pos _ _) (show 0 < 2*C.ρ by linarith [C.H.pos]))
  rw [zero_pow (degreeAt_pos _ _).ne',pane_origin] at hm
  exact hm

include hs in
theorem mark_edge (k : MarkIndex C D) (l : NodeIndex C D) (v : Bool) {w : ℂ}
    (hw : w ∈ neckDomain (C.σ b l.1) C.ρ (degreeAt (D (.inl l.1)).1 l.2.val)) :
    tip C D a (nodeIndex C D l v) w ≠ tip C D a (markIndex C D k) 0 := by
  intro h
  have hp := (hs.2.2.1 l.1).2.2.2.1 l.2.val v w hw
  have he := hp.symm.trans ((congrArg p h).trans (mark_value C b i hs k))
  let j := edge C b i l.1
  cases v
  · exact band_reg C b i j (band_recip C b j hw.2) ⟨_,he.symm⟩
  exact band_reg C b i j hw.2 ⟨_,he.symm⟩

include hs in
theorem marked_unique (hb : buffered (centres C) C.ρ) (k : MarkIndex C D)
    (l : LiftedSite C D) (hl : ∀ j, l.1 ≠ .inr (.inl j)) {w : ℂ}
    (hw : ‖w ^ exponent C D l‖ ≤ C.ρ/2)
    (he : tip C D a l w = tip C D a (markIndex C D k) 0) :
    markIndex C D k = l ∧ w = 0 := by
  have hu : w ∈ cut C b D l := by
    refine ⟨hw.trans (by linarith [C.H.pos]),?_⟩
    have hh : endWeight C b l.1 = 0 := by
      rcases l with ⟨j|j|j,t⟩
      · rfl
      · exact False.elim (hl j rfl)
      rfl
    rw [hh]
    exact mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)
  have hv : (0 : ℂ) ∈ cut C b D (markIndex C D k) := by
    refine ⟨?_,mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)⟩
    change ‖(0 : ℂ)^exponent C D (markIndex C D k)‖ ≤ _
    rw [zero_pow (speed_ge C D _).ne',norm_zero]
    linarith [C.H.pos]
  have hl' := regular_meet C b i hb hs (markIndex C D k) l
    (fun _ h => Sum.inr_ne_inl (Sum.inr.inj h)) ⟨0,hv,rfl⟩ ⟨w,hu,he⟩
  subst l
  exact ⟨rfl,(hs.2.1 k.1).1.2.2.1 _ k.2.property
    (sector_disc C b hu) (sector_disc C b hv) he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
