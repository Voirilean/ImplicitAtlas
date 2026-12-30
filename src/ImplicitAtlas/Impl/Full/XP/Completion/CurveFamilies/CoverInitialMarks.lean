import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDecoration

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  {p : M → RiemannSphere} {d : ℕ}

abbrev MarkIndex (D : Decoration C d) := Σ a : Fin r, ↥((D (.inr a)).2)
abbrev NodeIndex (D : Decoration C d) := Σ e : Fin C.δ, ↥((D (.inl e)).2)

def markIndex (D : Decoration C d) (k : MarkIndex C D) : LiftedSite C D :=
  ⟨.inr (.inr k.1),k.2⟩

def nodeIndex (D : Decoration C d) (k : NodeIndex C D) (v : Bool) : LiftedSite C D :=
  ⟨.inr (.inl (k.1,v)),k.2⟩

def schifferIndex (D : Decoration C d) (k : Fin C.m × Fin d) : LiftedSite C D :=
  ⟨.inl k.1,k.2,Finset.mem_univ _⟩

theorem pane_origin (a : Fin r) : pane C b i (.inr (.inr a)) 0 = q a := by
  rw [pane,window_self]
  exact identify_mark C b i a

theorem screen_regular (hb : buffered (centres C) C.ρ) :
    MapsTo (backdrop C b i) (screen C) (range q)ᶜ := by
  rintro x hx ⟨a,ha⟩
  have hm : C.q a ∈ bodyZone C b := (C.ν_mark b a).1
  have he := backdrop_inj C b i hm (screen_sub C b hx) ((identify_mark C b i a).trans ha)
  have hz : ‖(0 : ℂ)‖ ≤ 2*C.ρ := by rw [norm_zero];linarith [C.H.pos]
  have ho : (window (centres C (.inr (.inr a)))).symm 0 ∈ screen C := by
    rw [window_self]
    exact show C.q a ∈ screen C from he.symm ▸ hx
  have h := (outside_window hb (show C.ρ/2 ≤ 2*C.ρ by linarith [C.H.pos]) _ hz).mp ho
  rw [norm_zero] at h
  exact (not_lt_of_ge (half_pos C.H.pos).le) h

omit [T2Space M] in
theorem label_marks {n : ℕ}
    {D : Decoration C d} {t : Fin C.δ → Fin d → ℂ} {u : Site C → Fin d → ℂ → M}
    (hu : atlas_lifts C b i p D t u)
    (μ : Fin n → M) (hm : Function.Injective μ) (hq : ∀ a, p (μ a) ∈ range q) :
    ∃ φ : Fin n → MarkIndex C D, Function.Injective φ ∧
      ∀ a, u (.inr (.inr (φ a).1)) (φ a).2.val 0 = μ a := by
  have hh : ∀ a, ∃ k : MarkIndex C D, u (.inr (.inr k.1)) k.2.val 0 = μ a := by
    intro a
    obtain ⟨j,hj⟩ := hq a
    have hpos : 0 < 2*C.ρ := by linarith [C.H.pos]
    obtain ⟨l,hl,z,hz,he⟩ := (hu.2.1 j).1.2.2.2.2 _ (Metric.mem_ball_self hpos)
      (μ a) (hj.symm.trans (pane_origin C b i j).symm)
    have hzero : z = 0 := by
      by_contra h
      exact pow_ne_zero _ h hz
    exact ⟨⟨j,l,hl⟩,hzero ▸ he⟩
  choose φ hφ using hh
  exact ⟨φ,fun a a' h => hm (by rw [← hφ a,← hφ a',h]),hφ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
