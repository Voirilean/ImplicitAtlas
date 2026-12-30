import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSector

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

def visible (l : Site C) (w : ℂ) :=
  (window (centres C l)).symm w ∈ bodyZone C b ∧
    view C b i l w = backdrop C b i ((window (centres C l)).symm w)

theorem exposed (hb : buffered (centres C) C.ρ) {l : Site C} {w : ℂ}
    (hw : w ∈ sector C b l) (ha : C.ρ/2 < ‖w‖) :
    visible C b i l w := by
  have hs := sector_small C b hw
  have hm : (window (centres C l)).symm w ∈ screen C :=
    (outside_window hb (by linarith [C.H.pos]) l (by linarith [C.H.pos])).mpr ha
  exact ⟨screen_sub C b hm,view_match C b i l w ha (hs.trans_le (radius_bounds C l).1)⟩

theorem middle_excluded {e : Fin C.δ} {v : Bool} {w : ℂ}
    (hw : w ∈ sector C b (.inr (.inl (e,v)))) (ha : ‖w‖ ≤ C.ρ/2) :
    view C b i (.inr (.inl (e,v))) w ∉ backdrop C b i '' bodyZone C b := by
  let j := edge C b i e
  obtain ⟨h₁,h₂⟩ := sector_node C b hw j.property
  rintro ⟨x,hx,he⟩
  have hm : (C.Q b).h j (if v then w else C.σ b e / w) ∈ (C.Q b).f.target := by
    have h := (C.Q b).f.map_source hx
    exact (i.lift.toEquiv.injective he) ▸ h
  cases v
  · have hs := band_recip C b j h₁
    exact (C.Q b).middle j _ hs.1 h₂ (by rw [div_div_cancel₀ j.property];exact ha) hm
  exact (C.Q b).middle j _ h₁.1 ha h₂ hm

theorem visible_of_body (hb : buffered (centres C) C.ρ) {l : Site C} {w : ℂ}
    (hw : w ∈ sector C b l) (h : view C b i l w ∈ backdrop C b i '' bodyZone C b) :
    visible C b i l w := by
  rcases l with l|⟨e,v⟩|l
  · exact ⟨pane_inside C b hb (l := .inl l) (by simp) (sector_disc C b hw),rfl⟩
  · exact exposed C b i hb hw (lt_of_not_ge fun h' => middle_excluded C b i hw h' h)
  exact ⟨pane_inside C b hb (l := .inr (.inr l)) (by simp) (sector_disc C b hw),rfl⟩

theorem sector_outer (hb : buffered (centres C) C.ρ) {l : Site C} {w : ℂ}
    (hw : w ∈ sector C b l) (h : view C b i l w ∈ backdrop C b i '' screen C) :
    C.ρ/2 < ‖w‖ := by
  obtain ⟨hm,he⟩ := visible_of_body C b i hb hw (image_mono (screen_sub C b) h)
  obtain ⟨x,hx,hx'⟩ := h
  have hh := backdrop_inj C b i (screen_sub C b hx) hm (hx'.trans he)
  exact (outside_window hb (by linarith [C.H.pos]) l
    (mem_ball_zero_iff.mp (sector_disc C b hw)).le).mp (hh ▸ hx)

theorem visible_same (hb : buffered (centres C) C.ρ) {j k : Site C} {z w : ℂ}
    (hz : z ∈ sector C b j) (hw : w ∈ sector C b k) (h : visible C b i j z)
    (he : view C b i j z = view C b i k w) : j = k ∧ z = w := by
  have hm : view C b i k w ∈ backdrop C b i '' bodyZone C b :=
    ⟨_,h.1,h.2.symm.trans he⟩
  obtain ⟨hk,hk'⟩ := visible_of_body C b i hb hw hm
  exact window_eq hb (mem_ball_zero_iff.mp (sector_disc C b hz)).le
    (mem_ball_zero_iff.mp (sector_disc C b hw)).le
    (backdrop_inj C b i h.1 hk (h.2.symm.trans (he.trans hk')))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
