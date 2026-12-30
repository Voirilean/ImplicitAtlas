import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverShiftHol
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverNodeHol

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
include h hs hf hb in
theorem hidden_radius {k : LiftedSite C D} {w : ℂ}
    (hw : w ∈ (g k).source) (hx : g k w ∉ f.target) : ‖w ^ exponent C D k‖ ≤ C.ρ/2 := by
  rw [h.2.2.1] at hw
  by_contra! hlt
  have hm : w ∈ collar (exponent C D k) (C.ρ/2) (limitRadius C k.1) := by
    refine ⟨?_,hlt,mem_ball_zero_iff.mp hw⟩
    rintro rfl
    rw [zero_pow (speed_ge C D k).ne',norm_zero] at hlt
    linarith [C.H.pos]
  obtain ⟨hw₁,hw₂⟩ := rim_project C.H.pos hb (fun j => (radius_bounds C j).2)
    (view_match C b i) hs.2.2.2 k hm
  have hu : tip C D a k w ∈ exterior (centres C) C.ρ (backdrop C b i) p := ⟨_,hw₁,hw₂.symm⟩
  have hfg := (hf.2.2.2.2.1 _ hu k w hw).mpr ⟨hm,rfl⟩
  exact hx (hfg ▸ f.map_source (hf.1.symm ▸ hu))

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem regular_outer (x : Fib R.S (R.t z)) (hx : x ∈ (R.Q z).f.source) :
    schlicht (fun y : Fib R.S (R.t z) => L y) x := by
  by_cases hx' : (show A.val.curve.N from x) ∈ f.target
  · exact regular_exterior C R g β α h ha hf hl hx'
  have hc : (show A.val.curve.N from x) ∈ f.target ∪ ⋃ k, (g k).target := by
    rw [hf.2.2.2.2.2]
    exact mem_univ _
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hc.resolve_left hx')
  rw [← (g k).image_source_eq_target] at hk
  obtain ⟨w,hw,hwx⟩ := hk
  change (show Fib R.S (R.t z) from g k w) = x at hwx
  subst x
  have hw' := hidden_radius C R g β α h i hs hf hb hw hx'
  rcases k with ⟨l|⟨e,v⟩|l,k⟩
  · change ‖w ^ degreeAt (1 : Equiv.Perm (Fin d)) k.val‖ ≤ _ at hw'
    rw [degree_one,pow_one] at hw'
    exact regular_shift C R g β α h ha hl' i hs hb he hp hfin (l,k.val) hw'
  · obtain ⟨j,hj⟩ := β.surjective ⟨e,k⟩
    have hh := regular_node C R g β α h ha hf hl' i hs hr' j v (w := w)
    rw [hj] at hh
    exact hh hw hx
  exact regular_mark C R g β α h ha hf hl' i hs ⟨l,k⟩ hw

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
