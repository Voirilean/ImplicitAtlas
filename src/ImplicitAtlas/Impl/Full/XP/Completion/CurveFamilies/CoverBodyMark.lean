import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverMarkUnique
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverGlueHol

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
include h ha hl hl' hs hf hb hr' in
theorem body_mark (k : MarkIndex C D) {x : A.val.curve.N}
    (hx : x ∈ (R.Q z).f.source) (heq : L x = tip C D a (markIndex C D k) 0) :
    x = g (markIndex C D k) 0 := by
  have hn : x ∉ f.target := by
    intro hx'
    have hu : f.symm x ∈ exterior (centres C) C.ρ (backdrop C b i) p := by
      rw [← hf.1]
      exact f.map_target hx'
    obtain ⟨y,hy,hy'⟩ := hu
    exact screen_regular C b i hb hy ⟨k.1,((mark_value C b i hs k).symm.trans
      ((congrArg p (heq.symm.trans (hl hx'))).trans hy'.symm))⟩
  have hall : x ∈ f.target ∪ ⋃ j, (g j).target := by
    rw [hf.2.2.2.2.2]
    exact mem_univ _
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hall.resolve_left hn)
  rw [← (g j).image_source_eq_target] at hj
  obtain ⟨w,hw,rfl⟩ := hj
  have he' := (hl' j w hw).symm.trans heq
  by_cases hkey : ∀ l, j.1 ≠ .inr (.inl l)
  · obtain ⟨rfl,rfl⟩ := marked_unique C b i hs hb k j hkey
      (hidden_radius C R g β α h i hs hf hb hw hn) he'
    rfl
  push_neg at hkey
  obtain ⟨⟨e,v⟩,he⟩ := hkey
  rcases j with ⟨j,l⟩
  change j = _ at he
  subst j
  obtain ⟨d,hd⟩ := β.surjective ⟨e,l⟩
  have hm := end_in_neck C R g β α h ha i hs hr' d v (w := w)
  rw [hd] at hm
  exact False.elim (mark_edge C b i hs k ⟨e,l⟩ v (hm hw hx) he')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
