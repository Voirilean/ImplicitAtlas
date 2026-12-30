import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverBodyMark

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
include h hr' in
theorem body_origin (z : R.B) (k : MarkIndex C D) :
    g (markIndex C D k) 0 ∈ (R.Q z).f.source := by
  rw [(R.Q z).f_source]
  intro hx
  obtain ⟨⟨j,v⟩,w,hw,hw'⟩ := mem_iUnion.mp hx
  have hrw : ‖w‖ < R.ρ := (mem_closedBall_zero_iff.mp hw).trans_lt (half_lt_self R.H.pos)
  have he := (end_coord C R g β α h j.val v w).symm.trans hw'
  have hn : nodeIndex C D (β j.val) v ≠ markIndex C D k :=
    fun h => Sum.inl_ne_inr (Sum.inr.inj (congrArg Sigma.fst h))
  have hm := new_neck_cap C R g β α h hr' j.val v hrw
  have h0 := origin_in_source C g h.2.2.1 (markIndex C D k)
  exact disjoint_left.mp (h.2.2.2.2.1 hn) ((g _).map_source hm)
    (he.symm ▸ (g _).map_source h0)

omit [T2Space M] in
include h ha hl hl' hs hf hb hr' in
theorem singleton_glue (k : MarkIndex C D) :
    tip C D a (markIndex C D k) 0 ∈ singletons (glue_map C R β z a L) := by
  have hh := body_origin C R g β α h hr' z k
  refine ⟨(R.Q z).f (g (markIndex C D k) 0),?_,?_⟩
  · exact (restore_body C R β hh).trans
      (hl' _ 0 (origin_in_source C g h.2.2.1 _))
  intro x hL
  rcases Bridge.Sew.reps (R.Q z) x with hx|⟨j,hx⟩
  · rw [← (R.Q z).f.image_source_eq_target] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [restore_body C R β hy] at hL
    exact congrArg (R.Q z).f (body_mark C R g β α h ha hl hl' i hs hf hb hr' k hy hL)
  rw [← ((R.Q z).h j).image_source_eq_target] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  rw [restore_neck C R g β α h ha hl' i hs hr' j hw] at hL
  exact False.elim (mark_edge C b i hs k (β j.val) true
    (mapped_annulus C R g β α h ha i hs hr' j hw) hL)

include h ha hl hl' hs hf hb he hp hfin hr' in
theorem glue_isomorphism [ConnectedSpace M] (hM : Function.Surjective p) :
    ∃ e : (R.Q z).Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ M,
      ∀ j, e ((R.Q z).f (R.q (finSumFinEquiv (.inl j : Fin n ⊕ Fin m)))) =
        tip C D a (markIndex C D (φ j)) 0 := by
  obtain ⟨k⟩ := mark_exists C b i hs hM
  have he' := singleton_glue C R g β α h ha hl hl' i hs hf hb hr' k
  obtain ⟨e,hg⟩ := iso_of_single
    (regular_glue C R g β α h ha hl hl' i hs hf hb he hp hfin hr') ⟨_,he'⟩
  refine ⟨e,?_⟩
  intro j
  rw [hg,h.2.2.2.2.2.2.2]
  exact (restore_body C R β (body_origin C R g β α h hr' _ _)).trans
    (hl' _ 0 (origin_in_source C g h.2.2.1 _))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
