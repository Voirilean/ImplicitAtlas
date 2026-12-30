import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCutNode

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
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ}
    {p : M → RiemannSphere} {D : Decoration C d} {t : Fin C.δ → Fin d → ℂ}
    {a : Site C → Fin d → ℂ → M}

theorem cut_fill (h : atlas_lifts C b i p D t a) (l : Site C)
    {w : ℂ} (hw : w ∈ sector C b l) {x : M} (hx : p x = view C b i l w) :
    ∃ k : LiftedSite C D, x ∈ chunk C b D a k := by
  have hs := sector_disc C b hw
  rcases l with l|⟨e,v⟩|l
  · obtain ⟨k,hk,z,hz,rfl⟩ := (h.1 l).2.2.2.2 w hs x hx
    refine ⟨⟨.inl l,k,hk⟩,z,?_,rfl⟩
    exact show z ^ degreeAt (1 : Equiv.Perm (Fin d)) k ∈ sector C b (.inl l) from hz.symm ▸ hw
  · have hm := (sector_node C b hw (punctured C b i e)).1
    obtain ⟨k,hk,z,hz,rfl⟩ := edge_covered C b i h e v hm hx
    refine ⟨nodeIndex C D ⟨e,k,hk⟩ v,z,?_,rfl⟩
    exact show z ^ degreeAt (D (.inl e)).1 k ∈ sector C b (.inr (.inl (e,v))) from hz.symm ▸ hw
  obtain ⟨k,hk,z,hz,rfl⟩ := (h.2.1 l).1.2.2.2.2 w hs x hx
  refine ⟨markIndex C D ⟨l,k,hk⟩,z,?_,rfl⟩
  exact show z ^ degreeAt (D (.inr l)).1 k ∈ sector C b (.inr (.inr l)) from hz.symm ▸ hw

theorem body_fill (h : atlas_lifts C b i p D t a)
    {y : Γ.val.curve.N} (hy : y ∈ bodyZone C b)
    {x : M} (hx : p x = backdrop C b i y)
    (hn : x ∉ nucleus (centres C) C.ρ (backdrop C b i) p) :
    ∃ k : LiftedSite C D, x ∈ chunk C b D a k := by
  have ho : y ∉ closedRegion (centres C) C.ρ := fun h' => hn ⟨y,h',hx.symm⟩
  obtain ⟨l,w,hw,rfl⟩ := mem_iUnion.mp (not_not.mp ho)
  have h₀ := mem_ball_zero_iff.mp hw
  have h₁ : ‖w‖ < C.ρ := by linarith [C.H.pos]
  have hn' : ∀ e v, l = Sum.inr (Sum.inl (e,v)) → C.ρ/2 < ‖w‖ := by
    rintro e v rfl
    by_contra! hh
    unfold bodyZone at hy
    rw [(C.Q b).f_source] at hy
    apply hy
    refine mem_iUnion.mpr ⟨(edge C b i e,v),?_⟩
    rw [half_window]
    exact ⟨w,mem_closedBall_zero_iff.mpr hh,rfl⟩
  have hs : w ∈ sector C b l := by
    refine ⟨h₀.le,?_⟩
    rcases l with l|⟨e,v⟩|l
    · exact mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)
    · change ‖C.σ b e‖ ≤ C.ρ/2 * ‖w‖
      nlinarith [C.H.pos,C.hσ b e,hn' e v rfl]
    exact mul_nonneg (half_pos C.H.pos).le (norm_nonneg _)
  apply cut_fill C b i h l hs
  rcases l with l|⟨e,v⟩|l
  · exact hx
  · exact hx.trans (axis_outer C b i (edge C b i e) v (hn' e v rfl) h₁).symm
  exact hx

theorem cut_cover (h : atlas_lifts C b i p D t a) :
    univ ⊆ nucleus (centres C) C.ρ (backdrop C b i) p ∪ ⋃ k, chunk C b D a k := by
  intro x _
  by_cases hx : x ∈ nucleus (centres C) C.ρ (backdrop C b i) p
  · exact Or.inl hx
  apply Or.inr
  apply mem_iUnion.mpr
  obtain ⟨y,hy⟩ := i.lift.toEquiv.surjective (p x)
  by_cases hf : y ∈ (C.Q b).f.target
  · exact body_fill C b i h ((C.Q b).f.map_target hf)
      (hy.symm.trans (congrArg i.lift ((C.Q b).f.right_inv hf).symm)) hx
  have hm := mem_univ y
  rw [← (C.Q b).cover] at hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hm.resolve_left hf)
  let w := ((C.Q b).h j).symm y
  have hw : w ∈ band C b j := (band_source C b j) ▸ ((C.Q b).h j).map_target hj
  have he : (C.Q b).h j w = y := ((C.Q b).h j).right_inv hj
  have h₁ : ‖w‖ ≤ C.ρ/2 := by
    by_contra! h'
    apply hf
    rw [← he,(C.Q b).h_true j w h' hw.2]
    exact (C.Q b).f.map_source ((C.Q b).outer_true C.H j h' hw.2 true)
  have h₂ : ‖C.σ b j.val / w‖ ≤ C.ρ/2 := by
    by_contra! h'
    apply hf
    have hm' := (band_recip C b j hw).2
    have hhe := (C.Q b).h_false j _ h' hm'
    rw [div_div_cancel₀ j.property] at hhe
    rw [← he,hhe]
    exact (C.Q b).f.map_source ((C.Q b).outer_true C.H j h' hm' false)
  have hsec : w ∈ sector C b (.inr (.inl (j.val,true))) := by
    have hw₀ := norm_pos_iff.mpr (ringDomain_nonzero (div_nonneg (norm_nonneg _) C.H.pos.le) hw)
    rw [norm_div,div_le_iff₀ hw₀] at h₂
    exact ⟨by linarith [C.H.pos],h₂⟩
  exact cut_fill C b i h _ hsec (hy.symm.trans (congrArg i.lift he.symm))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
