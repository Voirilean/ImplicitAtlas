import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCut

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

theorem edge_covered (h : atlas_lifts C b i p D t a)
    (e : Fin C.δ) (v : Bool) {w : ℂ} (hw : w ∈ band C b (edge C b i e))
    {x : M} (hx : p x = axis C b i (edge C b i e) v w) :
    ∃ k ∈ (D (.inl e)).2, ∃ z : ℂ, z ^ degreeAt (D (.inl e)).1 k = w ∧
      a (.inr (.inl (e,v))) k z = x := by
  let j := edge C b i e
  have hn := h.2.2.1 e
  have hm : x ∈ p ⁻¹' (axis C b i j v '' band C b j) := ⟨w,hw,hx.symm⟩
  rw [side_image,hn.2.2.2.2.2.2] at hm
  obtain ⟨k,hk,z,hz,rfl⟩ := mem_iUnion₂.mp hm
  have he := hn.2.2.2.1 k true z hz
  refine ⟨k,hk,?_⟩
  cases v
  · have heq := band_inj C b i j hz.2 (band_recip C b j hw) (he.symm.trans hx)
    have ht := hn.1 k
    have ht₀ : t e k ≠ 0 := by
      intro ht'
      exact j.property (ht.symm.trans (by rw [ht',zero_pow (degreeAt_pos _ _).ne']))
    refine ⟨t e k / z,?_,?_⟩
    · rw [div_pow,ht,heq,div_div_cancel₀ j.property]
    exact (hn.2.1 k _).trans (congrArg _ (div_div_cancel₀ ht₀))
  exact ⟨z,band_inj C b i j hz.2 hw (he.symm.trans hx),rfl⟩

theorem on_same_neck (h : atlas_lifts C b i p D t a)
    (e : Fin C.δ) (v : Bool) (k : ↥((D (.inl e)).2)) {x : M}
    (hx : x ∈ chunk C b D a (nodeIndex C D ⟨e,k⟩ v)) :
    x ∈ a (.inr (.inl (e,true))) k.val ''
      neckDomain (C.σ b e) C.ρ (degreeAt (D (.inl e)).1 k.val) := by
  have hn := h.2.2.1 e
  obtain ⟨z,hz,rfl⟩ := hx
  have hs : z ∈ neckDomain (C.σ b e) C.ρ (degreeAt (D (.inl e)).1 k.val) := by
    have hm := (sector_node C b hz (punctured C b i e)).1
    refine ⟨?_,hm⟩
    intro h0
    have hne := ringDomain_nonzero (div_nonneg (norm_nonneg _) C.H.pos.le) hm
    exact hne (by subst z;exact zero_pow (degreeAt_pos (D (.inl e)).1 k.val).ne')
  cases v
  · exact ⟨_,neck_swap (punctured C b i e) C.H.pos (degreeAt_pos _ _) (hn.1 k.val) hs,
      (hn.2.1 k.val z).symm⟩
  exact ⟨z,hs,rfl⟩

theorem on_base_neck (h : atlas_lifts C b i p D t a) (e : Fin C.δ) (v : Bool)
    (k : ↥((D (.inl e)).2)) {x : M} (hx : x ∈ chunk C b D a (nodeIndex C D ⟨e,k⟩ v)) :
    p x ∈ i.lift '' ((C.Q b).h (edge C b i e)).target := by
  obtain ⟨z,hz,rfl⟩ := on_same_neck C b i h e v k hx
  have he := (h.2.2.1 e).2.2.2.1 k.val true z hz
  let j := edge C b i e
  have hm : z ^ degreeAt (D (.inl e)).1 k.val ∈ ((C.Q b).h j).source := by
    rw [band_source]
    exact hz.2
  exact ⟨_,((C.Q b).h j).map_source hm,he.symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
