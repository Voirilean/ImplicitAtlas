import Mathlib
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

section
variable {A B E H F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace H A] [ChartedSpace G B]
    {K : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F G}

def Near (K : ModelWithCorners ℝ E H) (L : ModelWithCorners ℝ F G) (f : A → B) (a : A) :=
  ∀ᶠ z in 𝓝 a, ContMDiffAt K L ∞ f z

def InvAt (K : ModelWithCorners ℝ E H) (L : ModelWithCorners ℝ F G) (f : A → B) (a : A) :=
  Near K L f a ∧ ∃ g : B → A, Near L K g (f a) ∧
    (∀ᶠ z in 𝓝 a, g (f z) = z) ∧ ∀ᶠ z in 𝓝 (f a), f (g z) = z

lemma Near.atPoint {f : A → B} {a} (h : Near K L f a) : ContMDiffAt K L ∞ f a :=
  h.self_of_nhds

lemma Near.congr {f g : A → B} {a} (h : Near K L f a) (e : g =ᶠ[𝓝 a] f) : Near K L g a := by
  filter_upwards [h, eventually_eventually_nhds.mpr e] with z hz he
  exact hz.congr_of_eventuallyEq he

variable {C E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace C] [ChartedSpace H' C]
    {M : ModelWithCorners ℝ E' H'}

lemma Near.comp {f : A → B} {g : B → C} {a} (hg : Near L M g (f a))
    (hf : Near K L f a) : Near K M (g ∘ f) a := by
  filter_upwards [hf, hf.atPoint.continuousAt.eventually hg] with z hz he
  exact he.comp z hz

lemma InvAt.comp {f : A → B} {g : B → C} {a} (hg : InvAt L M g (f a))
    (hf : InvAt K L f a) : InvAt K M (g ∘ f) a := by
  obtain ⟨hf, u, hu, ul, ur⟩ := hf
  obtain ⟨hg, v, hv, vl, vr⟩ := hg
  have he : v (g (f a)) = f a := vl.self_of_nhds
  have hu' : Near L K u (v (g (f a))) := by rw [he]; exact hu
  refine ⟨hg.comp hf, u ∘ v, hu'.comp hv, ?_, ?_⟩
  · filter_upwards [ul,hf.atPoint.continuousAt.eventually vl] with z h₁ h₂
    simp only [Function.comp_apply,h₁,h₂]
  · rw [← he] at ur
    filter_upwards [vr,hv.atPoint.continuousAt.eventually ur] with z h₁ h₂
    simp only [Function.comp_apply,h₁,h₂]

lemma InvAt.congr {f g : A → B} {a} (h : InvAt K L f a) (e : g =ᶠ[𝓝 a] f) :
    InvAt K L g a := by
  obtain ⟨hf,u,hu,ul,ur⟩ := h
  refine ⟨hf.congr e,u,?_⟩
  rw [e.eq_of_nhds]
  refine ⟨hu,?_,?_⟩
  · filter_upwards [e,ul] with z h₁ h₂
    rwa [h₁]
  · have he : u (f a) = a := ul.self_of_nhds
    have ec := hu.atPoint.continuousAt.tendsto
    rw [he] at ec
    filter_upwards [ec.eventually e,ur] with z h₁ h₂
    rwa [h₁]

lemma globalInverse [T2Space B] (f : A → B) (d : B → A)
    {s : Set A} (hc : IsCompact s) (hi : InjOn f s)
    (hl : ∀ a ∈ s, InvAt K L f a) :
    ∃ g : B → A, ∀ a ∈ s, Near L K g (f a) ∧
      (∀ᶠ z in 𝓝 a, g (f z) = z) ∧ ∀ᶠ z in 𝓝 (f a), f (g z) = z := by
  classical
  let R : Set (A × A) := {p | f p.1 = f p.2 → p.1 = p.2}
  have hR : s ×ˢ s ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : f x = f y
    · have he : x = y := hi hx hy h
      subst y
      obtain ⟨_,u,_,hl',_⟩ := hl x hx
      filter_upwards [hl'.prod_mk_nhds hl'] with p hp
      exact fun hh => hp.1.symm.trans ((congrArg u hh).trans hp.2)
    · have h₁ : ContinuousAt (fun p : A × A => f p.1) (x,y) :=
        (hl x hx).1.atPoint.continuousAt.comp continuousAt_fst
      have h₂ : ContinuousAt (fun p : A × A => f p.2) (x,y) :=
        (hl y hy).1.atPoint.continuousAt.comp continuousAt_snd
      filter_upwards [(h₁.prod h₂).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds h)] with p hp
      exact fun hh => False.elim (hp hh)
  obtain ⟨U,V,hU,hV,hsu,hsv,hUV⟩ := generalized_tube_lemma hc hc isOpen_interior hR
  let W := U ∩ V
  have hinj : InjOn f W := fun x hx y hy => show (x,y) ∈ R from interior_subset (hUV ⟨hx.1,hy.2⟩)
  let g := fun y => @Function.invFunOn A B ⟨d y⟩ f W y
  have hg (z : A) (hz : z ∈ W) : g (f z) = z := by
    letI : Nonempty A := ⟨d (f z)⟩
    have h := Function.invFunOn_pos (f := f) (s := W) (b := f z) ⟨z,hz,rfl⟩
    exact hinj h.1 hz h.2
  refine ⟨g,?_⟩
  intro x hx
  obtain ⟨_,u,hu,hl',hr⟩ := hl x hx
  have hw : W ∈ 𝓝 x := (hU.inter hV).mem_nhds ⟨hsu hx,hsv hx⟩
  have heq : g =ᶠ[𝓝 (f x)] u := by
    have he : u (f x) = x := hl'.self_of_nhds
    have ht := hu.atPoint.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [hr,ht.eventually hw] with z hz hz'
    exact (congrArg g hz.symm).trans (hg _ hz')
  refine ⟨hu.congr heq, ?_, ?_⟩
  · filter_upwards [hw] with z hz using hg z hz
  · filter_upwards [heq, hr] with z hz hzr
    rwa [hz]
end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma linearUnit (f : E →L[ℝ] E) (hf : Function.Bijective f) : IsUnit f := by
  let e := (LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv
  exact ⟨⟨f,e.symm.toContinuousLinearMap, ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩

lemma invert {f : E → E} {a : E} (hs : Near 𝓘(ℝ,E) 𝓘(ℝ,E) f a)
    (hi : Function.Bijective (fderiv ℝ f a)) : InvAt 𝓘(ℝ,E) 𝓘(ℝ,E) f a := by
  letI := FiniteDimensional.complete ℝ E
  have hd := hs.atPoint.contDiffAt
  let e := (LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap hi).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : E →L[ℝ] E) a := (hd.differentiableAt (by simp)).hasFDerivAt
  let p := hd.toPartialHomeomorph f he (by simp)
  have hp : a ∈ p.source := hd.mem_toPartialHomeomorph_source he (by simp)
  have hq : f a ∈ p.target := p.map_source hp
  have hu : ∀ᶠ x in 𝓝 a, IsUnit (fderiv ℝ f x) :=
    (hd.fderiv_right (m := ∞) (by simp)).continuousAt.preimage_mem_nhds
      (Units.isOpen.mem_nhds (linearUnit _ hi))
  refine ⟨hs,p.symm,?_,?_,?_⟩
  · have ht : Tendsto p.symm (𝓝 (f a)) (𝓝 a) := by
      have h := (p.symm.continuousAt hq).tendsto
      have h' : p.symm (f a) = a := p.left_inv hp
      rwa [h'] at h
    filter_upwards [p.open_target.mem_nhds hq,ht.eventually hs,ht.eventually hu] with y hy h₁ h₂
    have hbij : Function.Bijective (fderiv ℝ f (p.symm y)) := by
      obtain ⟨u,hu'⟩ := h₂
      rw [← hu']
      exact (ContinuousLinearEquiv.ofUnit u).bijective
    let i := (LinearEquiv.ofBijective (fderiv ℝ f (p.symm y)).toLinearMap hbij).toContinuousLinearEquiv
    have hi' : HasFDerivAt p (i : E →L[ℝ] E) (p.symm y) :=
      (h₁.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact (p.contDiffAt_symm hy hi' h₁.contDiffAt).contMDiffAt
  · filter_upwards [p.open_source.mem_nhds hp] with z hz using p.left_inv hz
  · filter_upwards [p.open_target.mem_nhds hq] with z hz using p.right_inv hz
end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
