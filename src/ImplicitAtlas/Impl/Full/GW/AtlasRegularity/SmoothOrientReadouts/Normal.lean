import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts

/-! A local defining function whose restriction to the central normalization
has surjective derivative, obtained directly from transversality. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]

set_option maxHeartbeats 800000 in
theorem normal_equation (D : IncidenceDivisor V X) (C : MarkedCurve g n) (u : C.curve.C → X)
    (htr : TransverseToDivisor D C u) (z : C.curve.N)
    (hz : u (C.curve.ν z) ∈ D.interior) :
    ∃ H : X → ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) 1 H (u (C.curve.ν z)) ∧
      H (u (C.curve.ν z)) = 0 ∧
      (∀ᶠ y in 𝓝 (u (C.curve.ν z)), y ∈ D.interior ↔ H y = 0) ∧
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (H ∘ (u ∘ C.curve.ν)) z) := by
  letI := D.manifold
  obtain ⟨c,hc,hy,p,_,hs,hker,hw⟩ := D.localModel _ hz.1
  rcases hw with ⟨_,hw⟩ | ⟨hb,_⟩
  swap
  · exact (hz.2 hb).elim
  have hc' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c (u (C.curve.ν z)) :=
    (contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hy)
  have hH : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) ∞ (p ∘ c) (u (C.curve.ν z)) :=
    p.contDiff.contMDiff.contMDiffAt.comp _ hc'
  refine ⟨p ∘ c,hH.of_le (by simp),(hw _ hy).1.mp hz.1,?_,?_⟩
  · filter_upwards [c.open_source.mem_nhds hy] with y hy'
    exact ⟨fun h => (hw y hy').1.mp h.1,fun h => ⟨(hw y hy').1.mpr h,(hw y hy').2⟩⟩
  · have hu := htr.1.mdifferentiable (by simp) z
    have hd := p.hasFDerivAt.hasMFDerivAt.comp (u (C.curve.ν z))
      (hc'.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [(hd.comp z hu.hasMFDerivAt).mfderiv]
    intro y
    obtain ⟨v,hv⟩ := hs y
    obtain ⟨hns,hsurj⟩ := htr.2.2 _ hz.1
    have hsup := (normalDerivative_surjective_iff D C u (C.curve.ν z)).mp hsurj
    obtain ⟨v₁,⟨w,hw'⟩,v₂,hv₂,he⟩ := Submodule.mem_sup.mp
      (show v ∈ LinearMap.range (curveDerivative C u (C.curve.ν z)) ⊔
        D.tangent (u (C.curve.ν z)) from hsup.symm ▸ Submodule.mem_top)
    have hb := branchAt_unique C (C.curve.ν z) hns z rfl
    have hv₁ : v₁ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ C.curve.ν) z (w : ℂ) := by
      rw [← hw']; unfold curveDerivative
      generalize branchAt C (C.curve.ν z) = t at hb w ⊢
      subst hb; rfl
    have hzero : p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u (C.curve.ν z)) v₂) = 0 := by
      rw [hker] at hv₂; exact hv₂
    refine ⟨(w : ℂ),?_⟩
    rw [← hv,← he,map_add]
    change p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u (C.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ C.curve.ν) z (w : ℂ))) =
      p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u (C.curve.ν z)) v₁) +
      p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u (C.curve.ν z)) v₂)
    rw [← hv₁,hzero,add_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
