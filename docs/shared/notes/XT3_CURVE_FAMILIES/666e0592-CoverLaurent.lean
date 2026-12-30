import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDerivative

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

theorem differentiate {c : ℂ} {d : ℕ} {f u : ℂ → ℂ}
    (hd : 0 < d) (hu : AnalyticAt ℂ u c)
    (he : ∀ᶠ z in 𝓝[≠] c, f z = (z-c)^(-(d:ℤ)) * u z) :
    ∀ᶠ z in 𝓝[≠] c, deriv f z =
      (z-c)^(-((d+1:ℕ):ℤ)) * ((z-c)*deriv u z - d*u z) := by
  obtain ⟨V,ho,hc,hV⟩ := mem_nhdsWithin.mp he
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hc),
    nhdsWithin_le_nhds hu.eventually_analyticAt,self_mem_nhdsWithin] with z hz huz hne
  have hw : z - c ≠ 0 := sub_ne_zero.mpr hne
  have hv : f =ᶠ[𝓝 z] fun y => (y-c)^(-(d:ℤ)) * u y := by
    filter_upwards [(ho.sdiff isClosed_singleton).mem_nhds ⟨hz,hne⟩] with y hy
    exact hV hy
  have ht : HasDerivAt (fun y => y-c) 1 z := (hasDerivAt_id z).sub_const c
  have hf : DifferentiableAt ℂ f z := by
    apply DifferentiableAt.congr_of_eventuallyEq _ hv
    simp only [zpow_neg,zpow_natCast]
    exact ((ht.differentiableAt.pow d).inv (pow_ne_zero d hw)).mul huz.differentiableAt
  have hs : (fun y => (y-c)^d * f y) =ᶠ[𝓝 z] u := by
    filter_upwards [hv,isOpen_compl_singleton.mem_nhds hne] with y hy h
    rw [hy,zpow_neg,zpow_natCast,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr h)),
      one_mul]
  have hh := ((ht.pow d).mul hf.hasDerivAt).deriv
  rw [hs.deriv_eq,mul_one] at hh
  have hx : (z-c) * (z-c)^(d-1) = (z-c)^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
  rw [zpow_neg,zpow_natCast,hh,pow_succ]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hw) hw)
  rw [mul_inv_cancel_left₀ (mul_ne_zero (pow_ne_zero d hw) hw)]
  linear_combination -((d:ℂ) * f z) * hx - (d:ℂ) * hs.eq_of_nhds


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
