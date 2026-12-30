import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Uniform

/-! Local invertibility along a central fibre fixed pointwise. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G : E × V → E} {x : E}

theorem local_inverse (ha : AnalyticAt ℂ G (x,0)) (he : ∀ᶠ u in 𝓝 x, G (u,0) = u) :
    ∃ H : PartialHomeomorph (E × V) (E × V), (x,0) ∈ H.source ∧
      (∀ p, H p = (G p,p.2)) ∧ H (x,0) = (x,0) := by
  let D := fderiv ℂ G (x,0)
  let A := D.prod (ContinuousLinearMap.snd ℂ E V)
  have hd : ∀ u, D (u,0) = u := by
    intro u
    have hu : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const u).const_add x)
    have hu0 : x + (0 : ℂ) • u = x := by simp
    have h : HasDerivAt (fun t : ℂ => (x + t • u,(0 : V))) (u,0) 0 :=
      hu.prod (hasDerivAt_const _ _)
    have hv : HasFDerivAt G D (x + (0 : ℂ) • u,0) := by
      rw [hu0]
      exact ha.differentiableAt.hasFDerivAt
    have hc : Tendsto (fun t : ℂ => x + t • u) (𝓝 0) (𝓝 x) := by
      simpa only [hu0] using hu.continuousAt.tendsto
    exact (hv.comp_hasDerivAt 0 h).unique (hu.congr_of_eventuallyEq (hc.eventually he))
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    change (D (a,b),b) = ((0 : E),(0 : V)) at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    rw [hd] at h
    exact Prod.ext h rfl
  let L := LinearEquiv.ofBijective A.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let f := fun p => (G p,p.2)
  have h : ContDiffAt ℂ ω f (x,0) := (ha.prod analyticAt_snd).contDiffAt
  have hL : HasFDerivAt f L.toContinuousLinearEquiv.toContinuousLinearMap (x,0) :=
    ha.differentiableAt.hasFDerivAt.prod hasFDerivAt_snd
  exact ⟨h.toPartialHomeomorph f hL le_top,h.mem_toPartialHomeomorph_source hL le_top,
    fun _ => rfl,Prod.ext he.self_of_nhds rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
