import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPole

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

/-- Construct a divisor from a meromorphic representative independent of the
values assigned at finitely many exceptional points. -/
theorem mer_div {k : ℕ} {f : M → ℂ} {D : M →₀ ℤ}
    (h : Mer (k:ℤ) D f) {p : M} (hn : ∀ᶠ x in 𝓝[≠] p, f x ≠ 0) :
    ∃ N : M →₀ ℤ, HasDiv (k:ℤ) f N := by
  obtain ⟨q,hq,he⟩ := normalize k D f h
  have hne : q ≠ 0 := by
    intro hz
    haveI := punct_neBot p
    obtain ⟨x,hx,hx'⟩ := ((he p).and hn).exists
    exact hx' (hx.symm.trans (congrFun hz x))
  obtain ⟨N,hN⟩ := exists_div hq hne
  refine ⟨N,fun x => ?_⟩
  obtain ⟨u,hu,hu0,ha⟩ := hN x
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [ha,(tendsto_symm_punct x).eventually (he x)] with z hz hz'
  rw [← hz]
  unfold coeff
  rw [hz']

open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.translate (hf : Pole f p d) (t : ℂ) : Pole (fun x => f x - t) p d := by
  obtain ⟨hd,⟨u,hu,hu0,hue⟩,ha⟩ := hf
  let c := chartAt ℂ p p
  refine ⟨hd,⟨fun z => u z - (z-c)^d*t,
    hu.sub (((analyticAt_id.sub analyticAt_const).pow d).mul analyticAt_const),
    by simpa [c,zero_pow hd.ne'] using hu0,?_⟩,fun x hx => (ha x hx).sub analyticAt_const⟩
  filter_upwards [hue,self_mem_nhdsWithin] with z hz hne
  have hn : z - c ≠ 0 := sub_ne_zero.mpr hne
  rw [hz,zpow_neg,zpow_natCast,mul_sub,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero d hn),one_mul]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.mer (hf : Pole f p d) : Mer 0 (Finsupp.single p (d:ℤ)) f := by
  classical
  intro x
  by_cases hx : x = p
  · subst x
    obtain ⟨u,hu,_,he⟩ := hf.2.1
    exact ⟨u,hu,by simpa only [coeff,zpow_zero,mul_one,Finsupp.single_eq_same] using he⟩
  refine ⟨_,hf.2.2 x hx,?_⟩
  simp [coeff,Finsupp.single_apply,hx,Ne.symm hx]

theorem Pole.divisor (hf : Pole f p d) :
    ∃ N : M →₀ ℤ, HasDiv 0 f N ∧ N p = -(d : ℤ) := by
  obtain ⟨u,hu,hu0,he⟩ := hf.2.1
  have hp : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      coeff 0 f p z = (z - chartAt ℂ p p) ^ (-(d : ℤ)) * u z := by
    simpa only [coeff,zpow_zero,mul_one] using he
  obtain ⟨N,hN⟩ := mer_div (k := 0) hf.mer (p := p) (coeff_ne_of_div hu hu0 hp)
  have hl := order_bound (k := 0) hN hf.mer p
  rw [Finsupp.single_eq_same] at hl
  refine ⟨N,hN,le_antisymm ?_ hl⟩
  obtain ⟨v,hv,_,hv'⟩ := hN p
  refine order_le hv hu hu0 ?_
  filter_upwards [hp,hv'] with z hz hz'
  exact hz'.symm.trans hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
