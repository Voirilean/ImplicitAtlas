import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ZeroSetChart.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ThickChart.Main

/-!
# The local projection of a regular thickening

Pardon, arXiv:1309.2370, Definition 3.1.1 (ix) (pp. 31–32) and Definition 5.3.1, equation (5.3.2)
(p. 44), in the boundaryless model with trivial covering groups.

If `y` is related to `x` by the footprint map of `I ⊆ J` and `x` is a regular point of the
thickening for `I`, then near `y` the thickening `X_J` is homeomorphic to
`ℝ^m × ℝ^{J∖I}`, with `m = n - r + ∑_{a ∈ I} k a`, by a homeomorphism whose second component is the
vector of the added obstruction coordinates (`ProjectionAt`). This includes `I = J`.

## Proof

By `thickChart_exists` the chart `(x, e) ↦ (chartAt y.1 x, e)` identifies a neighbourhood of `y`
in `thickSpace s D J` with the Euclidean zero set of `G = thickLocal s D J y.1` near
`z₀ = (chartAt y.1 y.1, y.2)`. The derivative of `G` at `z₀` is `thickVertical s D J y`. By
`thickVertical_obsExtend` and the regularity of `x` it maps the subspace `ℝ^n × Obs_I`
(`ker q`, extended by zero) onto `ℝ^r`, where `q` is the restriction of the obstruction parameter
to `J ∖ I`. The dimension count `m = dim M - dim R - dim Q` gives `m = n - r + ∑_{a ∈ I} k a`,
and the Euclidean implicit function theorem `zero_set_homeo` produces the chart `ℝ^m × Obs_{J∖I}`
with second component `q`. We compose the two charts.
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]

/-- Restriction of the obstruction parameter of `J` to the added indices `J ∖ I`. -/
def obsAdded (I J : Finset ι) : Obs k J →L[ℝ] Obs k (J \ I) :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun b : ↥J => VFC.Rn (k b.val))
      ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩

theorem obsAdded_apply (I J : Finset ι) (e : Obs k J) (a : ↥(J \ I)) :
    obsAdded I J e a = e ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ := rfl

theorem obsAdded_surjective (I J : Finset ι) : Function.Surjective (obsAdded (k := k) I J) := by
  intro f
  refine ⟨fun b => if h : b.val ∈ J \ I then f ⟨b.val, h⟩ else 0, ?_⟩
  funext a
  rw [obsAdded_apply]
  exact dif_pos a.property

theorem obsAdded_obsExtend (I J : Finset ι) (w : Obs k I) : obsAdded I J (obsExtend I J w) = 0 := by
  funext a
  rw [obsAdded_apply]
  exact obsExtend_apply_of_not_mem w _ (Finset.mem_sdiff.mp a.property).2

theorem finrank_obs (K : Finset ι) : Module.finrank ℝ (Obs k K) = ∑ a ∈ K, k a := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_euclideanSpace_fin]
  exact Finset.sum_coe_sort K k

/-- A regular point of a thickening has a local chart `ℝ^m × ℝ^{J ∖ I}` in every larger
thickening, with second component the added coordinates. -/
theorem projectionAt_of_foot (I J : Finset ι) (y : ↥(thickSpace s D J))
    (x : ↥(thickSpace s D I))
    (hf : Foot (sectionCharts s D) (sectionFootprints s D) I J y x)
    (hx : x ∈ thickRegular s D I) :
    ProjectionAt (sectionCharts s D) ((n : ℤ) - r) I J y := by
  obtain ⟨hIJ, -⟩ := id hf
  obtain ⟨hz, h1, h2⟩ := (sectionFoot_iff s D I J hIJ y x).1 hf
  have hres : obsRestrict hIJ y.val.2 = x.val.2 := funext fun a => (h2 a).symm
  have hy : y.val = (x.val.1, obsExtend I J x.val.2) := by
    refine Prod.ext h1.symm ?_
    show y.val.2 = obsExtend I J x.val.2
    rw [← hres]
    exact (obsExtend_obsRestrict hIJ y.val.2 fun a ha => hz a ha).symm
  have hV : ∀ a ∈ J, x.val.1 ∈ D.V a := fun a ha => h1 ▸ y.property.1 a ha
  have hxs : Function.Surjective (thickVertical s D I x.val) := hx
  have hvert : ∀ (v : VFC.Rn n) (w : Obs k I),
      thickVertical s D J y.val (v, obsExtend I J w) = thickVertical s D I x.val (v, w) := by
    intro v w
    rw [hy]
    exact thickVertical_obsExtend s D I J hIJ x.val.1 hV x.val.2 v w
  -- dimensions
  have hRn : ∀ d : ℕ, Module.finrank ℝ (VFC.Rn d) = d := fun d => finrank_euclideanSpace_fin
  have hr : r ≤ n + ∑ a ∈ I, k a := by
    have hle := LinearMap.finrank_range_le (thickVertical s D I x.val).toLinearMap
    have hrange : LinearMap.range (thickVertical s D I x.val).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hxs
    rw [hrange, finrank_top, Module.finrank_prod, hRn, hRn, finrank_obs] at hle
    exact hle
  have hsplit : ∑ a ∈ J \ I, k a + ∑ a ∈ I, k a = ∑ a ∈ J, k a := Finset.sum_sdiff hIJ
  let m : ℕ := n + ∑ a ∈ I, k a - r
  have hmZ : (m : ℤ) = ((n : ℤ) - r) + ∑ a ∈ I, ((k a : ℕ) : ℤ) := by
    have h3 : (m : ℤ) = (n : ℤ) + ((∑ a ∈ I, k a : ℕ) : ℤ) - r := by
      simp only [m]
      push_cast [Nat.cast_sub hr]
      ring
    rw [h3]
    push_cast
    ring
  have hm : (m : ℤ) = (Module.finrank ℝ (VFC.Rn n × Obs k J) : ℤ) -
      Module.finrank ℝ (VFC.Rn r) - Module.finrank ℝ (Obs k (J \ I)) := by
    rw [Module.finrank_prod, hRn, hRn, finrank_obs, finrank_obs, hmZ]
    have h4 : ((∑ a ∈ J \ I, k a : ℕ) : ℤ) + ((∑ a ∈ I, k a : ℕ) : ℤ) =
        ((∑ a ∈ J, k a : ℕ) : ℤ) := by
      rw [← hsplit]
      push_cast
      ring
    push_cast at h4 ⊢
    linarith
  -- the Euclidean data
  have hc : y.val.1 ∈ (chartAt (VFC.Rn n) y.val.1).source := mem_chart_source _ _
  have he : y.val.1 ∈ (trivializationAt (VFC.Rn r) E y.val.1).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hz₀ : (chartAt (VFC.Rn n) y.val.1 y.val.1, y.val.2) ∈
      thickLocalDomain D J y.val.1 := by
    refine ⟨(chartAt (VFC.Rn n) y.val.1).map_source hc, ?_, ?_⟩
    · show (chartAt (VFC.Rn n) y.val.1).symm (chartAt (VFC.Rn n) y.val.1 y.val.1) ∈ _
      rw [(chartAt (VFC.Rn n) y.val.1).left_inv hc]
      exact he
    · intro a ha
      show (chartAt (VFC.Rn n) y.val.1).symm (chartAt (VFC.Rn n) y.val.1 y.val.1) ∈ _
      rw [(chartAt (VFC.Rn n) y.val.1).left_inv hc]
      exact y.property.1 a ha
  have h₀ : thickLocal s D J y.val.1 (chartAt (VFC.Rn n) y.val.1 y.val.1, y.val.2) = 0 := by
    rw [thickLocal_eq_zero_iff s D J y.val.1 _ (by
      show (chartAt (VFC.Rn n) y.val.1).symm (chartAt (VFC.Rn n) y.val.1 y.val.1) ∈ _
      rw [(chartAt (VFC.Rn n) y.val.1).left_inv hc]
      exact he)]
    show thickEq s D J ((chartAt (VFC.Rn n) y.val.1).symm (chartAt (VFC.Rn n) y.val.1 y.val.1))
      y.val.2 = 0
    rw [(chartAt (VFC.Rn n) y.val.1).left_inv hc]
    exact y.property.2
  let q : VFC.Rn n × Obs k J →L[ℝ] Obs k (J \ I) :=
    (obsAdded I J).comp (ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs k J))
  have hq : Function.Surjective q := by
    intro f
    obtain ⟨g, hg⟩ := obsAdded_surjective (k := k) I J f
    exact ⟨(0, g), hg⟩
  have hsurj : ∀ w : VFC.Rn r, ∃ v : VFC.Rn n × Obs k J, q v = 0 ∧
      fderiv ℝ (thickLocal s D J y.val.1)
        (chartAt (VFC.Rn n) y.val.1 y.val.1, y.val.2) v = w := by
    intro w
    obtain ⟨⟨v, w'⟩, hvw⟩ := hxs w
    refine ⟨(v, obsExtend I J w'), obsAdded_obsExtend I J w', ?_⟩
    have := hvert v w'
    exact this.trans hvw
  obtain ⟨e0, he0, he0q⟩ := zero_set_homeo (isOpen_thickLocalDomain D J y.val.1)
    (contDiffOn_thickLocal s D J y.val.1) hz₀ h₀ q hq hsurj m hm
  obtain ⟨Φ, hΦy, hΦ⟩ := thickChart_exists s D J y.val.1 y hc he
  have hΦy' : Φ y = ⟨(chartAt (VFC.Rn n) y.val.1 y.val.1, y.val.2), h₀⟩ :=
    Subtype.ext (hΦ y hΦy)
  refine ⟨m, hmZ, Φ.trans e0, ⟨hΦy, ?_⟩, ?_⟩
  · show Φ y ∈ e0.source
    rw [hΦy']
    exact he0
  · intro z hz a
    have hz1 : z ∈ Φ.source := hz.1
    have hz2 : Φ z ∈ e0.source := hz.2
    show (e0 (Φ z)).2 a = z.val.2 ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
    rw [he0q (Φ z) hz2, hΦ z hz1]
    rfl

end ImplicitAtlas.PhaseOne
end
