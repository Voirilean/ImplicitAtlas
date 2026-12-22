import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ChartChange.Main

/-!
# The regular locus of a thickening is open

Pardon, arXiv:1309.2370, Definition 3.1.1 (vi) (pp. 31–32) and equation (5.3.2) (p. 44), in the
boundaryless model with trivial covering groups: the set of points of the thickening at which the
vertical derivative of the thickened equation is onto is open.

## Proved here

* `eventually_surjective_of_surjective`: surjectivity is an open condition on continuous linear
  maps between finite dimensional real normed spaces (a right inverse `S` of `A₀` makes
  `A ∘ S` a unit for `A` near `A₀`, and the units of the Banach algebra `F →L F` are open);
* `isOpen_thickRegular`: `thickRegular s D I` is open in `thickSpace s D I`.  For a regular point
  `p₀` over `x₀`, the local equation `thickLocal s D I x₀` is smooth on the open domain
  `thickLocalDomain`, so `fderiv` is continuous there; hence the derivative at the chart
  coordinate of nearby points of the thickening is still onto, and by the chart-change theorem
  `thickVertical_surjective_iff` this is the regularity of those points.
-/

open Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- Surjectivity is an open condition on continuous linear maps between finite dimensional real
normed spaces. -/
theorem eventually_surjective_of_surjective {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A₀ : E →L[ℝ] F} (h : Function.Surjective A₀) :
    ∀ᶠ A : E →L[ℝ] F in 𝓝 A₀, Function.Surjective A := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (A₀ : E →ₗ[ℝ] F)
    (LinearMap.range_eq_top.2 h)
  let S : F →L[ℝ] E := LinearMap.toContinuousLinearMap g
  have hS : A₀.comp S = ContinuousLinearMap.id ℝ F := by
    ext y
    exact LinearMap.congr_fun hg y
  have hopen : IsOpen {T : F →L[ℝ] F | IsUnit T} := Units.isOpen
  have hcont : Continuous (fun A : E →L[ℝ] F => A.comp S) :=
    continuous_id.clm_comp continuous_const
  have hmem : {A : E →L[ℝ] F | IsUnit (A.comp S)} ∈ 𝓝 A₀ :=
    (hopen.preimage hcont).mem_nhds (by
      show IsUnit (A₀.comp S)
      rw [hS]
      exact isUnit_one)
  filter_upwards [hmem] with A hA
  obtain ⟨u, hu⟩ := hA
  intro y
  refine ⟨S ((↑u⁻¹ : F →L[ℝ] F) y), ?_⟩
  have h2 : (A.comp S) * (↑u⁻¹ : F →L[ℝ] F) = 1 := by
    rw [← hu]
    exact u.mul_inv
  exact DFunLike.congr_fun h2 y

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- The regular locus of a thickening is open (Pardon, Def. 3.1.1 (vi)). -/
theorem isOpen_thickRegular (I : Finset ι) : IsOpen (thickRegular s D I) := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  set x₀ := p₀.val.1 with hx₀
  set e₀ := p₀.val.2 with he₀
  set c := chartAt (VFC.Rn n) x₀ with hcdef
  have hxc : x₀ ∈ c.source := mem_chart_source _ x₀
  have hxf : x₀ ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ x₀
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hΩ : IsOpen (thickLocalDomain D I x₀) := isOpen_thickLocalDomain D I x₀
  have hfd : ContinuousOn (fun v => fderiv ℝ (thickLocal s D I x₀) v)
      (thickLocalDomain D I x₀) :=
    (contDiffOn_thickLocal s D I x₀).continuousOn_fderiv_of_isOpen hΩ h1
  -- the base point lies in the domain of smoothness
  have hq : (c x₀, e₀) ∈ thickLocalDomain D I x₀ := by
    refine ⟨c.map_source hxc, ?_, ?_⟩
    · show c.symm (c x₀) ∈ _
      rw [c.left_inv hxc]; exact hxf
    · intro a ha
      show c.symm (c x₀) ∈ _
      rw [c.left_inv hxc]; exact p₀.property.1 a ha
  -- regularity of `p₀` is surjectivity of the local derivative at the base point
  have hsurj0 : Function.Surjective (fderiv ℝ (thickLocal s D I x₀) (c x₀, e₀)) :=
    (thickVertical_surjective_iff s D I p₀ x₀ hxc hxf).1 hp₀
  -- surjectivity persists near the base point in chart coordinates
  have hev : ∀ᶠ v in 𝓝 (c x₀, e₀), v ∈ thickLocalDomain D I x₀ ∧
      Function.Surjective (fderiv ℝ (thickLocal s D I x₀) v) := by
    have hcont := hfd.continuousAt (hΩ.mem_nhds hq)
    have h2 := Filter.Tendsto.eventually hcont (eventually_surjective_of_surjective hsurj0)
    filter_upwards [hΩ.mem_nhds hq, h2] with v hv h3 using ⟨hv, h3⟩
  -- pull back to the thickening
  have hΘ : ContinuousAt (fun q : B × Obs k I => (c q.1, q.2)) p₀.val := by
    have h3 : ContinuousAt (fun q : B × Obs k I => c q.1) p₀.val :=
      ContinuousAt.comp (g := c) (f := fun q : B × Obs k I => q.1) (x := p₀.val)
        (c.continuousAt hxc) continuous_fst.continuousAt
    exact h3.prod continuous_snd.continuousAt
  have hev2 : ∀ᶠ q in 𝓝 p₀.val, (c q.1, q.2) ∈ thickLocalDomain D I x₀ ∧
      Function.Surjective (fderiv ℝ (thickLocal s D I x₀) (c q.1, q.2)) :=
    Filter.Tendsto.eventually hΘ hev
  have hsrc : ∀ᶠ q in 𝓝 p₀.val, q.1 ∈ c.source ∧
      q.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet := by
    have hm : (Prod.fst ⁻¹' c.source ∩
        Prod.fst ⁻¹' (trivializationAt (VFC.Rn r) E x₀).baseSet : Set (B × Obs k I)) ∈
        𝓝 p₀.val :=
      ((c.open_source.inter (trivializationAt (VFC.Rn r) E x₀).open_baseSet).preimage
        continuous_fst).mem_nhds ⟨hxc, hxf⟩
    filter_upwards [hm] with q hq using hq
  have hev3 : ∀ᶠ p : ↥(thickSpace s D I) in 𝓝 p₀,
      (p.val.1 ∈ c.source ∧ p.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) ∧
      ((c p.val.1, p.val.2) ∈ thickLocalDomain D I x₀ ∧
        Function.Surjective (fderiv ℝ (thickLocal s D I x₀) (c p.val.1, p.val.2))) := by
    have hcv : Filter.Tendsto (fun p : ↥(thickSpace s D I) => p.val) (𝓝 p₀) (𝓝 p₀.val) :=
      continuous_subtype_val.continuousAt
    exact Filter.Tendsto.eventually hcv (hsrc.and hev2)
  filter_upwards [hev3] with p hp
  exact (thickVertical_surjective_iff s D I p x₀ hp.1.1 hp.1.2).2 hp.2.2

end ImplicitAtlas.PhaseOne
end
