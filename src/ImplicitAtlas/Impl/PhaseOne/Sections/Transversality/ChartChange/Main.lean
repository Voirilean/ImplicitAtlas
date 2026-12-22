import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main

/-!
# Chart change for the thickened equation at a zero

Pardon, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2) (p. 44), and
Definition 3.1.1 (vi)–(x) (pp. 31–32), in the boundaryless model with trivial covering groups.

At a zero `p = (x, e)` of the thickened equation, `thickVertical s D I p` is the derivative of
`thickLocal s D I x` (the chart and trivialization centred at `x`) at `(chartAt x x, e)`.  For
another centre `x₀` whose chart and trivialization are both defined at `x`, the two local
equations are related by `thickLocal_change`:
`thickLocal x₀ (T u, e') = g u (thickLocal x (u, e'))`, where `T = chartAt x₀ ∘ (chartAt x).symm`
and `g` is the fibre coordinate change.  Since `thickLocal x (c x, e) = 0`, differentiating gives
`D(thickLocal x₀) ∘ (DT × id) = g x ∘ D(thickLocal x)`, with `DT` onto and `g x` bijective.

## Proved here

* `thickLocal_change`: the pointwise change of chart/trivialization formula;
* `thickVertical_surjective_iff`: surjectivity of `thickVertical` at a zero is equivalent to
  surjectivity of the derivative of `thickLocal s D I x₀` at `(chartAt x₀ x, e)`.
-/

open Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- Change of base chart and trivialization for the thickened equation: reading the same equation
in the chart `chartAt x₀` and trivialization `trivializationAt x₀` instead of those centred at `x`
multiplies the value by the fibre coordinate change. -/
theorem thickLocal_change (I : Finset ι) (x x₀ : B) (u : VFC.Rn n) (e : Obs k I)
    (hc : (chartAt (VFC.Rn n) x).symm u ∈ (chartAt (VFC.Rn n) x₀).source)
    (hx : (chartAt (VFC.Rn n) x).symm u ∈ (trivializationAt (VFC.Rn r) E x).baseSet)
    (hx₀ : (chartAt (VFC.Rn n) x).symm u ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    thickLocal s D I x₀ (chartAt (VFC.Rn n) x₀ ((chartAt (VFC.Rn n) x).symm u), e) =
      (trivializationAt (VFC.Rn r) E x).coordChangeL ℝ (trivializationAt (VFC.Rn r) E x₀)
        ((chartAt (VFC.Rn n) x).symm u) (thickLocal s D I x (u, e)) := by
  have h1 : (chartAt (VFC.Rn n) x₀).symm
      (chartAt (VFC.Rn n) x₀ ((chartAt (VFC.Rn n) x).symm u)) = (chartAt (VFC.Rn n) x).symm u :=
    (chartAt (VFC.Rn n) x₀).left_inv hc
  rw [Trivialization.coordChangeL_apply _ _ ⟨hx, hx₀⟩]
  unfold thickLocal
  dsimp only
  rw [h1]
  rw [Trivialization.symm_apply_apply_mk _ hx]

/-- Surjectivity of the joint derivative of the thickened equation at a zero `p = (x, e)` does not
depend on the centre of the chart and trivialization: it holds for `thickVertical s D I p`
(centred at `x`) exactly when it holds for the derivative of `thickLocal s D I x₀` at
`(chartAt x₀ x, e)`, for any `x₀` whose chart and trivialization are defined at `x`. -/
theorem thickVertical_surjective_iff (I : Finset ι) (p : ↥(thickSpace s D I)) (x₀ : B)
    (hc : p.val.1 ∈ (chartAt (VFC.Rn n) x₀).source)
    (he : p.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    Function.Surjective (thickVertical s D I p.val) ↔
      Function.Surjective
        (fderiv ℝ (thickLocal s D I x₀) (chartAt (VFC.Rn n) x₀ p.val.1, p.val.2)) := by
  obtain ⟨⟨x, e⟩, hV, hz⟩ := p
  dsimp only at hc he hV hz ⊢
  set c := chartAt (VFC.Rn n) x with hcdef
  set d := chartAt (VFC.Rn n) x₀ with hddef
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hxf : x ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hcx : c.symm (c x) = x := c.left_inv hxc
  have hdx : d.symm (d x) = x := d.left_inv hc
  -- the two base points lie in the domains of smoothness
  have hq₀ : (c x, e) ∈ thickLocalDomain D I x := by
    refine ⟨c.map_source hxc, ?_, ?_⟩
    · show c.symm (c x) ∈ _
      rw [hcx]; exact hxf
    · intro a ha
      show c.symm (c x) ∈ _
      rw [hcx]; exact hV a ha
  have hq₁ : (d x, e) ∈ thickLocalDomain D I x₀ := by
    refine ⟨d.map_source hc, ?_, ?_⟩
    · show d.symm (d x) ∈ _
      rw [hdx]; exact he
    · intro a ha
      show d.symm (d x) ∈ _
      rw [hdx]; exact hV a ha
  have hGd : DifferentiableAt ℝ (thickLocal s D I x) (c x, e) :=
    ((contDiffOn_thickLocal s D I x).contDiffAt
      ((isOpen_thickLocalDomain D I x).mem_nhds hq₀)).differentiableAt (by simp)
  have hG'd : DifferentiableAt ℝ (thickLocal s D I x₀) (d x, e) :=
    ((contDiffOn_thickLocal s D I x₀).contDiffAt
      ((isOpen_thickLocalDomain D I x₀).mem_nhds hq₁)).differentiableAt (by simp)
  have hG0 : thickLocal s D I x (c x, e) = 0 := by
    rw [thickLocal_eq_zero_iff s D I x (c x, e) (by show c.symm (c x) ∈ _; rw [hcx]; exact hxf)]
    show thickEq s D I (c.symm (c x)) e = 0
    rw [hcx]; exact hz
  -- the base chart change `T = d ∘ c.symm` is a local diffeomorphism at `c x`
  have hci : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))
  have hdi : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ d.symm (d x) :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hc))
  have hTd : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (fun u => d (c.symm u)) (c x) := by
    have hd : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ d x :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hc)
    exact hd.comp_of_eq hci hcx
  have hT'd : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (fun v => c (d.symm v)) (d x) := by
    have hc' : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c x :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hxc)
    exact hc'.comp_of_eq hdi hdx
  have hT : HasFDerivAt (fun u => d (c.symm u)) (fderiv ℝ (fun u => d (c.symm u)) (c x)) (c x) :=
    (hTd.contDiffAt.differentiableAt h1).hasFDerivAt
  have hT' : HasFDerivAt (fun v => c (d.symm v)) (fderiv ℝ (fun v => c (d.symm v)) (d x)) (d x) :=
    (hT'd.contDiffAt.differentiableAt h1).hasFDerivAt
  have hTT' : ∀ᶠ v in 𝓝 (d x), d (c.symm (c (d.symm v))) = v := by
    have h1' : ∀ᶠ v in 𝓝 (d x), v ∈ d.target := d.open_target.mem_nhds (d.map_source hc)
    have h2' : ∀ᶠ v in 𝓝 (d x), d.symm v ∈ c.source :=
      (d.continuousAt_symm (d.map_source hc)).eventually_mem
        (c.open_source.mem_nhds (by rw [hdx]; exact hxc))
    filter_upwards [h1', h2'] with v hv1 hv2
    rw [c.left_inv hv2, d.right_inv hv1]
  have hJsurj : Function.Surjective (fderiv ℝ (fun u => d (c.symm u)) (c x)) := by
    have hT'' : HasFDerivAt (fun u => d (c.symm u)) (fderiv ℝ (fun u => d (c.symm u)) (c x))
        ((fun v => c (d.symm v)) (d x)) := by
      have : (fun v => c (d.symm v)) (d x) = c x := by
        show c (d.symm (d x)) = c x
        rw [hdx]
      rw [this]; exact hT
    have hcomp := hT''.comp (d x) hT'
    have hid : HasFDerivAt (fun v => d (c.symm (c (d.symm v))))
        (ContinuousLinearMap.id ℝ (VFC.Rn n)) (d x) :=
      (hasFDerivAt_id (d x)).congr_of_eventuallyEq hTT'
    have hu := hid.unique hcomp
    intro v
    refine ⟨fderiv ℝ (fun v => c (d.symm v)) (d x) v, ?_⟩
    have := DFunLike.congr_fun hu v
    simpa using this.symm
  have hTP : HasFDerivAt (fun q : VFC.Rn n × Obs k I => (d (c.symm q.1), q.2))
      ((fderiv ℝ (fun u => d (c.symm u)) (c x)).prodMap (ContinuousLinearMap.id ℝ (Obs k I)))
      (c x, e) :=
    HasFDerivAt.prodMap (p := (c x, e)) hT (hasFDerivAt_id e)
  have hTPq : (d (c.symm (c x)), e) = (d x, e) := by rw [hcx]
  have hG'f : HasFDerivAt (thickLocal s D I x₀) (fderiv ℝ (thickLocal s D I x₀) (d x, e))
      (d (c.symm (c x)), e) := by
    rw [hTPq]; exact hG'd.hasFDerivAt
  have hlhs := hG'f.comp (c x, e) hTP
  -- the fibre coordinate change
  have hsymm : ContMDiffAt 𝓘(ℝ, VFC.Rn n × Obs k I) 𝓘(ℝ, VFC.Rn n) ∞
      (fun q : VFC.Rn n × Obs k I => c.symm q.1) (c x, e) :=
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))).comp
      (c x, e) (contDiff_fst.contMDiff.contMDiffAt)
  have hgd : ContMDiffAt 𝓘(ℝ, VFC.Rn n × Obs k I) 𝓘(ℝ, VFC.Rn r →L[ℝ] VFC.Rn r) ∞
      (fun q : VFC.Rn n × Obs k I =>
        ((trivializationAt (VFC.Rn r) E x).coordChangeL ℝ (trivializationAt (VFC.Rn r) E x₀)
          (c.symm q.1) : VFC.Rn r →L[ℝ] VFC.Rn r)) (c x, e) := by
    refine ContMDiffAt.coordChangeL (IB := 𝓘(ℝ, VFC.Rn n)) hsymm ?_ ?_
    · show c.symm (c x) ∈ _
      rw [hcx]; exact hxf
    · show c.symm (c x) ∈ _
      rw [hcx]; exact he
  have hrhs := (hgd.contDiffAt.differentiableAt h1).hasFDerivAt.clm_apply hGd.hasFDerivAt
  have hrel : (fun q : VFC.Rn n × Obs k I => thickLocal s D I x₀ (d (c.symm q.1), q.2)) =ᶠ[𝓝 (c x, e)]
      (fun q : VFC.Rn n × Obs k I =>
        ((trivializationAt (VFC.Rn r) E x).coordChangeL ℝ (trivializationAt (VFC.Rn r) E x₀)
          (c.symm q.1) : VFC.Rn r →L[ℝ] VFC.Rn r) (thickLocal s D I x q)) := by
    have hm : d.source ∩ (trivializationAt (VFC.Rn r) E x).baseSet ∩
        (trivializationAt (VFC.Rn r) E x₀).baseSet ∈
        𝓝 ((fun q : VFC.Rn n × Obs k I => c.symm q.1) (c x, e)) := by
      show _ ∈ 𝓝 (c.symm (c x))
      rw [hcx]
      exact ((d.open_source.inter (trivializationAt (VFC.Rn r) E x).open_baseSet).inter
        (trivializationAt (VFC.Rn r) E x₀).open_baseSet).mem_nhds ⟨⟨hc, hxf⟩, he⟩
    filter_upwards [hsymm.continuousAt.eventually_mem hm] with q hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    exact thickLocal_change s D I x x₀ q.1 q.2 hq1 hq2 hq3
  have hrhs' := hrhs.congr_of_eventuallyEq hrel
  have hu := hlhs.unique hrhs'
  -- the derivative identity `D G' ∘ (DT × id) = g x ∘ D G`
  have hkey : (fderiv ℝ (thickLocal s D I x₀) (d x, e)).comp
      ((fderiv ℝ (fun u => d (c.symm u)) (c x)).prodMap (ContinuousLinearMap.id ℝ (Obs k I))) =
      ((trivializationAt (VFC.Rn r) E x).coordChangeL ℝ (trivializationAt (VFC.Rn r) E x₀)
          (c.symm (c x)) : VFC.Rn r →L[ℝ] VFC.Rn r).comp
        (fderiv ℝ (thickLocal s D I x) (c x, e)) := by
    rw [hu]
    simp only [hG0, map_zero, add_zero]
  -- assembly: `DT` is onto and `g x` is bijective
  show Function.Surjective (fderiv ℝ (thickLocal s D I x) (c x, e)) ↔
    Function.Surjective (fderiv ℝ (thickLocal s D I x₀) (d x, e))
  have hA : Function.Surjective
      ((fderiv ℝ (fun u => d (c.symm u)) (c x)).prodMap (ContinuousLinearMap.id ℝ (Obs k I))) := by
    rintro ⟨v, w⟩
    obtain ⟨u, hu⟩ := hJsurj v
    exact ⟨(u, w), by simp [hu]⟩
  have hB : Function.Bijective
      ((trivializationAt (VFC.Rn r) E x).coordChangeL ℝ (trivializationAt (VFC.Rn r) E x₀)
        (c.symm (c x)) : VFC.Rn r →L[ℝ] VFC.Rn r) := by
    rw [ContinuousLinearEquiv.coe_coe]
    exact ContinuousLinearEquiv.bijective _
  have hfun := congrArg DFunLike.coe hkey
  rw [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_comp'] at hfun
  constructor
  · intro hS
    have h2 := hB.2.comp hS
    rw [← hfun] at h2
    exact (Function.Surjective.of_comp_iff _ hA).1 h2
  · intro hS
    have h2 := hS.comp hA
    rw [hfun] at h2
    exact (Function.Surjective.of_comp_iff' hB _).1 h2

end ImplicitAtlas.PhaseOne
end
