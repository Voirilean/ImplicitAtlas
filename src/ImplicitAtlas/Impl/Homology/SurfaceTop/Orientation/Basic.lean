import Mathlib
import VirtualFundamentalClass.Specs.RelativeOrientation
import VirtualFundamentalClass.Impl.Homology.SimplexOrientationSheet
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Basic

/-!
# The complex orientation of a compact surface as a germ section

Hatcher, Theorem 3.26.  Every point `x` of a surface with a holomorphic atlas gets the chart
`φ_x`, the complex chart at `x` translated so that `0 ↦ x` and read on `ℝ²` through the basis
`(1, i)`.  The transition maps between these charts have derivative `v ↦ λ v` with `λ ≠ 0`, of
real determinant `|λ|² > 0`.  So the local generators "simplex of `φ_x`" form a germ section.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

open VFC

/-- A germ section of local generators of the second homology of `M`. -/
structure SurfaceGermBasis (M : Type) [TopologicalSpace M] : Type where
  /-- The representatives of the chosen generator at a point. -/
  value : M → (CQ M).X 2 → Prop
  /-- The representatives form a germ section over the whole surface. -/
  isSection : germSection (Set.univ : Set M) value
  /-- Every representative is a relative cycle at its point. -/
  cycle : ∀ x z, value x z → cycleOver {x} z
  /-- Every representative is a basis of the local homology at its point. -/
  basis : ∀ x z, value x z → ∀ w : (CQ M).X 2, cycleOver {x} w →
    ∃! a : ℚ, sameOver {x} (a • z) w

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The real coordinates of `ℂ` in the positively oriented basis `(1, i)`. -/
def complexPlane : ℂ ≃ₗᵢ[ℝ] Rn 2 := Complex.orthonormalBasisOneI.repr

/-- The affine identification of `ℝ²` with `ℂ` sending `0` to `c`. -/
def centredPlane (c : ℂ) : Rn 2 ≃ₜ ℂ :=
  complexPlane.symm.toHomeomorph.trans (Homeomorph.addLeft c)

/-- The chart at `x` with centre `0 ↦ x`, on `ℝ²`. -/
def centredChart (x : M) : PartialHomeomorph (Rn 2) M :=
  (centredPlane (chartAt ℂ x x)).toPartialHomeomorph.trans (chartAt ℂ x).symm

theorem centredPlane_zero (c : ℂ) : centredPlane c 0 = c := by
  change c + complexPlane.symm 0 = c
  rw [map_zero, add_zero]

theorem centredChart_apply (x : M) (v : Rn 2) :
    centredChart x v = (chartAt ℂ x).symm (chartAt ℂ x x + complexPlane.symm v) := rfl

theorem centredChart_zero (x : M) : centredChart x 0 = x := by
  rw [centredChart_apply, map_zero, add_zero]
  exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)

theorem centredChart_symm_apply (x m : M) :
    (centredChart x).symm m = complexPlane (-(chartAt ℂ x x) + chartAt ℂ x m) := rfl

theorem zero_mem_centredChart (x : M) : (0 : Rn 2) ∈ (centredChart x).source := by
  refine ⟨mem_univ _, ?_⟩
  change centredPlane (chartAt ℂ x x) 0 ∈ (chartAt ℂ x).symm.source
  rw [centredPlane_zero]
  exact mem_chart_target ℂ x

theorem mem_chart_source_of_mem_target {x m : M} (h : m ∈ (centredChart x).target) :
    m ∈ (chartAt ℂ x).source := h.1

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The transition between two charts has a nonzero complex derivative. -/
theorem transition_deriv (x y : M) (hy : y ∈ (chartAt ℂ x).source) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      HasDerivAt (fun p : ℂ => chartAt ℂ x ((chartAt ℂ y).symm p)) lam (chartAt ℂ y y) := by
  set e := chartAt ℂ x with he
  set f := chartAt ℂ y with hf
  set q := f y with hq
  have hyf : y ∈ f.source := mem_chart_source ℂ y
  have hqf : q ∈ f.target := f.map_source hyf
  have hsq : f.symm q = y := f.left_inv hyf
  set τ : ℂ → ℂ := fun p => e (f.symm p) with hτ
  set σ : ℂ → ℂ := fun p => f (e.symm p) with hσ
  have hτq : τ q = e y := congrArg e hsq
  have hsτ : e.symm (τ q) = y := by
    rw [hτq]
    exact e.left_inv hy
  have hτd : DifferentiableAt ℂ τ q := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.symm q :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hqf
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e (f.symm q) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (by rw [hsq]; exact hy)
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp q h1)
  have hσd : DifferentiableAt ℂ σ (τ q) := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm (τ q) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (by rw [hτq]; exact e.map_source hy)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (e.symm (τ q)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (by rw [hsτ]; exact hyf)
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp (τ q) h1)
  have hcomp := hσd.hasDerivAt.comp q hτd.hasDerivAt
  have hid : (σ ∘ τ) =ᶠ[𝓝 q] id := by
    have hopen : IsOpen (f.target ∩ f.symm ⁻¹' e.source) :=
      f.isOpen_inter_preimage_symm e.open_source
    have hmem : q ∈ f.target ∩ f.symm ⁻¹' e.source := by
      refine ⟨hqf, ?_⟩
      change f.symm q ∈ e.source
      rw [hsq]
      exact hy
    filter_upwards [hopen.mem_nhds hmem] with p hp
    change f (e.symm (e (f.symm p))) = p
    rw [e.left_inv hp.2, f.right_inv hp.1]
  have h1 : HasDerivAt (σ ∘ τ) 1 q := (hasDerivAt_id q).congr_of_eventuallyEq hid
  have h2 := hcomp.unique h1
  refine ⟨deriv τ q, fun h0 => ?_, hτd.hasDerivAt⟩
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

/-- The transition between two centred charts preserves the orientation of `ℝ²`. -/
theorem centredChart_transition (x y : M) (hy : y ∈ (chartAt ℂ x).source) :
    ∃ L : Rn 2 →L[ℝ] Rn 2,
      HasFDerivAt (fun v => (centredChart x).symm (centredChart y v)) L 0 ∧
      0 < LinearMap.det L.toLinearMap := by
  obtain ⟨lam, hlam, hd⟩ := transition_deriv x y hy
  set B : ℂ ≃L[ℝ] Rn 2 := complexPlane.toContinuousLinearEquiv with hB
  set N : ℂ →L[ℝ] ℂ := lam • (1 : ℂ →L[ℝ] ℂ) with hN
  set L : Rn 2 →L[ℝ] Rn 2 :=
    (B : ℂ →L[ℝ] Rn 2).comp (N.comp (B.symm : Rn 2 →L[ℝ] ℂ)) with hL
  refine ⟨L, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun v : Rn 2 => chartAt ℂ y y + B.symm v)
        (B.symm : Rn 2 →L[ℝ] ℂ) 0 :=
      (B.symm : Rn 2 →L[ℝ] ℂ).hasFDerivAt.const_add _
    have h0 : chartAt ℂ y y + B.symm 0 = chartAt ℂ y y := by rw [map_zero, add_zero]
    have h2 : HasFDerivAt (fun p : ℂ => chartAt ℂ x ((chartAt ℂ y).symm p)) N
        (chartAt ℂ y y + B.symm 0) := by
      rw [h0]
      exact hd.complexToReal_fderiv
    have h3 := (h2.comp (0 : Rn 2) h1).const_add (-(chartAt ℂ x x))
    have h4 := (B : ℂ →L[ℝ] Rn 2).hasFDerivAt.comp (0 : Rn 2) h3
    exact h4
  · have e : L.toLinearMap =
        (B.toLinearEquiv : ℂ →ₗ[ℝ] Rn 2) ∘ₗ (LinearMap.mulLeft ℝ lam) ∘ₗ
          (B.toLinearEquiv.symm : Rn 2 →ₗ[ℝ] ℂ) := by
      apply LinearMap.ext
      intro v
      rfl
    have hdet : LinearMap.det (LinearMap.mulLeft ℝ lam) = Complex.normSq lam := by
      rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
      rfl
    rw [e, LinearMap.det_conj, hdet]
    exact Complex.normSq_pos.mpr hlam

/-- **The complex orientation of a compact surface** as a germ section of local generators. -/
theorem surface_oriented_germs :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M],
      IsCompact (Set.univ : Set M) → Nonempty (SurfaceGermBasis M) := by
  intro M _ _ _ _ _ hcpt
  have : CompactSpace M := ⟨hcpt⟩
  have hrank := fun x : M =>
    surface_point_rank M x (centredChart x) (zero_mem_centredChart x) (centredChart_zero x)
  refine ⟨{ value := fun x z => atPoint z x (centredChart x) 1
            isSection := ⟨?_, ?_⟩
            cycle := fun x z h => (hrank x).2.2.1 z 1 h
            basis := fun x z h => (hrank x).2.2.2 z h }⟩
  · intro x _ z w hz
    exact (hrank x).2.1 z w 1 hz
  · intro x _
    obtain ⟨U, z, hU, hxU, hUt, hbd, hsheet⟩ :=
      simplex_orientation_sheet (X := M) 2 x (centredChart x) 1 (zero_mem_centredChart x)
        (centredChart_zero x)
    refine ⟨U, z, hU, hxU, hbd, fun y _ hy => ?_⟩
    obtain ⟨L, hL, hpos⟩ :=
      centredChart_transition x y (mem_chart_source_of_mem_target (hUt hy))
    have h := hsheet y hy (centredChart y) L (zero_mem_centredChart y) (centredChart_zero y)
      hL (ne_of_gt hpos)
    rw [if_pos hpos] at h
    exact h

end ImplicitAtlas.Impl.Homology.SurfaceTop
