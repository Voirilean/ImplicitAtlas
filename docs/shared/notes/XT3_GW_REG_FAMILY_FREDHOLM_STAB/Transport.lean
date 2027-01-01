import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-! At a zero of the residual the derivative of the parallel transported residual is the
transport of the derivative of the residual read in any fixed chart. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Transport

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- A section of the tangent bundle of a model space is differentiable when its two components
are. -/
lemma mdiff_model_section {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a r : ℝ → V) {s₀ : ℝ} (ha : DifferentiableAt ℝ a s₀) (hr : DifferentiableAt ℝ r s₀) :
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V).tangent
      (fun s => (⟨a s, r s⟩ : TangentBundle 𝓘(ℝ,V) V)) s₀ := by
  rw [mdifferentiableAt_iff]
  refine ⟨?_, ?_⟩
  · have h : ContinuousAt (fun s => ((a s, r s) : ModelProd V V)) s₀ :=
      ha.continuousAt.prod hr.continuousAt
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V)).symm.continuous.continuousAt.comp h
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id,
      differentiableWithinAt_univ]
    have heq : (extChartAt 𝓘(ℝ,V).tangent (⟨a s₀, r s₀⟩ : TangentBundle 𝓘(ℝ,V) V) ∘
        (fun s => (⟨a s, r s⟩ : TangentBundle 𝓘(ℝ,V) V)) ∘ id) = fun s => (a s, r s) := by
      funext s
      refine Prod.ext rfl ?_
      change tangentCoordChange 𝓘(ℝ,V) (a s) (a s₀) (a s) (r s) = r s
      simp [tangentCoordChange, extChartAt_model_space_eq_id]
    rw [heq]
    exact ha.prod hr

variable {I : Context} {g : G I}

theorem deriv_transport (hg : g.Good) (c x y : I.X) (hxy : (x, y) ∈ g.tube.target)
    (m : ℝ → I.X) (R : ℝ → I.V) (r' w : I.V) (hm0 : m 0 = x)
    (hx : letI := I.J.ac.manifold; x ∈ (extChartAt 𝓘(ℝ,I.V) c).source)
    (hmc : letI := I.J.ac.manifold; ContinuousAt m 0)
    (hmd : letI := I.J.ac.manifold;
      DifferentiableAt ℝ (fun s => extChartAt 𝓘(ℝ,I.V) c (m s)) 0)
    (hR0 : R 0 = 0)
    (hr : letI := I.J.ac.manifold;
      HasDerivAt (fun s =>
        (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (extChartAt 𝓘(ℝ,I.V) c) (m s) (R s) : I.V)) r' 0)
    (hw : letI := I.J.ac.manifold;
      (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (extChartAt 𝓘(ℝ,I.V) c) x w : I.V) = r') :
    HasDerivAt (fun s => g.tube.pt (m s) y (R s)) (g.tube.pt x y w) 0 := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  set φ := extChartAt 𝓘(ℝ,I.V) c with hφ
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source c
  have htgt : IsOpen φ.target := isOpen_extChartAt_target c
  have hφs : ContMDiffOn 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm c
  have hφf : ∀ z ∈ φ.source, MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ z := by
    intro z hz
    have hz' : z ∈ (chartAt I.V c).source := by rwa [hφ, extChartAt_source] at hz
    exact ((contMDiffOn_extChartAt (n := ∞)).contMDiffAt
      ((chartAt I.V c).open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  have hφsd : ∀ v ∈ φ.target, MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm v := fun v hv =>
    (hφs.contMDiffAt (htgt.mem_nhds hv)).mdifferentiableAt (by simp)
  -- the inverse of the differential of the chart
  let D : I.X → I.V → I.V := fun z v =>
    (mfderivWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target (φ z) v : I.V)
  have hDinv : ∀ z ∈ φ.source, ∀ v : I.V,
      D z (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ z v) = v := by
    intro z hz v
    have hzt : φ z ∈ φ.target := φ.map_source hz
    have hcomp : (φ.symm ∘ φ) =ᶠ[𝓝 z] id := by
      filter_upwards [hsrc.mem_nhds hz] with a ha
      exact φ.left_inv ha
    have h1 := mfderiv_comp z (hφsd _ hzt) (hφf z hz)
    rw [hcomp.mfderiv_eq, mfderiv_id] at h1
    have h2 := DFunLike.congr_fun h1 v
    change (mfderivWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target (φ z)
      (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ z v) : I.V) = v
    rw [mfderivWithin_of_isOpen htgt hzt]
    exact h2.symm
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), m s ∈ φ.source :=
    hmc.preimage_mem_nhds (hsrc.mem_nhds (by rw [hm0]; exact hx))
  -- every transported constant component is differentiable
  have hA : ∀ v : I.V, DifferentiableAt ℝ (fun s => g.tube.pt (m s) y (D (m s) v)) 0 := by
    intro v
    let S : ℝ → I.TX := fun s => tangentMapWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target
      (⟨φ (m s), v⟩ : TangentBundle 𝓘(ℝ,I.V) I.V)
    have htm : ContMDiffOn 𝓘(ℝ,I.V).tangent 𝓘(ℝ,I.V).tangent ∞
        (tangentMapWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target)
        (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
      hφs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) htgt.uniqueMDiffOn
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' φ.target :
        Set (TangentBundle 𝓘(ℝ,I.V) I.V)) :=
      htgt.preimage (FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V)))
    have h0 : (⟨φ (m 0), v⟩ : TangentBundle 𝓘(ℝ,I.V) I.V) ∈ Bundle.TotalSpace.proj ⁻¹' φ.target := by
      show φ (m 0) ∈ φ.target
      rw [hm0]
      exact φ.map_source hx
    have hsec : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,I.V).tangent
        (fun s => (⟨φ (m s), v⟩ : TangentBundle 𝓘(ℝ,I.V) I.V)) 0 :=
      mdiff_model_section (fun s => φ (m s)) (fun _ => v) hmd (differentiableAt_const v)
    have hS : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,I.V).tangent S 0 :=
      MDifferentiableAt.comp (g := tangentMapWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target)
        (f := fun s => (⟨φ (m s), v⟩ : TangentBundle 𝓘(ℝ,I.V) I.V)) 0
        ((htm.contMDiffAt (hopen.mem_nhds h0)).mdifferentiableAt (by simp)) hsec
    have hbase : (S 0).1 = x := by
      show φ.symm (φ (m 0)) = x
      rw [hm0]
      exact φ.left_inv hx
    have h := differentiableAt_pt (g := g) hg (s := S) (x₀ := y) (ξ := 0) hS (by rw [hbase]; exact hxy)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with s hs
    have hb : (S s).1 = m s := φ.left_inv hs
    show g.tube.pt (m s) y (D (m s) v) = g.tube.pt (S s).1 y (S s).2
    rw [hb]
    rfl
  let b := Module.finBasis ℝ I.V
  set r : ℝ → I.V := fun s => (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ (m s) (R s) : I.V) with hrdef
  have hr0 : r 0 = 0 := by
    show (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ (m 0) (R 0) : I.V) = 0
    rw [hR0]
    exact map_zero (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ (m 0))
  have hlin : ∀ (z : I.X) (v : I.V),
      g.tube.pt z y (D z v) = ∑ i, b.repr v i • g.tube.pt z y (D z (b i)) := by
    intro z v
    let L : I.V →ₗ[ℝ] I.V := (g.tube.pt z y).toLinearMap ∘ₗ
      (mfderivWithin 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) φ.symm φ.target (φ z) : I.V →L[ℝ] I.V).toLinearMap
    have hL : ∀ a : I.V, L a = g.tube.pt z y (D z a) := fun _ => rfl
    rw [← hL]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, hL]
  have heq : (fun s => g.tube.pt (m s) y (R s)) =ᶠ[𝓝 0]
      (fun s => ∑ i, b.repr (r s) i • g.tube.pt (m s) y (D (m s) (b i))) := by
    filter_upwards [hnear] with s hs
    have h1 : D (m s) (r s) = R s := hDinv (m s) hs (R s)
    rw [← hlin, h1]
  have hco : ∀ i, HasDerivAt (fun s => b.repr (r s) i) (b.repr r' i) 0 := by
    intro i
    have h := ((LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt
      (x := r 0)).comp_hasDerivAt (0:ℝ) hr
    exact h
  have hsum : HasDerivAt (fun s => ∑ i, b.repr (r s) i • g.tube.pt (m s) y (D (m s) (b i)))
      (∑ i, (b.repr (r 0) i • deriv (fun s => g.tube.pt (m s) y (D (m s) (b i))) 0
        + b.repr r' i • g.tube.pt (m 0) y (D (m 0) (b i)))) 0 :=
    HasDerivAt.sum fun i _ => (hco i).smul (hA (b i)).hasDerivAt
  have hval : (∑ i, (b.repr (r 0) i • deriv (fun s => g.tube.pt (m s) y (D (m s) (b i))) 0
        + b.repr r' i • g.tube.pt (m 0) y (D (m 0) (b i)))) = g.tube.pt x y w := by
    have h1 : ∀ i, b.repr (r 0) i = 0 := fun i => by rw [hr0, map_zero]; rfl
    simp only [h1, zero_smul, zero_add]
    rw [← hlin, hm0]
    have h2 : D x r' = w := by rw [← hw]; exact hDinv x hx w
    rw [h2]
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq heq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Transport
