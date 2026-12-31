import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SourceReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarDeriv

/-!
# Local codimension-2 normal equivalence and 1D moving intersection roots

For a transverse intersection point `p₀` of `a.u` with a divisor `d.D`:
1. `exists_codimTwo_equiv`: extracts a codim-2 chart `(c₀, π₀)` and a continuous linear equivalence
   `e₀ : PlaneCoord ≃L[ℝ] ℝ × ℝ` representing `d(π₀ ∘ c₀ ∘ a.u ∘ ν ∘ (H₁.coord i₀).symm)(x₀)`.
2. `vary_chart_hasStrictFDerivAt`: for any model `M`, chart `f : Chart M`, and `v : M.U`, proves
   that `(t, x) ↦ π₀ (c₀ (vary f.toCoordinates (t • v) (ν ((H₁.coord i₀).symm x))))` has a strict Fréchet
   derivative at `(0, x₀)` given by
   `dt • π₀ (d(c₀)(M.ξ v p₀)) + e₀ dx`.
3. `exists_moving_root`: applies `HasStrictFDerivAt.localInverse` to produce a `C¹` moving root
   `x_path : ℝ → PlaneCoord` with `x_path 0 = x₀`, `HasDerivAt x_path (-e₀.symm (π₀ (d(c₀)(M.ξ v p₀)))) 0`,
   and `vary f.toCoordinates (t • v) (ν ((H₁.coord i₀).symm (x_path t))) ∈ d.D.carrier` near `t = 0`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section LiftPath

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Codimension-2 adapted chart data at a transverse intersection point `p₀`. -/
structure CodimTwoPointData (H₁ : Cover a) (d : ThickeningDatum g n atlas J)
    (p₀ : a.domain.curve.C) where
  i₀ : Fin H₁.count
  hz₀_src : branchAt a.domain p₀ ∈ (H₁.coord i₀).source
  hx₀_core : H₁.coord i₀ (branchAt a.domain p₀) ∈ H₁.core i₀
  c₀ : PartialHomeomorph X V
  hc₀_atlas : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X
  hu_src : a.u p₀ ∈ c₀.source
  π₀ : V →L[ℝ] ℝ × ℝ
  hcar : ∀ y ∈ c₀.source, (y ∈ d.D.carrier ↔ π₀ (c₀ y) = 0) ∧ y ∉ d.D.bdry
  e₀ : PlaneCoord ≃L[ℝ] ℝ × ℝ
  he₀ : HasFDerivAt
    (fun x : PlaneCoord => π₀ (c₀ (a.u (a.domain.curve.ν ((H₁.coord i₀).symm x)))))
    e₀.toContinuousLinearMap (H₁.coord i₀ (branchAt a.domain p₀))

/-- Extract `CodimTwoPointData` at any non-special transverse interior intersection point `p₀`. -/
theorem exists_codimTwo_equiv (H₁ : Cover a) (d : ThickeningDatum g n atlas J)
    (p₀ : a.domain.curve.C)
    (hmem : a.u p₀ ∈ d.D.carrier) (hnbdry : a.u p₀ ∉ d.D.bdry)
    (htrans : Function.Surjective (normalDerivative d.D a.domain a.u p₀)) :
    Nonempty (CodimTwoPointData H₁ d p₀) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  obtain ⟨i₀, hz₀_src, hx₀_core⟩ := H₁.covers z₀
  set x₀ := H₁.coord i₀ z₀
  obtain ⟨c₀, hc₀_atlas, hu_src, π₀, _, hnorm_surj, hker, hcases⟩ := d.D.localModel (a.u p₀) hmem
  have hcar : ∀ y ∈ c₀.source, (y ∈ d.D.carrier ↔ π₀ (c₀ y) = 0) ∧ y ∉ d.D.bdry := by
    rcases hcases with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h
    · exact (hnbdry hb).elim
  have hc₀_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c₀ c₀.source :=
    contMDiffOn_of_mem_maximalAtlas hc₀_atlas
  have hx₀_tgt : x₀ ∈ (H₁.coord i₀).target := (H₁.coord i₀).map_source hz₀_src
  have hinv_x₀ : (H₁.coord i₀).symm x₀ = z₀ := (H₁.coord i₀).left_inv hz₀_src
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₁.coord i₀).symm x₀ :=
    (H₁.inv i₀).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H₁.coord i₀).open_target.mem_nhds hx₀_tgt)
  have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀ :=
    a.smooth.mdifferentiable (mod_cast le_top) z₀
  have hmd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u p₀) :=
    hc₀_cd.mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds hu_src)
  have hmd_π₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) π₀ (c₀ (a.u p₀)) :=
    π₀.differentiableAt.mdifferentiableAt
  have hmd_c₀' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z₀)) := by
    simpa [hνz₀] using hmd_c₀
  have hmd_π₀' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) π₀ (c₀ (a.u (a.domain.curve.ν z₀))) := by
    simpa [hνz₀] using hmd_π₀
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ)
      (fun x : PlaneCoord => π₀ (c₀ (a.u (a.domain.curve.ν ((H₁.coord i₀).symm x))))) x₀ := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c₀ ∘ (a.u ∘ a.domain.curve.ν)) z₀ :=
      hmd_c₀'.comp z₀ hmd_u
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (π₀ ∘ (c₀ ∘ (a.u ∘ a.domain.curve.ν))) z₀ :=
      hmd_π₀'.comp z₀ h1
    have h2' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (π₀ ∘ (c₀ ∘ (a.u ∘ a.domain.curve.ν)))
        ((H₁.coord i₀).symm x₀) := by
      simpa [hinv_x₀] using h2
    exact h2'.comp x₀ hmd_inv
  set L : PlaneCoord →L[ℝ] ℝ × ℝ :=
    fderiv ℝ (fun x : PlaneCoord => π₀ (c₀ (a.u (a.domain.curve.ν ((H₁.coord i₀).symm x))))) x₀
  have hL_fderiv : HasFDerivAt
      (fun x : PlaneCoord => π₀ (c₀ (a.u (a.domain.curve.ν ((H₁.coord i₀).symm x))))) L x₀ :=
    (mdifferentiableAt_iff_differentiableAt.mp hcomp_md).hasFDerivAt
  have hL_surj : Function.Surjective L := by
    have hinv_surj : Function.Surjective
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₁.coord i₀).symm x₀) := by
      have hev : (H₁.coord i₀).symm ∘ H₁.coord i₀ =ᶠ[𝓝 z₀] id :=
        Filter.eventually_of_mem ((H₁.coord i₀).open_source.mem_nhds hz₀_src)
          fun q hq => (H₁.coord i₀).left_inv hq
      have hmd_fwd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H₁.coord i₀) z₀ :=
        (H₁.smooth i₀).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
          ((H₁.coord i₀).open_source.mem_nhds hz₀_src)
      have hc := mfderiv_comp z₀ hmd_inv hmd_fwd
      have hid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((H₁.coord i₀).symm ∘ H₁.coord i₀) z₀ =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z₀) := by
        rw [hev.mfderiv_eq, mfderiv_id]
      intro w
      refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H₁.coord i₀) z₀ w, ?_⟩
      exact congrArg (fun T => T w) (hc.symm.trans hid)
    have hL_eq : L = (π₀.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z₀)))).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₁.coord i₀).symm x₀)) := by
      have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ)
          (fun x => π₀ (c₀ (a.u (a.domain.curve.ν ((H₁.coord i₀).symm x))))) x₀ = L :=
        mfderiv_eq_fderiv
      rw [← h1]
      have hc1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c₀ ∘ (a.u ∘ a.domain.curve.ν)) z₀ :=
        hmd_c₀'.comp z₀ hmd_u
      have hc12 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (π₀ ∘ (c₀ ∘ (a.u ∘ a.domain.curve.ν)))
          ((H₁.coord i₀).symm x₀) := by
        simpa [hinv_x₀] using hmd_π₀'.comp z₀ hc1
      have hc2 := mfderiv_comp x₀ hc12 hmd_inv
      have hc3 := mfderiv_comp z₀ hmd_π₀' hc1
      have hc4 := mfderiv_comp z₀ hmd_c₀' hmd_u
      have hπd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) π₀ (c₀ (a.u (a.domain.curve.ν z₀))) = π₀ := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ)
        ((π₀ ∘ (c₀ ∘ (a.u ∘ a.domain.curve.ν))) ∘ (H₁.coord i₀).symm) x₀ = _
      rw [hc2, hinv_x₀, hc3, hc4]
      dsimp only [Function.comp_apply]
      rw [hπd]
      rfl
    intro y
    obtain ⟨v, hv⟩ := hnorm_surj y
    obtain ⟨w, hw⟩ := htrans ((d.D.tangent (a.u p₀)).mkQ v)
    have hdiff : curveDerivative a.domain a.u p₀ w - v ∈ d.D.tangent (a.u p₀) :=
      (Submodule.Quotient.eq (d.D.tangent (a.u p₀))).mp hw
    rw [hker, LinearMap.mem_ker] at hdiff
    have hnw : π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u p₀) (curveDerivative a.domain a.u p₀ w)) = y := by
      have hsub : π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u p₀) (curveDerivative a.domain a.u p₀ w)) -
          π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u p₀) v) = 0 := by
        simpa [map_sub] using hdiff
      exact (sub_eq_zero.mp hsub).trans hv
    obtain ⟨dx, hdx⟩ := hinv_surj w
    refine ⟨dx, ?_⟩
    rw [hL_eq]
    change π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z₀))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H₁.coord i₀).symm x₀ dx))) = y
    rw [hdx]
    have hcd_eq : ∀ (q : a.domain.curve.C) (hq : a.domain.curve.ν z₀ = q),
        π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z₀))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀ w)) =
        π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u q)
          ((congrArg (fun x => branchTangent a.domain p₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u x)) hq) ▸
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀).toLinearMap $ w)) := by
      rintro q rfl; rfl
    exact (hcd_eq p₀ hνz₀).trans hnw
  have hfin : Module.finrank ℝ PlaneCoord = Module.finrank ℝ (ℝ × ℝ) := by
    simp [PlaneCoord, Module.finrank_fin_fun, Module.finrank_prod]
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hL_surj, hL_surj⟩
  let e₀ : PlaneCoord ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  exact ⟨⟨i₀, hz₀_src, hx₀_core, c₀, hc₀_atlas, hu_src, π₀, hcar, e₀, hL_fderiv⟩⟩

/-- Continuity of `p ↦ f.exp (c'.symm p.1) (mfderiv c'.symm p.1 p.2)` at `(q₀, 0)`. -/
theorem exp_in_chart_continuousAt {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M)
    (x₀ : X) {q₀ : V} (hq₀ : q₀ ∈ (chartAt V x₀).target) :
    ContinuousAt (fun s : V × V =>
      f.exp ((chartAt V x₀).symm s.1)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm s.1 s.2)) (q₀, 0) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V x₀
  set x := c₀.symm q₀
  let cx := chartAt V x
  let τ : V → V := fun q => cx (c₀.symm q)
  let O : Set V := c₀.target ∩ c₀.symm ⁻¹' cx.source
  have hO_open : IsOpen O := c₀.continuousOn_symm.isOpen_inter_preimage c₀.open_target cx.open_source
  have hq₀O : q₀ ∈ O := ⟨hq₀, mem_chart_source V x⟩
  have hτ_cd : ContDiffOn ℝ ∞ τ O := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).comp
      ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mono Set.inter_subset_left)
      (fun _ h => h.2)
  let r₀ : TangentBundle 𝓘(ℝ, V) X := ⟨x, 0⟩
  let coordMap : V × V → V × V := fun s => (τ s.1, fderiv ℝ τ s.1 s.2)
  have hcoord_cont : ContinuousAt coordMap (q₀, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun s : V × V => τ s.1) (q₀, 0) :=
      ContDiffAt.comp (g := τ) (f := Prod.fst) (q₀, 0)
        (hτ_cd.contDiffAt (hO_open.mem_nhds hq₀O)) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun s : V × V => fderiv ℝ τ s.1) (q₀, 0) :=
      ContDiffAt.comp (g := fderiv ℝ τ) (f := Prod.fst) (q₀, 0)
        ((hτ_cd.fderiv_of_isOpen hO_open (by simp)).contDiffAt (hO_open.mem_nhds hq₀O))
        contDiffAt_fst
    exact (h1.prod (h2.clm_apply contDiffAt_snd)).continuousAt
  have hcoord_val : coordMap (q₀, 0) = extChartAt 𝓘(ℝ, V).tangent r₀ r₀ := by
    ext
    · rfl
    · change (fderiv ℝ τ q₀) 0 =
        (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V x) (achart V x) x 0
      rw [map_zero, VectorBundleCore.coordChange_self _ _ _ (mem_chart_source V x)]
  have hcomp_cont : ContinuousAt (fun s : V × V =>
      f.exp ((extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap s)).1
        ((extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap s)).2) (q₀, 0) := by
    have h1 : ContinuousAt (fun t : TangentBundle 𝓘(ℝ, V) X => f.exp t.1 t.2) r₀ :=
      (f.smooth x).continuousAt
    have h2 : ContinuousAt (extChartAt 𝓘(ℝ, V).tangent r₀).symm
        (extChartAt 𝓘(ℝ, V).tangent r₀ r₀) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, V).tangent) r₀).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, V).tangent) r₀).mem_nhds (mem_extChartAt_target r₀))
    have h3 : ContinuousAt (fun s : V × V =>
        (extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap s)) (q₀, 0) :=
      (hcoord_val ▸ h2).comp hcoord_cont
    have hval : (extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap (q₀, 0)) = r₀ := by
      rw [hcoord_val]; exact (extChartAt 𝓘(ℝ, V).tangent r₀).left_inv (mem_extChartAt_source r₀)
    have h1' : ContinuousAt (fun t : TangentBundle 𝓘(ℝ, V) X => f.exp t.1 t.2)
        ((extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap (q₀, 0))) := by
      rwa [hval]
    exact h1'.comp (f := fun s : V × V => (extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap s)) h3
  refine hcomp_cont.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hO_open.mem_nhds hq₀O)] with s hs
  set y := c₀.symm s.1
  have hy_cx : y ∈ cx.source := hs.2
  have h1 : (extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap s) =
      ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 s.2⟩ := by
    have hr_src : (⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 s.2⟩ : TangentBundle 𝓘(ℝ, V) X) ∈
        (extChartAt 𝓘(ℝ, V).tangent r₀).source := by
      rw [extChartAt_source]
      simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
        PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      refine ⟨hy_cx, ?_⟩
      change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x ⟨y, _⟩).1 ∈ cx.source
      rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).coe_fst
        (by rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).source_eq]; exact hy_cx)]
      exact hy_cx
    have hmap : extChartAt 𝓘(ℝ, V).tangent r₀ ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 s.2⟩ =
        coordMap s := by
      have hd_c₀s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds hs.1)
      have hd_cx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cx y :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (cx.open_source.mem_nhds hy_cx)
      have hch := mfderiv_comp s.1 hd_cx hd_c₀s
      have hval : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 s.2) =
          fderiv ℝ τ s.1 s.2 := by
        simpa [τ, mfderiv_eq_fderiv] using congrArg (fun L => L s.2) hch.symm
      ext
      · rfl
      · change (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V y) (achart V x) y
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm s.1 s.2) = fderiv ℝ τ s.1 s.2
        rw [← hval]
        have hcc : (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V y) (achart V x) y =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y := by
          ext u
          have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y u =
              fderiv ℝ (cx ∘ (chartAt V y).symm) (chartAt V y y) u := by
            simp only [mfderiv, if_pos hd_cx, writtenInExtChartAt, extChartAt_model_space_eq_id,
              PartialEquiv.refl_coe, Function.id_comp, modelWithCornersSelf_coe, Set.range_id,
              fderivWithin_univ]
            rfl
          refine Eq.trans ?_ h1.symm
          simp [tangentBundleCore, achart, ContinuousLinearMap.coe_mk',
            writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp]
          rfl
        rw [hcc]; rfl
    rw [← hmap]
    exact (extChartAt 𝓘(ℝ, V).tangent r₀).left_inv hr_src
  rw [h1]

/-- For any model `M`, chart `f : Chart M`, `v : M.U`, and adapted chart `D`, the map
`(t, x) ↦ π₀ (c₀ (vary f.toCoordinates (t • v) (ν ((H₁.coord i₀).symm x))))` is strictly Fréchet differentiable
at `(0, x₀)` with derivative `dt • π₀ (d(c₀)(M.ξ v p₀)) + e₀ dx`. -/
theorem vary_chart_hasStrictFDerivAt {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U)
    {H₁ : Cover a} {d : ThickeningDatum g n atlas J} {p₀ : a.domain.curve.C}
    (D : CodimTwoPointData H₁ d p₀) :
    let z₀ := branchAt a.domain p₀
    let x₀ := H₁.coord D.i₀ z₀
    HasStrictFDerivAt
      (fun q : ℝ × PlaneCoord =>
        D.π₀ (D.c₀ (vary f.toCoordinates (q.1 • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm q.2)))))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M.ξ v p₀)))).comp
          (ContinuousLinearMap.fst ℝ ℝ PlaneCoord) +
        D.e₀.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ PlaneCoord))
      (0, x₀) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := W.symp.finite
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  set x₀ := H₁.coord D.i₀ z₀
  have hx₀_tgt : x₀ ∈ (H₁.coord D.i₀).target := (H₁.coord D.i₀).map_source D.hz₀_src
  have hinv_x₀ : (H₁.coord D.i₀).symm x₀ = z₀ := (H₁.coord D.i₀).left_inv D.hz₀_src
  obtain ⟨i', hz₀_src', hx'_core⟩ := M.H.covers z₀
  set c' := chartAt V (M.H.center i')
  have hu_c' : a.u p₀ ∈ c'.source := by
    have := M.H.fits i' (M.H.coord i' z₀) (subset_closure hx'_core)
    rwa [(M.H.coord i').left_inv hz₀_src', hνz₀] at this
  let τ : PlaneCoord → PlaneCoord := fun x => M.H.coord i' ((H₁.coord D.i₀).symm x)
  have hτ0 : τ x₀ = M.H.coord i' z₀ := by simp [τ, hinv_x₀]
  have hτ_cd : ContDiffAt ℝ ∞ τ x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H₁.coord D.i₀).symm x₀ :=
      (H₁.inv D.i₀).contMDiffAt ((H₁.coord D.i₀).open_target.mem_nhds hx₀_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (M.H.coord i') ((H₁.coord D.i₀).symm x₀) := by
      rw [hinv_x₀]
      exact (M.H.smooth i').contMDiffAt ((M.H.coord i').open_source.mem_nhds hz₀_src')
    exact (h2.comp x₀ h1).contDiffAt
  let q₀ : PlaneCoord → V := fun x => c' (a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm x)))
  have hq₀_cd : ContDiffAt ℝ ∞ q₀ x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H₁.coord D.i₀).symm x₀ :=
      (H₁.inv D.i₀).contMDiffAt ((H₁.coord D.i₀).open_target.mem_nhds hx₀_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z₀ := a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c' (a.u (a.domain.curve.ν z₀)) := by
      rw [hνz₀]
      exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).contMDiffAt
        (c'.open_source.mem_nhds hu_c')
    have h32 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (c' ∘ (a.u ∘ a.domain.curve.ν))
        ((H₁.coord D.i₀).symm x₀) := by
      rw [hinv_x₀]
      exact h3.comp z₀ h2
    exact (h32.comp x₀ h1).contDiffAt
  let ξ_loc : PlaneCoord → V := fun x =>
    M.H.frame.symm (fun j => M.H.source (M.ξ v) i' j (τ x))
  have hξ_cd : ContDiffAt ℝ 1 ξ_loc x₀ := by
    have hcomp : ContDiffAt ℝ 1 (fun x => fun j => M.H.source (M.ξ v) i' j (τ x)) x₀ :=
      contDiffAt_pi.mpr fun j => by
        have hsrc : ContDiffAt ℝ 1 (M.H.source (M.ξ v) i' j) (τ x₀) := by
          rw [hτ0]
          exact (source_contDiffOn M v i' j).contDiffAt ((M.H.isOpen i').mem_nhds hx'_core)
        exact hsrc.comp x₀ (hτ_cd.of_le (mod_cast le_top))
    exact M.H.frame.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x₀ hcomp
  let χ : V → ℝ × ℝ := fun w => D.π₀ (D.c₀ (c'.symm w))
  have hχ_cd : ContDiffAt ℝ ∞ χ (q₀ x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c'.symm (q₀ x₀) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).contMDiffAt
        (c'.open_target.mem_nhds (c'.map_source (by simpa [q₀, hinv_x₀, hνz₀] using hu_c')))
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ D.c₀ (c'.symm (q₀ x₀)) := by
      have hinv : c'.symm (q₀ x₀) = a.u p₀ := by
        dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
      rw [hinv]
      exact (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).contMDiffAt
        (D.c₀.open_source.mem_nhds D.hu_src)
    exact D.π₀.contDiff.contDiffAt.comp (q₀ x₀) (h2.comp (q₀ x₀) h1).contDiffAt
  have hq₀_tgt : q₀ x₀ ∈ c'.target := c'.map_source (by simpa [q₀, hinv_x₀, hνz₀] using hu_c')
  have hexp_cd : ContDiffAt ℝ ∞ (expChart f (M.H.center i')) (q₀ x₀, 0) :=
    expChart_contDiffAt f (M.H.center i') hq₀_tgt
  let G : ℝ × PlaneCoord → ℝ × ℝ := fun q =>
    χ (expChart f (M.H.center i') (q₀ q.2, q.1 • ξ_loc q.2))
  have hpair_cd : ContDiffAt ℝ 1 (fun q : ℝ × PlaneCoord => (q₀ q.2, q.1 • ξ_loc q.2)) (0, x₀) :=
    (hq₀_cd.of_le (mod_cast le_top) |>.comp (0, x₀) contDiffAt_snd).prod
      (contDiffAt_fst.smul (hξ_cd.comp (0, x₀) contDiffAt_snd))
  have hexp_eval : expChart f (M.H.center i') (q₀ x₀, 0) = q₀ x₀ := by
    have hinv : c'.symm (q₀ x₀) = a.u p₀ := by
      dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
    simp only [expChart, map_zero, f.based]
    change c' (c'.symm (q₀ x₀)) = q₀ x₀
    exact c'.right_inv hq₀_tgt
  have hG_cd : ContDiffAt ℝ 1 G (0, x₀) := by
    have hexp_1 : ContDiffAt ℝ 1 (expChart f (M.H.center i')) (q₀ x₀, (0 : ℝ) • ξ_loc x₀) := by
      rw [zero_smul]; exact hexp_cd.of_le (mod_cast le_top)
    have h1 := hexp_1.comp (0, x₀) hpair_cd
    have h2 : ContDiffAt ℝ 1 χ (expChart f (M.H.center i') (q₀ x₀, (0 : ℝ) • ξ_loc x₀)) := by
      rw [zero_smul, hexp_eval]; exact hχ_cd.of_le (mod_cast le_top)
    exact ContDiffAt.comp (g := χ) (f := fun q : ℝ × PlaneCoord => expChart f (M.H.center i') (q₀ q.2, q.1 • ξ_loc q.2)) (0, x₀) h2 h1
  -- Show `G` equals the target map on a neighbourhood of `(0, x₀)`.
  have hG_eq : (fun q : ℝ × PlaneCoord =>
      D.π₀ (D.c₀ (vary f.toCoordinates (q.1 • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm q.2))))) =ᶠ[𝓝 (0, x₀)] G := by
    have h_x : ∀ᶠ x in 𝓝 x₀, (H₁.coord D.i₀).symm x ∈ (M.H.coord i').source ∧
        a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm x)) ∈ c'.source := by
      have hsrc := ((H₁.inv D.i₀).continuousOn.continuousAt
        ((H₁.coord D.i₀).open_target.mem_nhds hx₀_tgt)).eventually
        ((M.H.coord i').open_source.mem_nhds (by rwa [hinv_x₀]))
      have hc's := (a.smooth.continuous.continuousAt.comp
        ((H₁.inv D.i₀).continuousOn.continuousAt ((H₁.coord D.i₀).open_target.mem_nhds hx₀_tgt))).eventually
        (c'.open_source.mem_nhds (by simpa [hinv_x₀, hνz₀] using hu_c'))
      exact hsrc.and hc's
    have h_in_c' : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, x₀),
        f.exp (c'.symm (q₀ q.2))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.2) (q.1 • ξ_loc q.2)) ∈ c'.source := by
      have hcont_exp : ContinuousAt (fun s : V × V =>
          f.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
          (q₀ x₀, (0 : ℝ) • ξ_loc x₀) := by
        rw [zero_smul]
        exact exp_in_chart_continuousAt f (M.H.center i') hq₀_tgt
      have hcont : ContinuousAt (fun q : ℝ × PlaneCoord =>
          f.exp (c'.symm (q₀ q.2))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.2) (q.1 • ξ_loc q.2))) (0, x₀) :=
        ContinuousAt.comp (f := fun q : ℝ × PlaneCoord => (q₀ q.2, q.1 • ξ_loc q.2))
          (g := fun s : V × V => f.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
          hcont_exp hpair_cd.continuousAt
      have hval : f.exp (c'.symm (q₀ x₀))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀) ((0 : ℝ) • ξ_loc x₀)) = a.u p₀ := by
        rw [zero_smul, map_zero, f.based]
        dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
      exact hcont.eventually (c'.open_source.mem_nhds (by dsimp only; rw [hval]; exact hu_c'))
    filter_upwards [continuousAt_snd.eventually h_x, h_in_c'] with q hqx hqc'
    set z := (H₁.coord D.i₀).symm q.2
    have hinv_u : c'.symm (q₀ q.2) = a.u (a.domain.curve.ν z) := c'.left_inv hqx.2
    have hξ_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.2) (q.1 • ξ_loc q.2) =
        M.ξ (q.1 • v) (a.domain.curve.ν z) := by
      have hξ_val : ξ_loc q.2 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
          (M.ξ v (a.domain.curve.ν z)) := by
        have hcomp : (fun j => M.H.source (M.ξ v) i' j (τ q.2)) =
            M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
              (M.ξ v (a.domain.curve.ν z))) := by
          ext j
          dsimp only [Cover.source, Cover.components, τ]
          rw [(M.H.coord i').left_inv hqx.1]
        dsimp only [ξ_loc]
        rw [hcomp, M.H.frame.symm_apply_apply]
      rw [map_smul, hξ_val, M.ξ.map_smul]
      congr 1
      have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
        Filter.eventually_of_mem (c'.open_source.mem_nhds hqx.2) fun r hr => c'.left_inv hr
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.2) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds (c'.map_source hqx.2))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z)) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds hqx.2)
      have hcomp_c := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (a.u (a.domain.curve.ν z)) (g := ⇑c'.symm) (f := ⇑c') hd1 hd2
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp_c
      exact congrArg (fun L => L (M.ξ v (a.domain.curve.ν z))) hcomp_c.symm
    dsimp only [G, χ, expChart]
    rw [c'.left_inv hqc']
    change D.π₀ (D.c₀ (f.exp (a.u (a.domain.curve.ν z)) (M.ξ (q.1 • v) (a.domain.curve.ν z)))) =
      D.π₀ (D.c₀ (f.exp (c'.symm (q₀ q.2))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ q.2) (q.1 • ξ_loc q.2))))
    rw [hinv_u, ← hξ_id]
    rfl
  -- Compute `fderiv ℝ G (0, x₀)` by evaluating on `(dt, 0)` and `(0, dx)`.
  have hG_strict := (hG_cd.hasStrictFDerivAt (le_refl 1)).congr_of_eventuallyEq hG_eq.symm
  set L_goal : ℝ × PlaneCoord →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M.ξ v p₀)))).comp
        (ContinuousLinearMap.fst ℝ ℝ PlaneCoord) +
      D.e₀.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ PlaneCoord)
  suffices hL_eq : fderiv ℝ G (0, x₀) = L_goal by
    rwa [hL_eq] at hG_strict
  have hfd_G := (hG_cd.differentiableAt (le_refl 1)).hasFDerivAt
  refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => ?_
  have hsplit : (dt, dx) = (dt, (0 : PlaneCoord)) + ((0 : ℝ), dx) := by ext <;> simp
  rw [hsplit, map_add, map_add]
  congr 1
  · -- Partial derivative in `t` at `(0, x₀)`:
    have hcomp := hfd_G.comp (0 : ℝ)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prod (hasFDerivAt_const (𝕜 := ℝ) x₀ (0 : ℝ)))
    have hG_t : HasFDerivAt (fun t : ℝ => G (t, x₀))
        ((fderiv ℝ χ (q₀ x₀)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ_loc x₀))) 0 := by
      have h1 : HasFDerivAt (fun t : ℝ => (q₀ x₀, t • ξ_loc x₀))
          ((0 : ℝ →L[ℝ] V).prod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ_loc x₀))) 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (q₀ x₀) (0 : ℝ)).prod
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (ξ_loc x₀))
      have h2_raw : HasFDerivAt (expChart f (M.H.center i'))
          (fderiv ℝ (expChart f (M.H.center i')) (q₀ x₀, (0 : ℝ) • ξ_loc x₀))
          (q₀ x₀, (0 : ℝ) • ξ_loc x₀) := by
        rw [zero_smul]; exact (hexp_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 := h2_raw.comp (0 : ℝ) h1
      have h3_raw : HasFDerivAt χ
          (fderiv ℝ χ (expChart f (M.H.center i') (q₀ x₀, (0 : ℝ) • ξ_loc x₀)))
          (expChart f (M.H.center i') (q₀ x₀, (0 : ℝ) • ξ_loc x₀)) := by
        rw [zero_smul, hexp_eval]; exact (hχ_cd.differentiableAt (by simp)).hasFDerivAt
      have h3 := h3_raw.comp (0 : ℝ) h2
      refine h3.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun s => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.zero_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply, zero_smul, hexp_eval,
        fderiv_expChart_zero f (M.H.center i') hq₀_tgt, zero_add]
    have hpt := congrArg (fun L => L dt) (hcomp.unique hG_t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_zero, add_zero, L_goal] at hpt ⊢
    rw [hpt, map_smul]
    congr 1
    -- Identify `fderiv ℝ χ (q₀ x₀) (ξ_loc x₀) = D.π₀ (mfderiv D.c₀ (a.u p₀) (M.ξ v p₀))`.
    have hξ0 : ξ_loc x₀ = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M.ξ v p₀) := by
      have hcomp' : (fun j => M.H.source (M.ξ v) i' j (τ x₀)) =
          M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M.ξ v p₀)) := by
        ext j
        dsimp only [Cover.source, Cover.components, τ]
        rw [hinv_x₀, (M.H.coord i').left_inv hz₀_src', hνz₀]
      dsimp only [ξ_loc]; rw [hcomp', M.H.frame.symm_apply_apply]
    have hinv_u0 : c'.symm (q₀ x₀) = a.u p₀ := by
      dsimp only [q₀]; rw [hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
    have hq₀_eq : q₀ x₀ = c' (a.u p₀) := by
      dsimp only [q₀]; rw [hinv_x₀, hνz₀]
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) :=
      (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (D.c₀.open_source.mem_nhds D.hu_src)
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds hq₀_tgt)
    have hd3 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds hu_c')
    have hch1 := mfderiv_comp (q₀ x₀) (hinv_u0.symm ▸ hd1) hd2
    have hch2 := mfderiv_comp (a.u p₀) (by rwa [← hq₀_eq]) hd3
    have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u p₀)] id :=
      Filter.eventually_of_mem (c'.open_source.mem_nhds hu_c') fun r hr => c'.left_inv hr
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (a.u p₀)) := by
      rw [hq₀_eq, ← hch2, hev.mfderiv_eq, mfderiv_id]
    have hfd_χ : fderiv ℝ χ (q₀ x₀) =
        D.π₀.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D.c₀ ∘ c'.symm) (q₀ x₀)) := by
      have hd_cc : DifferentiableAt ℝ (D.c₀ ∘ c'.symm) (q₀ x₀) :=
        mdifferentiableAt_iff_differentiableAt.mp ((hinv_u0.symm ▸ hd1).comp (q₀ x₀) hd2)
      have hcomp_π := D.π₀.hasFDerivAt.comp (q₀ x₀) hd_cc.hasFDerivAt
      change fderiv ℝ (⇑D.π₀ ∘ (↑D.c₀ ∘ ↑c'.symm)) (q₀ x₀) = _
      rw [hcomp_π.fderiv, mfderiv_eq_fderiv]
    have hback : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀) (M.ξ v p₀)) = M.ξ v p₀ := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L => L (M.ξ v p₀)) hcid
    rw [hfd_χ, hξ0, ContinuousLinearMap.comp_apply, hch1]
    change D.π₀ ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (c'.symm (q₀ x₀)))
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ x₀))
        ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u p₀)) (M.ξ v p₀)))) = _
    rw [hback, hinv_u0]
  · -- Partial derivative in `x` at `(0, x₀)`:
    have hcomp := hG_strict.hasFDerivAt.comp x₀
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).prod (hasFDerivAt_id (𝕜 := ℝ) x₀))
    have hcomp' : HasFDerivAt
        (fun x : PlaneCoord =>
          D.π₀ (D.c₀ (a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm x)))))
        ((fderiv ℝ G (0, x₀)).comp ((0 : PlaneCoord →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PlaneCoord)))
        x₀ := by
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [vary, zero_smul, map_zero, f.based]
    have hpt := congrArg (fun L => L dx) (hcomp'.unique D.he₀)
    simpa [L_goal] using hpt

/-- Build a `C¹` moving intersection root `x_path : ℝ → PlaneCoord` near `t = 0` for any
model `M`, chart `f : Chart M`, and direction `v : M.U`. -/
theorem exists_moving_root {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U)
    {H₁ : Cover a} {d : ThickeningDatum g n atlas J} {p₀ : a.domain.curve.C}
    (D : CodimTwoPointData H₁ d p₀) (hmem : a.u p₀ ∈ d.D.carrier) :
    let z₀ := branchAt a.domain p₀
    let x₀ := H₁.coord D.i₀ z₀
    ∃ x_path : ℝ → PlaneCoord,
      x_path 0 = x₀ ∧
      HasDerivAt x_path
        (-D.e₀.symm (D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M.ξ v p₀)))) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        vary f.toCoordinates (t • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t))) ∈ d.D.carrier := by
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  set x₀ := H₁.coord D.i₀ z₀
  have hinv_x₀ : (H₁.coord D.i₀).symm x₀ = z₀ := (H₁.coord D.i₀).left_inv D.hz₀_src
  set u₀ : PlaneCoord := D.e₀.symm (D.π₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) D.c₀ (a.u p₀) (M.ξ v p₀)))
  let Φ : ℝ × PlaneCoord → ℝ × PlaneCoord := fun q =>
    (q.1, D.e₀.symm (D.π₀ (D.c₀ (vary f.toCoordinates (q.1 • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm q.2))))))
  let L_equiv : (ℝ × PlaneCoord) ≃L[ℝ] (ℝ × PlaneCoord) :=
    { toFun := fun q => (q.1, q.1 • u₀ + q.2)
      invFun := fun q => (q.1, q.2 - q.1 • u₀)
      left_inv := fun ⟨t, x⟩ => by ext <;> simp
      right_inv := fun ⟨t, y⟩ => by ext <;> simp
      map_add' := fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ => by ext <;> simp [add_smul]; abel
      map_smul' := fun c ⟨t, x⟩ => by ext <;> simp [mul_smul, smul_add]
      continuous_toFun := continuous_fst.prod_mk ((continuous_fst.smul continuous_const).add continuous_snd)
      continuous_invFun := continuous_fst.prod_mk (continuous_snd.sub (continuous_fst.smul continuous_const)) }
  have hΦ_strict : HasStrictFDerivAt Φ L_equiv.toContinuousLinearMap (0, x₀) := by
    have h2 := D.e₀.symm.hasStrictFDerivAt.comp (0, x₀) (vary_chart_hasStrictFDerivAt M f v D)
    have hpair := hasStrictFDerivAt_fst.prod h2
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => Prod.ext ?_ ?_
    · rfl
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.one_apply, map_add, map_smul, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
  have hΦ0 : Φ (0, x₀) = (0, 0) := by
    ext
    · rfl
    · dsimp only [Φ]
      rw [zero_smul, hinv_x₀, hνz₀]
      have hvar : vary f.toCoordinates (0 : M.U) p₀ = a.u p₀ := by simp [vary, map_zero, f.based]
      rw [hvar, (D.hcar (a.u p₀) D.hu_src).1.mp hmem, map_zero]
  let Ψ := hΦ_strict.localInverse Φ L_equiv (0, x₀)
  let x_path : ℝ → PlaneCoord := fun t => (Ψ (t, 0)).2
  have hx0 : x_path 0 = x₀ := by
    dsimp only [x_path, Ψ]
    have h := hΦ_strict.localInverse_apply_image (f := Φ) (f' := L_equiv) (a := (0, x₀))
    rw [hΦ0] at h
    exact congrArg Prod.snd h
  have hx_deriv : HasDerivAt x_path (-u₀) 0 := by
    have hΨ_fd := hΦ_strict.to_localInverse
    rw [hΦ0] at hΨ_fd
    have hcomp := (hasStrictFDerivAt_snd.comp (0, (0 : PlaneCoord)) hΨ_fd).hasFDerivAt.comp (0 : ℝ)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : PlaneCoord) (0 : ℝ)))
    have h1 := hcomp.hasDerivAt
    have hval : (L_equiv.symm (1, 0)).2 = -u₀ := by
      change (0 : PlaneCoord) - (1 : ℝ) • u₀ = -u₀
      simp
    exact hval ▸ h1
  have h_in_D : ∀ᶠ t in 𝓝 (0 : ℝ),
      vary f.toCoordinates (t • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t))) ∈ d.D.carrier := by
    have h_right := hΦ_strict.eventually_right_inverse
    rw [hΦ0] at h_right
    have hpair_cont : ContinuousAt (fun t : ℝ => (t, (0 : PlaneCoord))) 0 :=
      continuousAt_id.prod continuousAt_const
    have hΦ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (Ψ (t, 0)) = (t, 0) :=
      hpair_cont.eventually h_right
    -- Also `vary f.toCoordinates (t • v) (ν ((H₁.coord D.i₀).symm (x_path t))) ∈ D.c₀.source` near `t = 0`.
    have h_in_c₀ : ∀ᶠ t in 𝓝 (0 : ℝ),
        vary f.toCoordinates (t • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t))) ∈ D.c₀.source := by
      -- Since `Φ` is continuous at `(0, x₀)` via `vary_chart`, we use `exp_in_chart_continuousAt` at `a.u p₀`.
      obtain ⟨i', hz₀_src', hx'_core⟩ := M.H.covers z₀
      set c' := chartAt V (M.H.center i')
      have hu_c' : a.u p₀ ∈ c'.source := by
        have := M.H.fits i' (M.H.coord i' z₀) (subset_closure hx'_core)
        rwa [(M.H.coord i').left_inv hz₀_src', hνz₀] at this
      haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
      haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
      have hx₀_tgt : x₀ ∈ (H₁.coord D.i₀).target := (H₁.coord D.i₀).map_source D.hz₀_src
      let τ : PlaneCoord → PlaneCoord := fun x => M.H.coord i' ((H₁.coord D.i₀).symm x)
      let q₀ : PlaneCoord → V := fun x => c' (a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm x)))
      let ξ_loc : PlaneCoord → V := fun x =>
        M.H.frame.symm (fun j => M.H.source (M.ξ v) i' j (τ x))
      have h_x_cont : ContinuousAt x_path 0 := hx_deriv.continuousAt
      have h_inv_cont : ContinuousAt (fun t => (H₁.coord D.i₀).symm (x_path t)) 0 :=
        ((H₁.inv D.i₀).continuousOn.continuousAt
          ((H₁.coord D.i₀).open_target.mem_nhds (hx0.symm ▸ hx₀_tgt))).comp h_x_cont
      have h_q₀_cont : ContinuousAt (fun t => q₀ (x_path t)) 0 := by
        have hu_cont : ContinuousAt (fun t => a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t)))) 0 :=
          a.smooth.continuous.continuousAt.comp h_inv_cont
        exact (c'.continuousOn.continuousAt (c'.open_source.mem_nhds
          (by simpa [hx0, hinv_x₀, hνz₀] using hu_c'))).comp hu_cont
      have h_ξ_cont : ContinuousAt (fun t => t • ξ_loc (x_path t)) 0 := by
        have hτ_cont : ContinuousAt (fun t => τ (x_path t)) 0 :=
          ((M.H.smooth i').continuousOn.continuousAt
            ((M.H.coord i').open_source.mem_nhds (by simpa [hx0, hinv_x₀] using hz₀_src'))).comp h_inv_cont
        have hcomp : ContinuousAt (fun t => fun j => M.H.source (M.ξ v) i' j (τ (x_path t))) 0 :=
          continuousAt_pi.mpr fun j =>
            ((source_contDiffOn M v i' j).continuousOn.continuousAt
              ((M.H.isOpen i').mem_nhds (by simpa [τ, hx0, hinv_x₀] using hx'_core))).comp hτ_cont
        exact continuousAt_id.smul (M.H.frame.symm.continuous.continuousAt.comp hcomp)
      have hq₀_tgt : q₀ (x_path 0) ∈ c'.target :=
        c'.map_source (by simpa [q₀, hx0, hinv_x₀, hνz₀] using hu_c')
      have hexp_cont : ContinuousAt (fun t : ℝ =>
          f.exp (c'.symm (q₀ (x_path t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ (x_path t)) (t • ξ_loc (x_path t)))) 0 := by
        have hce : ContinuousAt (fun s : V × V =>
            f.exp (c'.symm s.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm s.1 s.2))
            (q₀ (x_path 0), (0 : ℝ) • ξ_loc (x_path 0)) := by
          rw [zero_smul]
          exact exp_in_chart_continuousAt f (M.H.center i') hq₀_tgt
        exact hce.comp (f := fun t : ℝ => (q₀ (x_path t), t • ξ_loc (x_path t)))
          (h_q₀_cont.prod h_ξ_cont)
      have hval0 : f.exp (c'.symm (q₀ (x_path 0)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ (x_path 0)) ((0 : ℝ) • ξ_loc (x_path 0))) = a.u p₀ := by
        rw [zero_smul, map_zero, f.based]
        dsimp only [q₀]; rw [hx0, hinv_x₀, hνz₀]; exact c'.left_inv hu_c'
      have h_ev1 : ∀ᶠ t in 𝓝 (0 : ℝ),
          f.exp (c'.symm (q₀ (x_path t)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ (x_path t)) (t • ξ_loc (x_path t))) ∈ D.c₀.source :=
        hexp_cont.eventually (D.c₀.open_source.mem_nhds (by dsimp only; rw [hval0]; exact D.hu_src))
      have h_ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), (H₁.coord D.i₀).symm (x_path t) ∈ (M.H.coord i').source ∧
          a.u (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t))) ∈ c'.source := by
        have h1 := h_inv_cont.eventually ((M.H.coord i').open_source.mem_nhds (by simpa [hx0, hinv_x₀] using hz₀_src'))
        have h2 := (a.smooth.continuous.continuousAt.comp h_inv_cont).eventually
          (c'.open_source.mem_nhds (by simpa [hx0, hinv_x₀, hνz₀] using hu_c'))
        exact h1.and h2
      filter_upwards [h_ev1, h_ev2] with t ht1 ht2
      set z := (H₁.coord D.i₀).symm (x_path t)
      have hinv_u : c'.symm (q₀ (x_path t)) = a.u (a.domain.curve.ν z) := c'.left_inv ht2.2
      have hξ_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ (x_path t)) (t • ξ_loc (x_path t)) =
          M.ξ (t • v) (a.domain.curve.ν z) := by
        have hξ_val : ξ_loc (x_path t) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
            (M.ξ v (a.domain.curve.ν z)) := by
          have hcomp : (fun j => M.H.source (M.ξ v) i' j (τ (x_path t))) =
              M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z))
                (M.ξ v (a.domain.curve.ν z))) := by
            ext j; dsimp only [Cover.source, Cover.components, τ]
            rw [(M.H.coord i').left_inv ht2.1]
          dsimp only [ξ_loc]; rw [hcomp, M.H.frame.symm_apply_apply]
        rw [map_smul, hξ_val, M.ξ.map_smul]
        congr 1
        have hev : c'.symm ∘ c' =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
          Filter.eventually_of_mem (c'.open_source.mem_nhds ht2.2) fun r hr => c'.left_inv hr
        have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c'.symm (q₀ (x_path t)) :=
          (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
            (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds (c'.map_source ht2.2))
        have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c' (a.u (a.domain.curve.ν z)) :=
          (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
            (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds ht2.2)
        have hcomp_c := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
          (a.u (a.domain.curve.ν z)) (g := ⇑c'.symm) (f := ⇑c') hd1 hd2
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp_c
        exact congrArg (fun L => L (M.ξ v (a.domain.curve.ν z))) hcomp_c.symm
      rw [vary, ← hinv_u, ← hξ_id]
      exact ht1
    filter_upwards [hΦ_eq, h_in_c₀] with t ht ht_c₀
    have hfst : (Ψ (t, 0)).1 = t := congrArg Prod.fst ht
    have hsnd : D.e₀.symm (D.π₀ (D.c₀ (vary f.toCoordinates ((Ψ (t, 0)).1 • v)
        (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t)))))) = 0 := congrArg Prod.snd ht
    rw [hfst] at hsnd
    have hzero : D.π₀ (D.c₀ (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H₁.coord D.i₀).symm (x_path t))))) = 0 :=
      D.e₀.symm.injective (hsnd.trans (map_zero _).symm)
    exact (D.hcar _ ht_c₀).1.mpr hzero
  exact ⟨x_path, hx0, hx_deriv, h_in_D⟩

end LiftPath

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
