import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SourceReg

/-!
Parallel transport drops out of the `t = 0` derivative of a curve vanishing at `t = 0`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- If `T : ℝ → (V →L[ℝ] V)` is continuous at `0` and `g : ℝ → V` satisfies
`g 0 = 0` and `HasDerivAt g g' 0`, then `t ↦ T t (g t)` has derivative `T 0 g'` at `0`. -/
theorem hasDerivAt_clm_apply_of_zero {T : ℝ → (V →L[ℝ] V)} {g : ℝ → V} {g' : V}
    (hT : ContinuousAt T 0) (hg0 : g 0 = 0) (hgd : HasDerivAt g g' 0) :
    HasDerivAt (fun t : ℝ => T t (g t)) (T 0 g') 0 := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • T t (g t)) (𝓝[≠] 0) (𝓝 (T 0 g')) := by
    have hpair : Tendsto (fun t : ℝ => (T t, t⁻¹ • g t)) (𝓝[≠] 0) (𝓝 (T 0, g')) :=
      (hT.tendsto.mono_left nhdsWithin_le_nhds).prod_mk_nhds
        (by simpa [slope_def_field, hg0] using hasDerivAt_iff_tendsto_slope_zero.mp hgd)
    have h1 : Tendsto (fun t : ℝ => T t (t⁻¹ • g t)) (𝓝[≠] 0) (𝓝 (T 0 g')) :=
      (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto).comp hpair
    exact h1.congr fun t => map_smul (T t) t⁻¹ (g t)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [slope_def_field, hg0, map_zero] using hslope

/-- Parallel transport drops out of the `t = 0` derivative in any fixed chart `chartAt V x₀`
containing `x = a.u (ν z)` whenever the residual vanishes at `t = 0`. -/
theorem hasDerivAt_transport_zero {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M)
    (z : a.domain.curve.N) (v : M.U) (x₀ : X)
    (hx₀ : a.u (a.domain.curve.ν z) ∈ (chartAt V x₀).source)
    {R : ℝ → V} {g' : V} (hR0 : R 0 = 0)
    (hRd : HasDerivAt
      (fun t : ℝ => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀)
        (f.exp (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z))) (R t))
      g' 0) :
    HasDerivAt
      (fun t : ℝ => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν z))
        (f.transport (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z)) (R t)))
      g' 0 := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : FiniteDimensional ℝ V := J.ac.finite
  set x := a.u (a.domain.curve.ν z)
  set w₀ : TangentSpace 𝓘(ℝ, V) x := M.ξ v (a.domain.curve.ν z)
  have h0 : (0 : ℝ) • w₀ = 0 := zero_smul ℝ w₀
  have hξ_smul : ∀ t : ℝ, M.ξ (t • v) (a.domain.curve.ν z) = t • w₀ := fun t => by
    change (M.ξ (t • v)) (a.domain.curve.ν z) = t • w₀
    rw [map_smul]; rfl
  let path : ℝ → TangentBundle 𝓘(ℝ, V) X := fun t => ⟨x, t • w₀⟩
  let triv := trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
  have hx_base : x ∈ triv.baseSet := mem_chart_source V x
  -- Continuity of `t ↦ ⟨x, t • w₀⟩` at `0`.
  have hpath_cont : ContinuousAt path 0 := by
    let g : ℝ → X × V := fun t => (x, triv.continuousLinearMapAt ℝ x (t • w₀))
    have hg : Continuous g :=
      continuous_const.prod_mk
        ((triv.continuousLinearMapAt ℝ x).continuous.comp (continuous_id.smul continuous_const))
    have htriv : Continuous (fun t : ℝ => triv.toPartialHomeomorph.symm (g t)) :=
      triv.toPartialHomeomorph.continuousOn_symm.comp_continuous hg fun _ => by
        rw [triv.target_eq]; exact ⟨hx_base, trivial⟩
    have heq : path = fun t : ℝ => triv.toPartialHomeomorph.symm (g t) := by
      funext t
      have h1 : triv (path t) = g t := by
        ext
        · exact triv.coe_fst (by rw [triv.source_eq]; exact hx_base)
        · dsimp only [path, g]
          rw [congrFun (triv.continuousLinearMapAt_apply ℝ x) (t • w₀),
            triv.linearMapAt_def_of_mem hx_base]
          rfl
      rw [← h1]
      exact (triv.toPartialHomeomorph.left_inv (by rw [triv.source_eq]; exact hx_base)).symm
    rw [heq]
    exact htriv.continuousAt
  -- Continuity of `t ↦ f.exp x (t • w₀)` at `0`.
  have hexp_cont : ContinuousAt (fun t : ℝ => f.exp x (t • w₀)) 0 := by
    have h1 : ContinuousAt (fun r : TangentBundle 𝓘(ℝ, V) X => f.exp r.1 r.2) (path 0) := by
      simpa [path, h0] using (f.smooth x).continuousAt
    exact h1.comp hpath_cont
  -- The fixed-chart transport linear map `T_chart t : V →L[ℝ] V`.
  let T_lin : ℝ → (V →ₗ[ℝ] V) := fun t =>
    { toFun := fun u => f.transport x (t • w₀)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm ((chartAt V x) (f.exp x (t • w₀))) u)
      map_add' := fun u₁ u₂ => by simp [map_add]
      map_smul' := fun c u => by simp [map_smul] }
  let T_chart : ℝ → (V →L[ℝ] V) := fun t => (T_lin t).toContinuousLinearMap
  have hT_pt : ∀ u : V, ContinuousAt (fun t : ℝ => T_chart t u) 0 := by
    intro u
    let pair : ℝ → TangentBundle 𝓘(ℝ, V) X × V := fun t => (path t, u)
    have hpair : ContinuousAt pair 0 := hpath_cont.prod continuousAt_const
    let Φ : TangentBundle 𝓘(ℝ, V) X × V → TangentBundle 𝓘(ℝ, V) X := fun r =>
      ⟨r.1.1, f.transport r.1.1 r.1.2
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm ((chartAt V x) (f.exp r.1.1 r.1.2)) r.2)⟩
    have hsm : ContinuousAt Φ (pair 0) := by
      simpa [pair, path, Φ, h0] using (f.smoothTransport x u).continuousAt
    have hcomp : ContinuousAt (fun t : ℝ => Φ (pair t)) 0 := hsm.comp hpair
    have htriv : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, V) X => (triv p).2) (Φ (pair 0)) :=
      (continuous_snd.comp_continuousOn triv.continuousOn).continuousAt
        (triv.open_source.mem_nhds (mem_chart_source V x))
    have hres : ContinuousAt (fun t : ℝ => (triv (Φ (pair t))).2) 0 :=
      htriv.tendsto.comp hcomp.tendsto
    have hres' : ContinuousAt (fun t : ℝ => triv.symmL ℝ x (triv (Φ (pair t))).2) 0 :=
      (triv.symmL ℝ x).continuous.continuousAt.comp hres
    refine hres'.congr (Filter.Eventually.of_forall fun t => ?_)
    exact triv.symm_apply_apply_mk hx_base (T_chart t u)
  -- Expand `T_chart t` in the finite frame `M.H.frame` to get operator-norm continuity.
  have hT_cont : ContinuousAt T_chart 0 := by
    have hsum_eq : T_chart = fun t => ∑ j : Fin M.H.dim,
        ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap).smulRight
          (T_chart t (M.H.frame.symm (Pi.single j (1 : ℝ)))) := by
      funext t; ext u
      have hu : u = ∑ j : Fin M.H.dim,
          M.H.frame u j • M.H.frame.symm (Pi.single j (1 : ℝ)) := by
        have h1 : M.H.frame u =
            ∑ j : Fin M.H.dim, M.H.frame u j • (Pi.single j (1 : ℝ) : Fin M.H.dim → ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        calc u = M.H.frame.symm (M.H.frame u) := (M.H.frame.symm_apply_apply u).symm
          _ = M.H.frame.symm (∑ j : Fin M.H.dim,
                M.H.frame u j • (Pi.single j (1 : ℝ) : Fin M.H.dim → ℝ)) := by
              conv_lhs => rw [h1]
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
      conv_lhs => rw [hu]
      simp [map_sum, map_smul]
    rw [hsum_eq]
    have hterm : ∀ j : Fin M.H.dim, ContinuousAt
        (fun t : ℝ => ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap).smulRight
          (T_chart t (M.H.frame.symm (Pi.single j (1 : ℝ))))) 0 := fun j => by
      let L_j : V →L[ℝ] (V →L[ℝ] V) :=
        ContinuousLinearMap.smulRightL ℝ V V
          ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap)
      exact L_j.continuous.continuousAt.comp (hT_pt (M.H.frame.symm (Pi.single j (1 : ℝ))))
    have hfin : ∀ s : Finset (Fin M.H.dim), ContinuousAt
        (fun t : ℝ => ∑ j ∈ s,
          ((ContinuousLinearMap.proj (R := ℝ) j).comp M.H.frame.toContinuousLinearMap).smulRight
            (T_chart t (M.H.frame.symm (Pi.single j (1 : ℝ))))) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hterm a).add ih
    exact hfin Finset.univ
  -- Transition from `chartAt V x₀` to `chartAt V x`.
  let trans : V → V := (chartAt V x₀).symm.trans (chartAt V x)
  let dom : Set V := ((chartAt V x₀).symm.trans (chartAt V x)).source
  have hdom_open : IsOpen dom := ((chartAt V x₀).symm.trans (chartAt V x)).open_source
  have htrans_cd : ContDiffOn ℝ ∞ trans dom := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞)).comp
      ((contMDiffOn_chart_symm (n := ∞)).mono Set.inter_subset_left) (fun _ hv => hv.2)
  have hx_dom : chartAt V x₀ x ∈ dom :=
    ⟨(chartAt V x₀).map_source hx₀, by
      simp only [PartialHomeomorph.symm_symm, Set.mem_preimage]
      rw [(chartAt V x₀).left_inv hx₀]; exact mem_chart_source V x⟩
  let A : ℝ → (V →L[ℝ] V) := fun t => fderiv ℝ trans (chartAt V x₀ (f.exp x (t • w₀)))
  have hA_cont : ContinuousAt A 0 := by
    let cexp : ℝ → V := fun t => chartAt V x₀ (f.exp x (t • w₀))
    have h1 : ContinuousAt (fderiv ℝ trans) (cexp 0) := by
      dsimp only [cexp]; rw [h0, f.based]
      exact ((htrans_cd.fderiv_of_isOpen hdom_open (m := 0) (by simp)).continuousOn).continuousAt
        (hdom_open.mem_nhds hx_dom)
    have h2 : ContinuousAt cexp 0 := by
      have hc0 : ContinuousAt (chartAt V x₀) (f.exp x ((0 : ℝ) • w₀)) := by
        rw [h0, f.based]; exact (chartAt V x₀).continuousAt hx₀
      exact hc0.tendsto.comp hexp_cont.tendsto
    exact h1.tendsto.comp h2.tendsto
  let R₀ : ℝ → V := fun t =>
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (f.exp x (t • w₀)) (R t)
  have hR₀_0 : R₀ 0 = 0 := by simp [R₀, hR0]
  have hR₀_d : HasDerivAt R₀ g' 0 := by
    refine hRd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [R₀]; rw [hξ_smul t]
  have hRx_d : HasDerivAt (fun t : ℝ => A t (R₀ t)) (A 0 g') 0 :=
    hasDerivAt_clm_apply_of_zero hA_cont hR₀_0 hR₀_d
  have hRx_0 : A 0 (R₀ 0) = 0 := by simp [hR₀_0]
  have hTR_d : HasDerivAt (fun t : ℝ => T_chart t (A t (R₀ t))) (T_chart 0 (A 0 g')) 0 :=
    hasDerivAt_clm_apply_of_zero hT_cont hRx_0 hRx_d
  let L0 : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) x
  have hfinal : HasDerivAt (fun t : ℝ => L0 (T_chart t (A t (R₀ t)))) (L0 (T_chart 0 (A 0 g'))) 0 :=
    L0.hasFDerivAt.comp_hasDerivAt 0 hTR_d
  have hval0 : L0 (T_chart 0 (A 0 g')) = g' := by
    have hT0 : T_chart 0 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x x) := by
      ext u; dsimp only [T_chart, T_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [h0, f.identity, f.based]; rfl
    rw [hT0]
    have hA0 : A 0 = fderiv ℝ trans (chartAt V x₀ x) := by simp [A, h0, f.based]
    rw [hA0]
    have hev : (chartAt V x₀) ∘ (chartAt V x).symm ∘ trans =ᶠ[𝓝 (chartAt V x₀ x)] id := by
      filter_upwards [hdom_open.mem_nhds hx_dom] with y hy
      have hy2 : (chartAt V x₀).symm y ∈ (chartAt V x).source := hy.2
      change chartAt V x₀ ((chartAt V x).symm (chartAt V x ((chartAt V x₀).symm y))) = y
      rw [(chartAt V x).left_inv hy2, (chartAt V x₀).right_inv hy.1]
    have hd_trans : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) trans (chartAt V x₀ x) :=
      (contMDiffOn_iff_contDiffOn.mpr htrans_cd).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (hdom_open.mem_nhds hx_dom)
    have htx : trans (chartAt V x₀ x) = chartAt V x x := by
      change chartAt V x ((chartAt V x₀).symm (chartAt V x₀ x)) = chartAt V x x
      rw [(chartAt V x₀).left_inv hx₀]
    have hd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x x) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt
        ((chartAt V x).open_target.mem_nhds ((chartAt V x).map_source (mem_chart_source V x)))
    have hd_c0 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) x :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_source.mem_nhds hx₀)
    have hcomp1 := mfderiv_comp (chartAt V x₀ x) (htx.symm ▸ hd_symm) hd_trans
    have hcomp2 := mfderiv_comp (chartAt V x₀ x)
      (by simpa [htx, (chartAt V x).left_inv (mem_chart_source V x)] using hd_c0)
      ((htx.symm ▸ hd_symm).comp (chartAt V x₀ x) hd_trans)
    have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((chartAt V x₀) ∘ (chartAt V x).symm ∘ trans) (chartAt V x₀ x) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (chartAt V x₀ x)) := by
      rw [hev.mfderiv_eq, mfderiv_id]
    have hch := congrArg (fun L => L g') hid
    rw [hcomp2, hcomp1] at hch
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hch
    rw [htx, (chartAt V x).left_inv (mem_chart_source V x), mfderiv_eq_fderiv] at hch
    exact hch
  rw [hval0] at hfinal
  refine hfinal.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ t : ℝ in 𝓝 0,
      f.exp x (t • w₀) ∈ (chartAt V x).source ∩ (chartAt V x₀).source :=
    hexp_cont.preimage_mem_nhds <| by
      rw [h0, f.based]
      exact ((chartAt V x).open_source.inter (chartAt V x₀).open_source).mem_nhds
        ⟨mem_chart_source V x, hx₀⟩
  filter_upwards [hmem] with t ht
  rw [hξ_smul t]
  change L0 (f.transport x (t • w₀) (R t)) = L0 (T_chart t (A t (R₀ t)))
  congr 1
  set q := f.exp x (t • w₀)
  have hA_eq : A t (R₀ t) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) q (R t) := by
    have hev : chartAt V x =ᶠ[𝓝 q] trans ∘ chartAt V x₀ :=
      Filter.eventually_of_mem ((chartAt V x₀).open_source.mem_nhds ht.2) fun y hy => by
        change chartAt V x y = chartAt V x ((chartAt V x₀).symm (chartAt V x₀ y))
        rw [(chartAt V x₀).left_inv hy]
    have hq_dom : chartAt V x₀ q ∈ dom :=
      ⟨(chartAt V x₀).map_source ht.2, by
        simp only [PartialHomeomorph.symm_symm, Set.mem_preimage]
        rw [(chartAt V x₀).left_inv ht.2]; exact ht.1⟩
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) trans (chartAt V x₀ q) :=
      (contMDiffOn_iff_contDiffOn.mpr htrans_cd).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (hdom_open.mem_nhds hq_dom)
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_source.mem_nhds ht.2)
    have hc := mfderiv_comp q hd1 hd2
    rw [hev.mfderiv_eq]
    change A t (R₀ t) = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (trans ∘ chartAt V x₀) q) (R t)
    rw [hc]
    simp only [A, R₀, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]; rfl
  have hinv : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x q)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) q (R t)) = R t := by
    have hev : (chartAt V x).symm ∘ chartAt V x =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem ((chartAt V x).open_source.mem_nhds ht.1) fun y hy =>
        (chartAt V x).left_inv hy
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x q) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt
        ((chartAt V x).open_target.mem_nhds ((chartAt V x).map_source ht.1))
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) q :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x).open_source.mem_nhds ht.1)
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x q)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) q) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) q) := by
      rw [← mfderiv_comp q hd1 hd2, hev.mfderiv_eq, mfderiv_id]
    exact congrArg (fun L => L (R t)) hcid
  change _ = f.transport x (t • w₀)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x q) (A t (R₀ t)))
  rw [hA_eq, hinv]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
