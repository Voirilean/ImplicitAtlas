import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarDeriv

/-! Derivative at `t = 0` of `normalizedDbar` along an arbitrary `C²` family of maps. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.FamilyDbar

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

/-- Mixed derivative of a `C²` one-parameter family at `t = 0`. -/
lemma slice_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℝ → E → F) (y : E) (h : ContDiffAt ℝ 2 (fun q : ℝ × E => U q.1 q.2) (0, y))
    (ζ : E → F) (hζ : ∀ᶠ x in 𝓝 y, HasDerivAt (fun t => U t x) (ζ x) 0) :
    ContDiffAt ℝ 1 ζ y ∧ ∀ w, HasDerivAt (fun t => fderiv ℝ (U t) y w) (fderiv ℝ ζ y w) 0 := by
  set G : ℝ × E → F := fun q => U q.1 q.2 with hG
  obtain ⟨O, hO, hcd⟩ := h.contDiffOn (m := (2 : ℕ)) (le_refl _) (by simp)
  have hOi : IsOpen (interior O) := isOpen_interior
  have hmem : interior O ∈ 𝓝 ((0 : ℝ), y) := interior_mem_nhds.mpr hO
  have hcdi : ContDiffOn ℝ 2 G (interior O) := hcd.mono interior_subset
  have hdiff : ∀ q ∈ interior O, HasFDerivAt G (fderiv ℝ G q) q := fun q hq =>
    ((hcdi.contDiffAt (hOi.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hdG : ContDiffAt ℝ 1 (fderiv ℝ G) (0, y) :=
    (hcdi.fderiv_of_isOpen hOi (by norm_num)).contDiffAt hmem
  have hx_mem : ∀ᶠ x in 𝓝 y, ((0 : ℝ), x) ∈ interior O :=
    (continuousAt_const.prod continuousAt_id : ContinuousAt (fun x : E => ((0 : ℝ), x)) y).preimage_mem_nhds
      hmem
  set Z : E → F := fun x => fderiv ℝ G (0, x) (1, 0) with hZ
  have hZeq : ζ =ᶠ[𝓝 y] Z := by
    filter_upwards [hζ, hx_mem] with x hx hxO
    have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) x)
    have h2 := (hdiff (0, x) hxO).comp_hasDerivAt (0 : ℝ) h1
    exact hx.unique h2
  have hZcd : ContDiffAt ℝ 1 Z y := by
    have h1 : ContDiffAt ℝ 1 (fun x : E => fderiv ℝ G (0, x)) y :=
      hdG.comp y (contDiffAt_const.prod contDiffAt_id)
    exact h1.clm_apply contDiffAt_const
  refine ⟨hZcd.congr_of_eventuallyEq hZeq, fun w => ?_⟩
  have hsec : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, y)) (0, y) :=
    (hdG.differentiableAt (by simp)).hasFDerivAt
  have ht_mem : ∀ᶠ t : ℝ in 𝓝 0, (t, y) ∈ interior O :=
    (continuousAt_id.prod continuousAt_const : ContinuousAt (fun t : ℝ => (t, y)) 0).preimage_mem_nhds
      hmem
  have hslice : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (U t) y w = fderiv ℝ G (t, y) (0, w) := by
    filter_upwards [ht_mem] with t ht
    have hin : HasFDerivAt (fun x : E => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
      (hasFDerivAt_const t y).prod (hasFDerivAt_id y)
    have h1 : HasFDerivAt (U t) ((fderiv ℝ G (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (hdiff (t, y) ht).comp y hin
    rw [h1.fderiv]
    rfl
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (t, y)) (fderiv ℝ (fderiv ℝ G) (0, y) (1, 0)) 0 :=
    hsec.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y))
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ G (t, y) (0, w))
      (fderiv ℝ (fderiv ℝ G) (0, y) (1, 0) (0, w)) 0 := by
    have h3 := h1.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), w))
    simpa using h3
  have hsym : fderiv ℝ (fderiv ℝ G) (0, y) (1, 0) (0, w) =
      fderiv ℝ (fderiv ℝ G) (0, y) (0, w) (1, 0) :=
    h.isSymmSndFDerivAt (by norm_num) (1, 0) (0, w)
  have hZd : fderiv ℝ Z y w = fderiv ℝ (fderiv ℝ G) (0, y) (0, w) (1, 0) := by
    have hin : HasFDerivAt (fun x : E => ((0 : ℝ), x)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
      (hasFDerivAt_const (0 : ℝ) y).prod (hasFDerivAt_id y)
    have h4 : HasFDerivAt (fun x : E => fderiv ℝ G (0, x))
        ((fderiv ℝ (fderiv ℝ G) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := hsec.comp y hin
    have h5 := h4.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) y)
    have h6 : fderiv ℝ Z y = _ := h5.fderiv
    rw [h6]
    simp
  have hfin : fderiv ℝ ζ y w = fderiv ℝ (fderiv ℝ G) (0, y) (1, 0) (0, w) := by
    rw [hZeq.fderiv_eq, hZd, hsym]
  rw [hfin]
  exact h2.congr_of_eventuallyEq hslice

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

set_option maxHeartbeats 800000 in
/-- Derivative of the chart expression of `normalizedDbar` along any `C²` family through `a.u`. -/
theorem hasDerivAt_normalizedDbar_family (H : Cover a) (i : Fin H.count)
    (m : ℝ → a.domain.curve.C → X) (hm0 : m 0 = a.u)
    {y : PlaneCoord} (hy : y ∈ chartDomain H i)
    (hm : ContDiffAt ℝ 2 (fun q : ℝ × PlaneCoord =>
      chartAt V (H.center i) (m q.1 (a.domain.curve.ν ((H.coord i).symm q.2)))) (0, y))
    (hsrc : ∀ᶠ q in 𝓝 ((0 : ℝ), y),
      m q.1 (a.domain.curve.ν ((H.coord i).symm q.2)) ∈ (chartAt V (H.center i)).source)
    (ζ : PlaneCoord → V)
    (hζ : ∀ᶠ x in 𝓝 y, HasDerivAt
      (fun t => chartAt V (H.center i) (m t (a.domain.curve.ν ((H.coord i).symm x)))) (ζ x) 0) :
    HasDerivAt
      (fun t : ℝ => H.frame
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
          (m t (a.domain.curve.ν ((H.coord i).symm y)))
          (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (m t) ((H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))))
      ((dbarOp H i).applySmooth (fun x j => H.frame (ζ x) j) y) 0 := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V (H.center i)
  set z := (H.coord i).symm y with hz
  set U₀ := baseChartMap H i
  have hU₀_at : ContDiffAt ℝ ∞ U₀ y :=
    (baseChartMap_contDiffOn H i).contDiffAt ((isOpen_chartDomain H i).mem_nhds hy)
  have hq₀ : U₀ y ∈ c₀.target := baseChartMap_mapsTo H i hy
  let u_src : PlaneCoord → Fin H.dim → ℝ := fun x j => H.frame (ζ x) j
  let ξ_V : PlaneCoord → V := fun x => H.frame.symm (u_src x)
  have hξζ : ξ_V = ζ := by
    funext x
    exact H.frame.symm_apply_apply (ζ x)
  let U_chart : ℝ → PlaneCoord → V := fun t x =>
    c₀ (m t (a.domain.curve.ν ((H.coord i).symm x)))
  obtain ⟨hζ_cd, hDζ⟩ := slice_deriv U_chart y hm ζ hζ
  have hξ_cd : ContDiffAt ℝ 1 ξ_V y := by rw [hξζ]; exact hζ_cd
  have hu_cd : ContDiffAt ℝ 1 u_src y :=
    H.frame.toContinuousLinearMap.contDiff.contDiffAt.comp y hζ_cd
  have hU_y_deriv : HasDerivAt (fun t : ℝ => U_chart t y) (ξ_V y) 0 := by
    rw [hξζ]; exact hζ.self_of_nhds
  have hDU_deriv : ∀ w : PlaneCoord,
      HasDerivAt (fun t : ℝ => fderiv ℝ (U_chart t) y w) (fderiv ℝ ξ_V y w) 0 := by
    intro w; rw [hξζ]; exact hDζ w
  -- (C) Derivative of `t ↦ JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y))`.
  have hJ_deriv : HasDerivAt
      (fun t : ℝ => JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y)))
      ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
        JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y))) 0 := by
    have hd_J : HasFDerivAt (JChart J (H.center i))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y)) (U₀ y) :=
      (((JChart_contDiffOn H (H.center i)).contDiffAt
        (c₀.open_target.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    have hU0 : U_chart 0 y = U₀ y := by
      simp [U_chart, U₀, baseChartMap, hm0, c₀]
    have hd_J' : HasFDerivAt (JChart J (H.center i))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y)) (U_chart 0 y) := by
      simpa [hU0] using hd_J
    have hJt : HasDerivAt (fun t : ℝ => JChart J (H.center i) (U_chart t y))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) 0 :=
      by simpa [Function.comp_def] using hd_J'.comp_hasDerivAt (0 : ℝ) hU_y_deriv
    have hDU0 : fderiv ℝ (U_chart 0) y (jCoord H i y) = fderiv ℝ U₀ y (jCoord H i y) := by
      have hev : U_chart 0 =ᶠ[𝓝 y] U₀ :=
        Filter.Eventually.of_forall fun x => by simp [U_chart, U₀, baseChartMap, hm0, c₀]
      rw [hev.fderiv_eq]
    have hclm := hJt.clm_apply (hDU_deriv (jCoord H i y))
    simpa [hU0, hDU0] using hclm
  -- Combine (B) for `planeDir 0` and (C), scale by `1/2`, and apply `H.frame`.
  have hcomb : HasDerivAt
      (fun t : ℝ => H.frame ((1 / 2 : ℝ) • (fderiv ℝ (U_chart t) y (planeDir 0) +
        JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y)))))
      (H.frame ((1 / 2 : ℝ) • (fderiv ℝ ξ_V y (planeDir 0) +
        ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
          JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y)))))) 0 := by
    have h1 := ((hDU_deriv (planeDir 0)).add hJ_deriv).const_smul (1 / 2 : ℝ)
    exact H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  -- Identify the derivative value with `(dbarOp H i).applySmooth u_src y`.
  have hval_eq : H.frame ((1 / 2 : ℝ) • (fderiv ℝ ξ_V y (planeDir 0) +
      ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
        JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y))))) =
      (dbarOp H i).applySmooth u_src y := by
    have hframe_d : ∀ w : PlaneCoord, H.frame (fderiv ℝ ξ_V y w) = fderiv ℝ u_src y w := by
      intro w
      have h1 : fderiv ℝ ξ_V y = H.frame.symm.toContinuousLinearMap.comp (fderiv ℝ u_src y) :=
        (H.frame.symm.toContinuousLinearMap.hasFDerivAt.comp y
          (hu_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h1]
      exact H.frame.apply_symm_apply _
    have hbasis : ∀ v' : V,
        v' = ∑ k : Fin H.dim, H.frame v' k • H.frame.symm (Pi.single k (1 : ℝ)) := by
      intro v'
      have hfv : H.frame v' =
          ∑ k : Fin H.dim, H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc v' = H.frame.symm (H.frame v') := (H.frame.symm_apply_apply v').symm
        _ = H.frame.symm (∑ k : Fin H.dim,
              H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ)) := by conv_lhs => rw [hfv]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    have hJmul : ∀ v' : V,
        H.frame (JChart J (H.center i) (U₀ y) v') = (JMat H i y).mulVec (H.frame v') := by
      intro v'
      ext j
      conv_lhs => rw [hbasis v']
      simp [map_sum, map_smul, Finset.sum_apply, Matrix.mulVec, dotProduct, JMat, mul_comm, U₀]
    have hj_decomp : jCoord H i y =
        jCoord H i y 0 • planeDir 0 + jCoord H i y 1 • planeDir 1 := by
      ext d; fin_cases d <;> simp [planeDir]
    have hBmul : H.frame ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y))
        (fderiv ℝ U₀ y (jCoord H i y))) =
        (2 : ℝ) • ((dbarOp H i).B y).mulVec (u_src y) := by
      ext j
      have hξ_exp : ξ_V y = ∑ k : Fin H.dim, u_src y k • H.frame.symm (Pi.single k (1 : ℝ)) := by
        simpa [ξ_V, H.frame.apply_symm_apply] using hbasis (ξ_V y)
      conv_lhs => rw [hξ_exp]
      simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dbarOp, U₀]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    ext j
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hframe_d, hJmul, hBmul]
    rw [hj_decomp, map_add, map_smul, map_smul]
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Fin.sum_univ_two, dbarOp,
      ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Pi.add_apply, Pi.smul_apply,
      Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [hval_eq] at hcomb
  -- Show the expression agrees with `normalizedDbar` in `chartAt V (H.center i)` for `t` near `0`.
  refine hcomb.congr_of_eventuallyEq ?_
  obtain ⟨O, hO, hcd⟩ := hm.contDiffOn (m := (1 : ℕ)) (by norm_num) (by simp)
  have ht_diff : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (U_chart t) y := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t, y) ∈ interior O :=
      (continuousAt_id.prod continuousAt_const : ContinuousAt (fun t : ℝ => (t, y)) 0).preimage_mem_nhds
        (interior_mem_nhds.mpr hO)
    filter_upwards [hmem] with t ht
    have h1 : DifferentiableAt ℝ (fun q : ℝ × PlaneCoord => U_chart q.1 q.2) (t, y) :=
      ((hcd.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt
        (by simp)
    exact h1.comp y ((differentiableAt_const t).prod differentiableAt_id)
  have ht_near : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ x in 𝓝 y,
      m t (a.domain.curve.ν ((H.coord i).symm x)) ∈ c₀.source := by
    have h1 := hsrc
    rw [nhds_prod_eq] at h1
    exact h1.curry
  filter_upwards [ht_diff, ht_near] with t ht_d ht_n
  have ht_s : m t (a.domain.curve.ν z) ∈ c₀.source := ht_n.self_of_nhds
  congr 1
  set u_t := m t
  have hzsrc : z ∈ (H.coord i).source := (H.coord i).map_target hy.1
  have hzy : H.coord i z = y := (H.coord i).right_inv hy.1
  have hd_ut : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z := by
    have hco : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
      (H.smooth i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
        ((H.coord i).open_source.mem_nhds hzsrc)
    have hUd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) (U_chart t) (H.coord i z) := by
      rw [hzy]; exact ht_d.mdifferentiableAt
    have htar : U_chart t (H.coord i z) ∈ c₀.target := by
      rw [hzy]; exact c₀.map_source ht_s
    have hci : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U_chart t (H.coord i z)) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds htar)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c₀.symm ∘ U_chart t ∘ H.coord i) z :=
      hci.comp z (hUd.comp z hco)
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (H.coord i) z := (H.coord i).continuousAt hzsrc
    have h2 : ∀ᶠ w in 𝓝 z, m t (a.domain.curve.ν ((H.coord i).symm (H.coord i w))) ∈ c₀.source := by
      refine hcont.tendsto.eventually (p := fun x =>
        m t (a.domain.curve.ν ((H.coord i).symm x)) ∈ c₀.source) ?_
      rw [hzy]; exact ht_n
    filter_upwards [h2, (H.coord i).open_source.mem_nhds hzsrc] with w hw hws
    have hl : (H.coord i).symm (H.coord i w) = w := (H.coord i).left_inv hws
    rw [hl] at hw
    change u_t (a.domain.curve.ν w) =
      c₀.symm (c₀ (u_t (a.domain.curve.ν ((H.coord i).symm (H.coord i w)))))
    rw [hl]
    exact (c₀.left_inv hw).symm
  have hd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds ht_s)
  have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
    (H.inv i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_target.mem_nhds hy.1)
  have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
    (H.smooth i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy.1))
  have hcomp_U : ∀ w : PlaneCoord,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y w)) =
      fderiv ℝ (U_chart t) y w := by
    intro w
    have h1 := mfderiv_comp y (hd_c₀.comp z hd_ut) hd_inv
    have h2 := mfderiv_comp z hd_c₀ hd_ut
    have h3 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) (U_chart t) y =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y)) := by
      refine h1.trans ?_
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c₀ ∘ u_t ∘ a.domain.curve.ν) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y) = _
      rw [h2]; rfl
    rw [← mfderiv_eq_fderiv, h3]
    rfl
  have hj_eq : a.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (jCoord H i y) := by
    have hev : (H.coord i).symm ∘ (H.coord i) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy.1))
        fun z' hz' => (H.coord i).left_inv hz'
    have hcid : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      have hrl : H.coord i z = y := (H.coord i).right_inv hy.1
      rw [← hrl, ← mfderiv_comp z (hrl.symm ▸ hd_inv) hd_coord, hev.mfderiv_eq, mfderiv_id]
    have hpt := congrArg (fun L => L (a.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))) hcid
    exact hpt.symm
  have hJ_conj : ∀ w : TangentSpace 𝓘(ℝ, V) (u_t (a.domain.curve.ν z)),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (J.ac.endo (u_t (a.domain.curve.ν z)) w) =
      JChart J (H.center i) (U_chart t y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w) := by
    intro w
    have hinv_p : c₀.symm (U_chart t y) = u_t (a.domain.curve.ν z) := c₀.left_inv ht_s
    have hev : c₀.symm ∘ c₀ =ᶠ[𝓝 (u_t (a.domain.curve.ν z))] id :=
      Filter.eventually_of_mem (c₀.open_source.mem_nhds ht_s) fun q hq => c₀.left_inv hq
    have hd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (u_t (a.domain.curve.ν z))) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds (c₀.map_source ht_s))
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (u_t (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (u_t (a.domain.curve.ν z))) := by
      rw [← mfderiv_comp (u_t (a.domain.curve.ν z)) hd_s hd_c₀, hev.mfderiv_eq, mfderiv_id]
    have hw : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U_chart t y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w) = w :=
      congrArg (fun L => L w) hcid
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (J.ac.endo (u_t (a.domain.curve.ν z)) w) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm (U_chart t y))
        (J.ac.endo (c₀.symm (U_chart t y))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U_chart t y)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w)))
    rw [hw, hinv_p]
  unfold normalizedDbar curveDbar ImplicitAtlas.Full.AN.antilinearPart
  simp only [ContinuousLinearMap.coe_coe, map_smul, map_add, one_div]
  rw [hcomp_U (planeDir 0), hj_eq, hJ_conj, hcomp_U (jCoord H i y)]


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.FamilyDbar
