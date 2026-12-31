import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticWkp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedId
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Rellich
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
Auxiliary Sobolev chart calculus, C¹ weak-derivative identification, and order-`k` cover
reduction for `LinearizedEstimate`.
-/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedEstimateAux

/-- Restriction of a `W^{m,p}` function to an open subset `V ⊆ U` does not increase the norm. -/
theorem chartSobolevNorm_restrict_le {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {p' : ℝ≥0∞} (hp : IsSobolevExponent p') {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p' f) :
    IsChartSobolev V m p' f ∧ chartSobolevNorm V m p' f ≤ chartSobolevNorm U m p' f := by
  obtain ⟨G, hG⟩ := hf
  have hGV : HasChartWeakJet V m p' f G := jet_restrict hV hU hVU hG
  refine ⟨⟨G, hGV⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae V hV m p' f G hGV, weakJetNormAgreement_ae U hU m p' f G hG]
  have hp0 : 0 < p'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hpow : chartJetNormPow V m p' G ≤ chartJetNormPow U m p' G :=
    Finset.sum_le_sum fun ab _ => lintegral_mono_set hVU
  have hne : chartJetNormPow U m p' G ^ (1 / p'.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    simp only [← enorm_eq_nnnorm]
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans hp.1).ne' hp.2.ne
      (hG ab hab).2.eLpNorm_lt_top
  exact ENNReal.toReal_mono hne (ENNReal.rpow_le_rpow hpow (by positivity))

/-- `W^{m,p}` norm bound for a sum of two functions. -/
theorem chartSobolev_add {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {p' : ℝ≥0∞}
    (hp : IsSobolevExponent p') {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p' f) (hg : IsChartSobolev U m p' g) :
    IsChartSobolev U m p' (fun x => f x + g x) ∧
      chartSobolevNorm U m p' (fun x => f x + g x) ≤
        chartSobolevNorm U m p' f + chartSobolevNorm U m p' g := by
  let xf := ChartW.ofFun (hU := hU) (k := m) (p := p') (hp := hp) f hf
  let xg := ChartW.ofFun (hU := hU) (k := m) (p := p') (hp := hp) g hg
  have hae : ((xf + xg).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U] fun x => f x + g x := by
    filter_upwards [AEEqFun.coeFn_add xf.val xg.val,
      ChartW.coeFn_ofFun (hU := hU) (k := m) (p := p') (hp := hp) f hf,
      ChartW.coeFn_ofFun (hU := hU) (k := m) (p := p') (hp := hp) g hg] with x h1 h2 h3
    change ((xf.val + xg.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) x = f x + g x
    rw [h1, Pi.add_apply, h2, h3]
  have hinv := aeInvariant U hU m p' hp _ _ hae (xf + xg).mem
  refine ⟨hinv.1, ?_⟩
  rw [← hinv.2.2]
  have hnorm : chartSobolevNorm U m p' ((xf + xg).val : PlaneCoord → ℝ) = ‖xf + xg‖ := by
    have heq : ChartW.ofFun (hU := hU) (k := m) (p := p') (hp := hp)
        ((xf + xg).val : PlaneCoord → ℝ) (xf + xg).mem = xf + xg := by
      ext1; exact AEEqFun.ext (ChartW.coeFn_ofFun _ _)
    rw [← ChartW.norm_ofFun (hU := hU) (k := m) (p := p') (hp := hp) _ (xf + xg).mem, heq]
  rw [hnorm]
  calc ‖xf + xg‖ ≤ ‖xf‖ + ‖xg‖ := norm_add_le xf xg
    _ = chartSobolevNorm U m p' f + chartSobolevNorm U m p' g := by
        rw [ChartW.norm_ofFun, ChartW.norm_ofFun]

/-- `W^{m,p}` norm bound for scalar multiplication. -/
theorem chartSobolev_smul {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {p' : ℝ≥0∞}
    (hp : IsSobolevExponent p') (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p' f) :
    IsChartSobolev U m p' (fun x => c * f x) ∧
      chartSobolevNorm U m p' (fun x => c * f x) ≤ |c| * chartSobolevNorm U m p' f := by
  let xf := ChartW.ofFun (hU := hU) (k := m) (p := p') (hp := hp) f hf
  have hae : ((c • xf).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U] fun x => c * f x := by
    filter_upwards [AEEqFun.coeFn_smul c xf.val,
      ChartW.coeFn_ofFun (hU := hU) (k := m) (p := p') (hp := hp) f hf] with x h1 h2
    change ((c • xf.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) x = c * f x
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hinv := aeInvariant U hU m p' hp _ _ hae (c • xf).mem
  refine ⟨hinv.1, ?_⟩
  rw [← hinv.2.2]
  have hnorm : chartSobolevNorm U m p' ((c • xf).val : PlaneCoord → ℝ) = ‖c • xf‖ := by
    have heq : ChartW.ofFun (hU := hU) (k := m) (p := p') (hp := hp)
        ((c • xf).val : PlaneCoord → ℝ) (c • xf).mem = c • xf := by
      ext1; exact AEEqFun.ext (ChartW.coeFn_ofFun _ _)
    rw [← ChartW.norm_ofFun (hU := hU) (k := m) (p := p') (hp := hp) _ (c • xf).mem, heq]
  rw [hnorm, norm_smul, Real.norm_eq_abs, ChartW.norm_ofFun]

/-- `W^{m,p}` norm bound for a difference of two functions. -/
theorem chartSobolev_sub {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {p' : ℝ≥0∞}
    (hp : IsSobolevExponent p') {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p' f) (hg : IsChartSobolev U m p' g) :
    IsChartSobolev U m p' (fun x => f x - g x) ∧
      chartSobolevNorm U m p' (fun x => f x - g x) ≤
        chartSobolevNorm U m p' f + chartSobolevNorm U m p' g := by
  have hneg := chartSobolev_smul hU hp (-1) hg
  have hadd := chartSobolev_add hU hp hf hneg.1
  have heq : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by funext x; ring
  rw [heq]
  refine ⟨hadd.1, hadd.2.trans (add_le_add_left ?_ _)⟩
  simpa using hneg.2

/-- `W^{m,p}` norm bound for a finite sum of functions. -/
theorem chartSobolev_sum {ι : Type*} (s : Finset ι) {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {p' : ℝ≥0∞} (hp : IsSobolevExponent p') {f : ι → PlaneCoord → ℝ}
    (hf : ∀ i ∈ s, IsChartSobolev U m p' (f i)) :
    IsChartSobolev U m p' (fun x => ∑ i ∈ s, f i x) ∧
      chartSobolevNorm U m p' (fun x => ∑ i ∈ s, f i x) ≤
        ∑ i ∈ s, chartSobolevNorm U m p' (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hword0 : ∀ w : List PlaneCoord,
        chartWeakDerivWord U w (fun _ => (0 : ℝ)) (fun _ => 0) := by
      intro w
      induction w with
      | nil => exact EventuallyEq.rfl
      | cons v w ih =>
        exact ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
          fun ψ _ => by simp⟩
    have h0 : IsChartSobolev U m p' (fun _ => (0 : ℝ)) :=
      ⟨fun _ _ => 0, fun ab _ => ⟨hword0 _, Memℒp.zero⟩⟩
    have hn0 : chartSobolevNorm U m p' (fun _ => (0 : ℝ)) = 0 := by
      have h1 := (chartSobolev_smul hU hp 0 h0).2
      have h2 : (fun _ : PlaneCoord => (0 : ℝ) * (0 : ℝ)) = (fun _ : PlaneCoord => (0 : ℝ)) := by
        funext x; ring
      rw [h2, abs_zero, zero_mul] at h1
      exact le_antisymm h1 ENNReal.toReal_nonneg
    simpa [hn0] using h0
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_mem, hs_le⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨hadd_mem, hadd_le⟩ := chartSobolev_add hU hp hfa hs_mem
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert ha] using hadd_mem
    · simpa [Finset.sum_insert ha] using hadd_le.trans (add_le_add_left hs_le _)

/-- Boundedness of multiplication by a smooth scalar function on `W ⊂⊂ U`. -/
theorem exists_scalar_mul_bound {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) {a : PlaneCoord → ℝ} (ha : ∀ r : ℕ, ContDiffOn ℝ r a U)
    {m : ℕ} {p' : ℝ≥0∞} (hp : IsSobolevExponent p') :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, IsChartSobolev W m p' f →
      IsChartSobolev W m p' (fun x => a x * f x) ∧
      chartSobolevNorm W m p' (fun x => a x * f x) ≤ C * chartSobolevNorm W m p' f := by
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x (_ _ : Unit) => a x) U := fun r =>
    contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => ha r
  obtain ⟨C, hC, hmul⟩ := matrixMultiplier Unit U hU (fun x _ _ => a x) hM m p' hp W hW hWU
  refine ⟨C, hC, fun f hf => ?_⟩
  have h1 := hmul (fun x _ => f x) (fun _ => hf)
  refine ⟨?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using h1.1 ()
  · simpa [chartSobolevNormVec, Matrix.mulVec, dotProduct] using h1.2

/-- If `v` is `C¹` on an open set `U` and has a weak jet `G` of order `k ≥ 1`, then `G (1, 0)`
and `G (0, 1)` agree a.e. on `U` with the classical partial derivatives of `v`. -/
theorem hasChartWeakJet_c1_fderiv {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {p' : ℝ≥0∞} {v : PlaneCoord → ℝ} (hv : ContDiffOn ℝ (1 : ℕ) v U)
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p' v G) :
    G (1, 0) =ᵐ[volume.restrict U] (fun x => fderiv ℝ v x (planeDir 0)) ∧
    G (0, 1) =ᵐ[volume.restrict U] (fun x => fderiv ℝ v x (planeDir 1)) := by
  have hcongr : ∀ (d : PlaneCoord) {h g : PlaneCoord → ℝ},
      v =ᵐ[volume.restrict U] h → chartWeakDeriv U d h g → chartWeakDeriv U d v g := by
    intro d h g hvh hdg
    refine ⟨hv.continuousOn.locallyIntegrableOn hU.measurableSet, hdg.2.1, fun ψ hψ => ?_⟩
    rw [← hdg.2.2 ψ hψ]
    refine integral_congr_ae ?_
    filter_upwards [hvh] with x hx
    rw [hx]
  have h0_mem : (1, 0) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h1_mem : (0, 1) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  obtain ⟨h₀, hvh₀, hd₀⟩ := (hG (1, 0) h0_mem).1
  obtain ⟨h₁, hvh₁, hd₁⟩ := (hG (0, 1) h1_mem).1
  exact ⟨chartWeakDeriv.ae_unique hU (hcongr (planeDir 0) hvh₀ hd₀)
      (Change.Up.chartWeakDeriv_of_contDiffOn hU hU Subset.rfl hv (planeDir 0)),
    chartWeakDeriv.ae_unique hU (hcongr (planeDir 1) hvh₁ hd₁)
      (Change.Up.chartWeakDeriv_of_contDiffOn hU hU Subset.rfl hv (planeDir 1))⟩

/-- Order-`k` cover reduction: bounds `chartSobolevNormVec (M.H.core i) k p'` by a finite sum of
`chartSobolevNormVec (V' l) k p'` on relatively compact open subsets `V' l ⊂⊂ M.H.core (m l)`. -/
theorem cover_source_reduction_k
    {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {W : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) :
    ∃ (κ : Type) (_ : Fintype κ) (C : ℝ), 0 < C ∧
      ∃ (m : κ → Fin M.H.count) (V' : κ → Set PlaneCoord),
        (∀ l, IsOpen (V' l) ∧ IsChartRelCompact (V' l) (M.H.core (m l))) ∧
        ∀ v : M.U,
          chartSobolevNormVec (M.H.core i) k (ENNReal.ofReal p)
              (fun x j => M.H.source (M.ξ v) i j x) ≤
            C * ∑ l : κ, chartSobolevNormVec (V' l) k (ENNReal.ofReal p)
              (fun x j => M.H.source (M.ξ v) (m l) j x) := by
  classical
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  let H := M.H
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := Coords.sobolevExponent M
  have hpt : ∀ x ∈ closure (H.core i),
      ∃ (m : Fin H.count) (Ω B V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
        (Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ),
        IsOpen Ω ∧ IsOpen B ∧ x ∈ B ∧ IsChartRelCompact B Ω ∧
        IsOpen V' ∧ IsChartRelCompact V' (H.core m) ∧
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧ MapsTo Φ Ω V' ∧
        (∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω) ∧
        ∀ (v : M.U) (j : Fin H.dim),
          (fun y => H.source (M.ξ v) i j y) =ᵐ[volume.restrict B]
            (fun y => (Mat y).mulVec (fun j' => H.source (M.ξ v) m j' (Φ y)) j) := by
    intro x hx
    have hx_t : x ∈ (H.coord i).target := (H.compact i).2 hx
    set z := (H.coord i).symm x
    obtain ⟨m, hzm_s, hzm_c⟩ := H.covers z
    let e := (H.coord i).symm.trans (H.coord m)
    have hxe : x ∈ e.source := ⟨hx_t, hzm_s⟩
    obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen m)
        (singleton_subset_iff.2 hzm_c)
    let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
    have huν_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uν := a.smooth
    let S_u : Set a.domain.curve.N :=
      uν ⁻¹' ((chartAt E (H.center i)).source ∩ (chartAt E (H.center m)).source)
    have hSu_o : IsOpen S_u :=
      ((chartAt E (H.center i)).open_source.inter (chartAt E (H.center m)).open_source).preimage
        huν_sm.continuous
    have hz_Su : z ∈ S_u := by
      refine ⟨H.fits i x hx, ?_⟩
      have h1 := H.fits m (H.coord m z) (subset_closure hzm_c)
      rwa [(H.coord m).left_inv hzm_s] at h1
    let Ω : Set PlaneCoord :=
      (e.source ∩ e ⁻¹' V') ∩ ((H.coord i).target ∩ (H.coord i).symm ⁻¹' S_u)
    have hΩo : IsOpen Ω :=
      (e.continuousOn.isOpen_inter_preimage e.open_source hV'o).inter
        ((H.coord i).symm.continuousOn.isOpen_inter_preimage (H.coord i).open_target hSu_o)
    obtain ⟨B, hBo, hBx, hBΩ, hBc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hΩo
        (singleton_subset_iff.2 ⟨⟨hxe, hV'mem rfl⟩, ⟨hx_t, hz_Su⟩⟩)
    obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord i) (H.coord m)
      (H.inv i) (H.smooth m) (H.inv m) (H.smooth i) hΩo (fun y hy => hy.1.1)
    let τ : E → E := (chartAt E (H.center i)) ∘ (chartAt E (H.center m)).symm
    let g_m : PlaneCoord → E := fun y => (chartAt E (H.center m)) (uν ((H.coord i).symm y))
    let basis : Fin H.dim → E := fun j' => H.frame.symm (Pi.single j' (1 : ℝ) : Fin H.dim → ℝ)
    let Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ :=
      fun y j j' => H.frame (fderiv ℝ τ (g_m y) (basis j')) j
    have hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y j j' => Mat y j j') Ω := by
      have hgm_sm : ContDiffOn ℝ ∞ g_m Ω := contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_chart.comp (huν_sm.comp_contMDiffOn ((H.inv i).mono fun y hy => hy.2.1))
          (fun y hy => hy.2.2.2))
      let Dτ := ((chartAt E (H.center m)).symm.trans (chartAt E (H.center i))).source
      have hτ_sm : ContDiffOn ℝ ∞ τ Dτ := by
        have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible
          (chart_mem_atlas E (H.center m)) (chart_mem_atlas E (H.center i))
        simpa [contDiffPregroupoid, τ, Dτ, Function.comp_def] using hsm.1
      have hgm_maps : MapsTo g_m Ω Dτ := fun y hy =>
        ⟨(chartAt E (H.center m)).map_source hy.2.2.2, by
          simpa [g_m, (chartAt E (H.center m)).left_inv hy.2.2.2] using hy.2.2.1⟩
      have hfd_sm : ContDiffOn ℝ ∞ (fun y => fderiv ℝ τ (g_m y)) Ω := fun y hy =>
        ((hτ_sm.contDiffAt (((chartAt E (H.center m)).symm.trans
          (chartAt E (H.center i))).open_source.mem_nhds (hgm_maps hy))).fderiv_right
          (by simp)).comp_contDiffWithinAt y (hgm_sm y hy)
      intro r; rw [contDiffOn_pi]; intro j; rw [contDiffOn_pi]; intro j'
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.dim => ℝ) j).contDiff.comp_contDiffOn
        (H.frame.toContinuousLinearMap.contDiff.comp_contDiffOn
          (hfd_sm.clm_apply contDiffOn_const))).of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨m, Ω, B, V', e, Mat, hΩo, hBo, hBx rfl, ⟨hBc, hBΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
      hΦsm, hΦinv, fun y hy => hy.1.2, hMat_sm, fun v j => ?_⟩
    filter_upwards [ae_restrict_mem hBo.measurableSet] with y hyB
    have hyΩ : y ∈ Ω := hBΩ (subset_closure hyB)
    set q := uν ((H.coord i).symm y)
    have hqm : q ∈ (chartAt E (H.center m)).source := hyΩ.2.2.2
    have hqi : q ∈ (chartAt E (H.center i)).source := hyΩ.2.2.1
    set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (H.center m)) q
      (M.ξ v (a.domain.curve.ν ((H.coord i).symm y)))
    have hchain := mfderiv_chartAt_comp (H.center i) (H.center m) q hqi hqm
      (M.ξ v (a.domain.curve.ν ((H.coord i).symm y)))
    have hw_expand : w = ∑ j' : Fin H.dim, H.frame w j' • basis j' := by
      apply H.frame.injective; ext j'
      simp [basis, map_sum, _root_.map_smul, Pi.single_apply]
    have hcomp_m : ∀ j', H.source (M.ξ v) m j' (e y) = H.frame w j' := fun j' => by
      simp only [Cover.source, Cover.components, e, PartialHomeomorph.trans_apply]
      have hm_eq : (H.coord m).symm ((H.coord m) ((H.coord i).symm y)) = (H.coord i).symm y :=
        (H.coord m).left_inv hyΩ.1.1.2
      rw [hm_eq]; rfl
    calc H.source (M.ξ v) i j y
        = H.frame (fderiv ℝ τ (g_m y) w) j := by
            simp only [Cover.source, Cover.components]
            exact congrArg (fun z => H.frame z j) hchain
      _ = ∑ j' : Fin H.dim, H.frame w j' * H.frame (fderiv ℝ τ (g_m y) (basis j')) j := by
            conv_lhs => rw [hw_expand]
            simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = (Mat y).mulVec (fun j' => H.source (M.ξ v) m j' (e y)) j := by
            simp only [Matrix.mulVec, dotProduct, Mat, hcomp_m, mul_comm]
  choose m Ω B V' Φ Mat hΩo hBo hBx hBΩ hV'o hV'c hΦsm hΦinv hmaps hMat hag using
    fun x : closure (H.core i) => hpt x.1 x.2
  obtain ⟨t, ht⟩ := (H.compact i).1.elim_finite_subcover (fun x : closure (H.core i) => B x) hBo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩)
  have hcov_core : H.core i ⊆ ⋃ l : t, B l.1 := fun y hy => by
    obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
  obtain ⟨C, hC, hloc⟩ := localPieces_uniform (κ := t) (ι := Fin H.dim) k p' hp
    (H.core i) (H.isOpen i) (fun l => Ω l.1) (fun l => hΩo l.1)
    (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
    (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
    (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩)
    (fun l => Mat l.1) (fun l => hMat l.1) hcov_core
  refine ⟨t, inferInstance, C, hC, fun l => m l.1, fun l => V' l.1,
    fun l => ⟨hV'o l.1, hV'c l.1⟩, fun v => ?_⟩
  have hfV : ∀ l : t, IsChartSobolevVec (V' l.1) k p'
      (fun x j => H.source (M.ξ v) (m l.1) j x) := fun l j => by
    obtain ⟨G, hG⟩ := ((M.source (M.ξ v)).mp ⟨v, rfl⟩ (m l.1) j).1
    exact ⟨G, jet_restrict (hV'o l.1) (H.isOpen (m l.1)) (subset_closure.trans (hV'c l.1).2) hG⟩
  exact hloc (fun l x j => H.source (M.ξ v) (m l.1) j x) hfV
    (fun x j => H.source (M.ξ v) i j x) (fun l j => hag l.1 v j)

end LinearizedEstimateAux

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
