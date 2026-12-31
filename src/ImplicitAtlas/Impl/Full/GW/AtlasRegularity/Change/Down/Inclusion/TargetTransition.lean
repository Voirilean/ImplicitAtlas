import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetLocal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.SourceInclusion

/-!
Chart transition matrix and smoothness preservation for compactly supported sections of
`Ω^{0,1} ⊗ u^*TX` across cover charts.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Open overlap domain in `(H'.coord i').target` mapping into `H.core i` where both target
charts apply. -/
def overlapDomain {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count) (i' : Fin H'.count) :
    Set PlaneCoord :=
  {y' | y' ∈ (H'.coord i').target ∧
    (H'.coord i').symm y' ∈ (H.coord i).source ∧
    H.coord i ((H'.coord i').symm y') ∈ H.core i ∧
    a.u (a.domain.curve.ν ((H'.coord i').symm y')) ∈ (chartAt V (H'.center i')).source}

theorem isOpen_overlapDomain {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count) (i' : Fin H'.count) :
    IsOpen (overlapDomain H H' i i') := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  let U₁ : Set PlaneCoord :=
    (H'.coord i').target ∩ (H'.coord i').symm ⁻¹' (H.coord i).source
  have hU₁ : IsOpen U₁ :=
    (H'.coord i').continuousOn_symm.isOpen_inter_preimage
      (H'.coord i').open_target (H.coord i).open_source
  let U₂ : Set PlaneCoord :=
    U₁ ∩ (fun y' => H.coord i ((H'.coord i').symm y')) ⁻¹' H.core i
  have hU₂ : IsOpen U₂ := by
    have hc : ContinuousOn (fun y' => H.coord i ((H'.coord i').symm y')) U₁ :=
      (H.coord i).continuousOn.comp
        ((H'.coord i').continuousOn_symm.mono Set.inter_subset_left)
        (fun _ hy => hy.2)
    exact hc.isOpen_inter_preimage hU₁ (H.isOpen i)
  have hU₃ : IsOpen (U₂ ∩ (fun y' => a.u (a.domain.curve.ν ((H'.coord i').symm y'))) ⁻¹'
      (chartAt V (H'.center i')).source) := by
    have hc : ContinuousOn (fun y' => a.u (a.domain.curve.ν ((H'.coord i').symm y'))) U₂ :=
      a.smooth.continuous.comp_continuousOn
        ((H'.coord i').continuousOn_symm.mono (Set.inter_subset_left.trans Set.inter_subset_left))
    exact hc.isOpen_inter_preimage hU₂ (chartAt V (H'.center i')).open_source
  convert hU₃ using 1
  ext y'; simp only [overlapDomain, U₂, U₁, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto

/-- Transition matrix expressing `H'.target s` in terms of `H.target s` on `overlapDomain`. -/
def targetTransMatrix {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count) (i' : Fin H'.count)
    (y' : PlaneCoord) : Matrix (Fin 2 × Fin H'.dim) (Fin 2 × Fin H.dim) ℝ :=
  fun p' p =>
    (fderiv ℝ (fun u => H.coord i ((H'.coord i').symm u)) y' (planeDir p'.1) p.1) *
      (H'.frame (fderiv ℝ ((chartAt V (H'.center i')) ∘ (chartAt V (H.center i)).symm)
        (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm y'))))
        (H.frame.symm (Pi.single p.2 1))) p'.2)

theorem planeCoord_eq_sum (w : PlaneCoord) :
    w = ∑ l : Fin 2, (w l) • planeDir l := by
  ext a
  fin_cases a <;> simp [Fin.sum_univ_two, planeDir, EuclideanSpace.single_apply]

/-- Pointwise change-of-chart formula for `Cover.target` on `overlapDomain`. -/
theorem target_eq_mulVec {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count) (i' : Fin H'.count)
    {s : NormalizedSections J a.domain a.u}
    (hs_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      s z = ⇑L)
    {y' : PlaneCoord} (hy' : y' ∈ overlapDomain H H' i i') (l' : Fin 2) (j' : Fin H'.dim) :
    H'.target s l' i' j' y' =
      ∑ p : Fin 2 × Fin H.dim,
        targetTransMatrix H H' i i' y' (l', j') p *
          H.target s p.1 i p.2 (H.coord i ((H'.coord i').symm y')) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨hy'_tgt, hz_src, hy_core, hfit'⟩ := hy'
  set z := (H'.coord i').symm y'
  set y := H.coord i z
  have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy_core)
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i y (subset_closure hy_core)
    rwa [(H.coord i).left_inv hz_src] at h
  let Φ : PlaneCoord → PlaneCoord := fun u => H.coord i ((H'.coord i').symm u)
  have hmd_inv' : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H'.coord i').symm y' :=
    (H'.inv i').mdifferentiableOn (by exact_mod_cast le_top) y' hy'_tgt |>.mdifferentiableAt
      ((H'.coord i').open_target.mem_nhds hy'_tgt)
  have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
    (H.smooth i).mdifferentiableOn (by exact_mod_cast le_top) z hz_src |>.mdifferentiableAt
      ((H.coord i).open_source.mem_nhds hz_src)
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
    (H.inv i).mdifferentiableOn (by exact_mod_cast le_top) y hy_tgt |>.mdifferentiableAt
      ((H.coord i).open_target.mem_nhds hy_tgt)
  have hmd_Φ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y' :=
    hmd_c.comp y' hmd_inv'
  have hev : (H'.coord i').symm =ᶠ[𝓝 y'] (H.coord i).symm ∘ Φ := by
    have hopen : IsOpen ((H'.coord i').target ∩ (H'.coord i').symm ⁻¹' (H.coord i).source) :=
      (H'.coord i').continuousOn_symm.isOpen_inter_preimage
        (H'.coord i').open_target (H.coord i).open_source
    filter_upwards [hopen.mem_nhds ⟨hy'_tgt, hz_src⟩] with u hu
    exact ((H.coord i).left_inv hu.2).symm
  have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H'.coord i').symm y' (planeDir l') =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (fderiv ℝ Φ y' (planeDir l')) := by
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))
    have h2 := mfderiv_comp y' hmd_inv hmd_Φ
    rw [h1, h2]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y' (planeDir l')) = _
    rw [mfderiv_eq_fderiv]
    rfl
  obtain ⟨L, hL⟩ := hs_lin z
  let w : PlaneCoord := fderiv ℝ Φ y' (planeDir l')
  have hsz : s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H'.coord i').symm y' (planeDir l')) =
      ∑ l : Fin 2, (w l) • s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)) := by
    rw [hmf, hL]
    conv_lhs => rw [show fderiv ℝ Φ y' (planeDir l') = w from rfl, planeCoord_eq_sum w]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.map_smul, _root_.map_smul]
  have htarget_eq : ∀ l : Fin 2, ∀ j : Fin H.dim,
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
        (s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)))) j =
      H.target s l i j y := by
    intro l j
    have hz_eq : (H.coord i).symm y = z := (H.coord i).left_inv hz_src
    unfold Cover.target Cover.components
    generalize (H.coord i).symm y = z' at hz_eq ⊢
    subst hz_eq
    rfl
  conv_lhs => unfold Cover.target Cover.components
  dsimp only
  change H'.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H'.center i')) (a.u (a.domain.curve.ν z))
    (s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H'.coord i').symm y' (planeDir l')))) j' = _
  rw [hsz, map_sum, map_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul,
    mfderiv_chartAt_eq_fderiv_trans hfit hfit']
  set xₗ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
    (s z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)))
  have hx_eq : xₗ = ∑ j : Fin H.dim, (H.frame xₗ j) • H.frame.symm (Pi.single j (1 : ℝ)) := by
    calc xₗ = H.frame.symm (H.frame xₗ) := (H.frame.symm_apply_apply xₗ).symm
      _ = H.frame.symm (∑ j : Fin H.dim, (H.frame xₗ j) • (Pi.single j (1 : ℝ) : Fin H.dim → ℝ)) := by
          congr 1; ext j
          simp [Finset.sum_apply, Pi.single_apply]
      _ = ∑ j : Fin H.dim, (H.frame xₗ j) • H.frame.symm (Pi.single j (1 : ℝ)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => _root_.map_smul _ _ _
  conv_lhs => rw [hx_eq]
  rw [map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, htarget_eq l j]
  simp only [targetTransMatrix, w, Φ, z, y]
  ring

/-- Smoothness of every entry of `targetTransMatrix` on `overlapDomain`. -/
theorem targetTransMatrix_contDiffOn {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count)
    (i' : Fin H'.count) (p' : Fin 2 × Fin H'.dim) (p : Fin 2 × Fin H.dim) :
    ContDiffOn ℝ ∞ (fun y' => targetTransMatrix H H' i i' y' p' p)
      (overlapDomain H H' i i') := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := H'.frame.symm.finiteDimensional
  intro y' hy'
  obtain ⟨hy'_tgt, hz_src, hy_core, hfit'⟩ := hy'
  set z := (H'.coord i').symm y'
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i (H.coord i z) (subset_closure hy_core)
    rwa [(H.coord i).left_inv hz_src] at h
  have hΦ_cd : ContDiffAt ℝ ∞ (fun u => H.coord i ((H'.coord i').symm u)) y' := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H'.coord i').symm y' :=
      (H'.inv i').contMDiffAt ((H'.coord i').open_target.mem_nhds hy'_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i) z :=
      (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hz_src)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y' h1)
  have hg_cd : ContDiffAt ℝ ∞
      (fun u => chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm u)))) y' := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H'.coord i').symm y' :=
      (H'.inv i').contMDiffAt ((H'.coord i').open_target.mem_nhds hy'_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z := a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (H := V) (x := H.center i)).contMDiffAt
        ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y' (h2.comp y' h1))
  have hT_cd : ContDiffAt ℝ ∞ ((chartAt V (H'.center i')) ∘ (chartAt V (H.center i)).symm)
      (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) :=
    chartTrans_contDiffAt hfit hfit'
  have h1 : ContDiffAt ℝ ∞ (fun u =>
      fderiv ℝ (fun v => H.coord i ((H'.coord i').symm v)) u (planeDir p'.1) p.1) y' :=
    (EuclideanSpace.proj p.1).contDiff.contDiffAt.comp y'
      ((hΦ_cd.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun u =>
      H'.frame (fderiv ℝ ((chartAt V (H'.center i')) ∘ (chartAt V (H.center i)).symm)
        (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm u))))
        (H.frame.symm (Pi.single p.2 1))) p'.2) y' := by
    let ev : V →L[ℝ] ℝ := (ContinuousLinearMap.proj p'.2).comp
      (H'.frame.toLinearMap.toContinuousLinearMap)
    exact ev.contDiff.contDiffAt.comp y'
      (((hT_cd.fderiv_right (by exact_mod_cast le_top)).comp y' hg_cd).clm_apply contDiffAt_const)
  exact (h1.mul h2).contDiffWithinAt

/-- Smooth compactly supported sections in chart `i` of `H` lie in `W^{m, q}` for every cover `H'`. -/
theorem smooth_supported_mem_target {a : ThickenedMap J β α} (H H' : Cover a) (i : Fin H.count)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'c : K' ⊆ H.core i)
    {s : NormalizedSections J a.domain a.u}
    (hs_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      s z = ⇑L)
    (hs_supp : ∀ z, z ∉ (H.coord i).symm '' K' → ∀ v, s z v = 0)
    (hs_cd : ∀ l j, ContDiffOn ℝ ∞ (H.target s l i j) (H.core i))
    (m : ℕ) {q : ℝ} (hq : 1 < q) (l' : Fin 2) :
    H'.sobolev m q (H'.target s l') := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  have hq' : IsSobolevExponent (ENNReal.ofReal q) := by
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hq)).mpr hq
  have hS_closed : IsClosed ((H.coord i).symm '' K') :=
    (hK'.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
      (hK'c.trans (subset_closure.trans (H.compact i).2)))).isClosed
  intro i' j'
  let U₀ : Set PlaneCoord :=
    (H'.coord i').target ∩ (fun y' => a.u (a.domain.curve.ν ((H'.coord i').symm y'))) ⁻¹'
      (chartAt V (H'.center i')).source
  have hU₀ : IsOpen U₀ :=
    (a.smooth.continuous.comp_continuousOn (H'.coord i').continuousOn_symm).isOpen_inter_preimage
      (H'.coord i').open_target (chartAt V (H'.center i')).open_source
  have hrel : IsChartRelCompact (H'.core i') U₀ :=
    ⟨(H'.compact i').1, fun y' hy' => ⟨(H'.compact i').2 hy', H'.fits i' y' hy'⟩⟩
  refine isChartSobolev_of_contDiffOn hU₀ (H'.isOpen i') hrel hq' ?_
  intro y' hy'
  refine (ContDiffAt.of_le (n := (∞ : WithTop ℕ∞)) ?_ (by exact_mod_cast le_top)).contDiffWithinAt
  by_cases hmem : (H'.coord i').symm y' ∈ (H.coord i).symm '' K'
  · obtain ⟨y, hyK', hzy⟩ := hmem
    have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure (hK'c hyK'))
    have hy'_ov : y' ∈ overlapDomain H H' i i' := by
      refine ⟨hy'.1, ?_, ?_, hy'.2⟩
      · rw [← hzy]; exact (H.coord i).map_target hy_tgt
      · rw [← hzy, (H.coord i).right_inv hy_tgt]; exact hK'c hyK'
    have hΦ_cd : ContDiffAt ℝ ∞ (fun u => H.coord i ((H'.coord i').symm u)) y' := by
      have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H'.coord i').symm y' :=
        (H'.inv i').contMDiffAt ((H'.coord i').open_target.mem_nhds hy'.1)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i) ((H'.coord i').symm y') :=
        (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hy'_ov.2.1)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp y' h1)
    have hsum_cd : ContDiffAt ℝ ∞ (fun u => ∑ p : Fin 2 × Fin H.dim,
        targetTransMatrix H H' i i' u (l', j') p *
          H.target s p.1 i p.2 (H.coord i ((H'.coord i').symm u))) y' := by
      refine ContDiffAt.sum fun p _ => ?_
      have hm := (targetTransMatrix_contDiffOn H H' i i' (l', j') p).contDiffAt
        ((isOpen_overlapDomain H H' i i').mem_nhds hy'_ov)
      have hf : ContDiffAt ℝ ∞ (H.target s p.1 i p.2) (H.coord i ((H'.coord i').symm y')) :=
        (hs_cd p.1 p.2).contDiffAt ((H.isOpen i).mem_nhds hy'_ov.2.2.1)
      have hfc : ContDiffAt ℝ ∞ (fun u => H.target s p.1 i p.2 (H.coord i ((H'.coord i').symm u))) y' :=
        ContDiffAt.comp (g := H.target s p.1 i p.2) y' hf hΦ_cd
      exact hm.mul hfc
    refine hsum_cd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_overlapDomain H H' i i').mem_nhds hy'_ov] with u hu
    exact target_eq_mulVec H H' i i' hs_lin hu l' j'
  · have hopen : IsOpen ((H'.coord i').target ∩ (H'.coord i').symm ⁻¹' ((H.coord i).symm '' K')ᶜ) :=
      (H'.coord i').continuousOn_symm.isOpen_inter_preimage
        (H'.coord i').open_target hS_closed.isOpen_compl
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hy'.1, hmem⟩] with u hu
    simp only [Cover.target, Cover.components, hs_supp _ hu.2, map_zero, Pi.zero_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
