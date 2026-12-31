import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Domain
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetTransition

/-!
Uniform Sobolev norm estimates across cover charts for compactly supported sections of
`Ω^{0,1} ⊗ u^*TX`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private theorem chartWeakDerivWord_mono {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {w : List PlaneCoord} {f g : PlaneCoord → ℝ} (hw : chartWeakDerivWord U w f g) :
    chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil => exact ae_mono (Measure.restrict_mono hVU le_rfl) hw
  | cons v w ih =>
    obtain ⟨h, hw', hd⟩ := hw
    refine ⟨h, ih hw', hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => ?_⟩
    have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
    have e1 : ∫ x in V, h x * fderiv ℝ φ x v = ∫ x in U, h x * fderiv ℝ φ x v := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφ.2.2 h')
          rw [h0.fderiv_eq, fderiv_const_apply]; simp),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφU.2.2 h')
          rw [h0.fderiv_eq, fderiv_const_apply]; simp)]
    have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφ.2.2 h')), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφU.2.2 h')), mul_zero])]
    rw [e1, e2]; exact hd.2.2 φ hφU

private theorem chartSobolevNorm_mono_open {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p f) :
    IsChartSobolev V m p f ∧ chartSobolevNorm V m p f ≤ chartSobolevNorm U m p f := by
  obtain ⟨G, hG⟩ := hf
  have hGV : HasChartWeakJet V m p f G := fun ab hab =>
    ⟨chartWeakDerivWord_mono hVU (hG ab hab).1,
     (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  refine ⟨⟨G, hGV⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae V hV m p f G hGV,
    weakJetNormAgreement_ae U hU m p f G hG]
  have hfin : (∑ ab ∈ chartMultiIndices m,
      ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume) ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have h1 := (hG ab hab).2.eLpNorm_ne_top
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp.1.le).ne'
    have hEq : ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume =
        eLpNorm (G ab) p (volume.restrict U) ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hp.2.ne, ← ENNReal.rpow_mul,
        one_div_mul_cancel (ENNReal.toReal_pos hp0 hp.2.ne).ne', ENNReal.rpow_one]
      rfl
    rw [hEq]; exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg h1
  exact ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow
    (Finset.sum_le_sum fun ab _ => lintegral_mono_set hVU) (by positivity))

/-- Uniform Sobolev norm estimate across charts of `H` for sections supported in `K' ⊆ H.core i`. -/
theorem supported_target_norm_le {a : ThickenedMap J β α} (H : Cover a) (i i' : Fin H.count)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'c : K' ⊆ H.core i)
    (m : ℕ) {p : ℝ≥0∞} (hp : IsSobolevExponent p) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : NormalizedSections J a.domain a.u,
      (∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
        s z = ⇑L) →
      (∀ z, z ∉ (H.coord i).symm '' K' → ∀ v, s z v = 0) →
      (∀ l j, IsChartSobolev (H.core i) m p (H.target s l i j)) →
      ∀ l' j', IsChartSobolev (H.core i') m p (H.target s l' i' j') ∧
        chartSobolevNorm (H.core i') m p (H.target s l' i' j') ≤
          C * ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) m p (H.target s l i j) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  set U := overlapDomain H H i i'
  have hU : IsOpen U := isOpen_overlapDomain H H i i'
  have hS_closed : IsClosed ((H.coord i).symm '' K') :=
    (hK'.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
      (hK'c.trans (subset_closure.trans (H.compact i).2)))).isClosed
  let K₂ : Set PlaneCoord := closure (H.core i') ∩ (H.coord i').symm ⁻¹' ((H.coord i).symm '' K')
  have hK₂_comp : IsCompact K₂ := by
    have hcl : IsClosed K₂ := by
      have hc : ContinuousOn (H.coord i').symm (closure (H.core i')) :=
        (H.coord i').continuousOn_symm.mono (H.compact i').2
      exact hc.preimage_isClosed_of_isClosed isClosed_closure hS_closed
    exact (H.compact i').1.of_isClosed_subset hcl Set.inter_subset_left
  have hK₂_U : K₂ ⊆ U := by
    rintro y' ⟨hy'c, y, hyK', hzy⟩
    have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure (hK'c hyK'))
    refine ⟨(H.compact i').2 hy'c, ?_, ?_, H.fits i' y' hy'c⟩
    · rw [← hzy]; exact (H.coord i).map_target hy_tgt
    · rw [← hzy, (H.coord i).right_inv hy_tgt]; exact hK'c hyK'
  obtain ⟨W₂, hW₂_open, hK₂W₂, hW₂_U, hW₂_comp⟩ :=
    exists_open_between_and_isCompact_closure hK₂_comp hU hK₂_U
  set W := W₂ ∩ H.core i'
  have hW_open : IsOpen W := hW₂_open.inter (H.isOpen i')
  have hW_rel : IsChartRelCompact W U :=
    ⟨hW₂_comp.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left),
     (closure_mono Set.inter_subset_left).trans hW₂_U⟩
  let Φ : PlaneCoord → PlaneCoord := fun u => H.coord i ((H.coord i').symm u)
  have hΦ_cd : ∀ r : ℕ, ContDiffOn ℝ r Φ U := fun r u hu => by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i').symm u :=
      (H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hu.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i) ((H.coord i').symm u) :=
      (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hu.2.1)
    exact ((contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hΦ_maps : MapsTo Φ U (H.core i) := fun _ hu => hu.2.2.1
  have hΦ_inv : HasSmoothChartInverse U Φ := by
    let S := {y | y ∈ H.core i ∧ (H.coord i).symm y ∈ (H.coord i').source ∧
      a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i')).source}
    have hImg : Φ '' U = S := by
      ext y; constructor
      · rintro ⟨y', hy', rfl⟩
        have hleft : (H.coord i).symm (Φ y') = (H.coord i').symm y' :=
          (H.coord i).left_inv hy'.2.1
        exact ⟨hy'.2.2.1, hleft.symm ▸ (H.coord i').map_target hy'.1, hleft.symm ▸ hy'.2.2.2⟩
      · rintro ⟨hy_core, hz_src', hfit'⟩
        have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy_core)
        set z := (H.coord i).symm y
        have hz_src : z ∈ (H.coord i).source := (H.coord i).map_target hy_tgt
        refine ⟨H.coord i' z, ⟨(H.coord i').map_source hz_src', ?_, ?_, ?_⟩, ?_⟩
        · rwa [(H.coord i').left_inv hz_src']
        · rwa [(H.coord i').left_inv hz_src', (H.coord i).right_inv hy_tgt]
        · rwa [(H.coord i').left_inv hz_src']
        · simp only [Φ, z, (H.coord i').left_inv hz_src', (H.coord i).right_inv hy_tgt]
    have hS_open : IsOpen S := by
      let S₁ := H.core i ∩ (H.coord i).symm ⁻¹' (H.coord i').source
      have hS₁ : IsOpen S₁ :=
        ((H.coord i).continuousOn_symm.mono (subset_closure.trans (H.compact i).2)).isOpen_inter_preimage
          (H.isOpen i) (H.coord i').open_source
      have hc : ContinuousOn (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) S₁ :=
        a.smooth.continuous.comp_continuousOn
          ((H.coord i).continuousOn_symm.mono
            (Set.inter_subset_left.trans (subset_closure.trans (H.compact i).2)))
      convert hc.isOpen_inter_preimage hS₁ (chartAt V (H.center i')).open_source using 1
      ext y; simp only [S, S₁, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto
    refine ⟨hImg ▸ hS_open, fun u => H.coord i' ((H.coord i).symm u), fun r u hu => ?_, fun y' hy' => ?_⟩
    · rw [hImg] at hu
      have hu_tgt : u ∈ (H.coord i).target := (H.compact i).2 (subset_closure hu.1)
      have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm u :=
        (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hu_tgt)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i') ((H.coord i).symm u) :=
        (H.smooth i').contMDiffAt ((H.coord i').open_source.mem_nhds hu.2.1)
      exact ((contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
    · dsimp only [Φ]
      rw [(H.coord i).left_inv hy'.2.1, (H.coord i').right_inv hy'.1]
  obtain ⟨C₁, hC₁, V', hV'_open, hV'_rel, _, hpull⟩ :=
    chartCalculus.2.1 (Fin 2 × Fin H.dim) U (H.core i) hU (H.isOpen i) Φ hΦ_cd hΦ_maps hΦ_inv
      m p hp W hW_open hW_rel
  have hM_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun u p' q => targetTransMatrix H H i i' u p' q) U :=
    fun r => contDiffOn_pi.mpr fun p' => contDiffOn_pi.mpr fun q =>
      (targetTransMatrix_contDiffOn H H i i' p' q).of_le (by exact_mod_cast le_top)
  obtain ⟨C₂, hC₂, hmul⟩ :=
    chartCalculus.2.2.1 (Fin 2 × Fin H.dim) U hU (targetTransMatrix H H i i') hM_cd
      m p hp W hW_open hW_rel
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun s hs_lin hs_supp hs_sob l' j' => ?_⟩
  let f : PlaneCoord → (Fin 2 × Fin H.dim) → ℝ := fun y q => H.target s q.1 i q.2 y
  have hfV' : IsChartSobolevVec V' m p f := fun q =>
    (chartSobolevNorm_mono_open (H.isOpen i) hV'_open (subset_closure.trans hV'_rel.2) hp
      (hs_sob q.1 q.2)).1
  obtain ⟨hfpW, hfpW_le⟩ := hpull f hfV'
  obtain ⟨hMW, hMW_le⟩ := hmul (fun u => f (Φ u)) hfpW
  have hW_U : W ⊆ U := subset_closure.trans hW_rel.2
  have heqW : (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u)) (l', j')) =ᵐ[volume.restrict W]
      H.target s l' i' j' := by
    refine (ae_restrict_iff' hW_open.measurableSet).2 (Eventually.of_forall fun u hu => ?_)
    exact (target_eq_mulVec H H i i' hs_lin (hW_U hu) l' j').symm
  obtain ⟨hsobW, _, hnormW_eq⟩ := chartCalculus.1 W hW_open m p hp _ _ heqW (hMW (l', j'))
  have hsupp_core : ∀ y' ∈ H.core i', y' ∉ K₂ → H.target s l' i' j' y' = 0 := by
    intro y' hy' hnot
    have hns : (H.coord i').symm y' ∉ (H.coord i).symm '' K' := fun h =>
      hnot ⟨subset_closure hy', h⟩
    simp only [Cover.target, Cover.components, hs_supp _ hns, map_zero, Pi.zero_apply]
  obtain ⟨hsob_core, hle_ext⟩ :=
    chartSobolevNorm_extend_zero (H.isOpen i') hW₂_open hK₂_comp hK₂W₂ hp hsobW hsupp_core
  refine ⟨hsob_core, hle_ext.trans ?_⟩
  rw [← hnormW_eq]
  have hcomp_le : chartSobolevNorm W m p (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u)) (l', j')) ≤
      chartSobolevNormVec W m p (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u))) :=
    Finset.single_le_sum (f := fun q => chartSobolevNorm W m p
      (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u)) q))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (l', j'))
  have hV'_le : chartSobolevNormVec V' m p f ≤
      ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) m p (H.target s l i j) := by
    unfold chartSobolevNormVec
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
      (chartSobolevNorm_mono_open (H.isOpen i) hV'_open (subset_closure.trans hV'_rel.2) hp
        (hs_sob l j)).2
  calc chartSobolevNorm W m p (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u)) (l', j'))
      ≤ chartSobolevNormVec W m p (fun u => (targetTransMatrix H H i i' u).mulVec (f (Φ u))) := hcomp_le
    _ ≤ C₂ * chartSobolevNormVec W m p (fun u => f (Φ u)) := hMW_le
    _ ≤ C₂ * (C₁ * chartSobolevNormVec V' m p f) := mul_le_mul_of_nonneg_left hfpW_le hC₂.le
    _ = (C₂ * C₁) * chartSobolevNormVec V' m p f := by ring
    _ ≤ (C₂ * C₁) * ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) m p (H.target s l i j) :=
        mul_le_mul_of_nonneg_left hV'_le (mul_pos hC₂ hC₁).le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
