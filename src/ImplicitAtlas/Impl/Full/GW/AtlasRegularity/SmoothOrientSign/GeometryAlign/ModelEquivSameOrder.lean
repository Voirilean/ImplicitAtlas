import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Domain
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetTransition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PointEval

/-!
# Same-order Sobolev model equivalences (`source_mem_range`, `target_mem_range`) on a fixed curve
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivSameOrder
set_option maxHeartbeats 1200000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private lemma cover_dim_eq {a : ThickenedMap J β α} (H₁ H₂ : Cover a) :
    H₁.dim = H₂.dim := by
  have e : (Fin H₁.dim → ℝ) ≃ₗ[ℝ] (Fin H₂.dim → ℝ) :=
    H₁.frame.symm.toLinearEquiv.trans H₂.frame.toLinearEquiv
  simpa only [Module.finrank_fin_fun] using e.finrank_eq

private lemma isSobolevExponent_of_order {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M : Model a k p) : IsSobolevExponent (ENNReal.ofReal p) := by
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one M.order.1)).mpr M.order.1

private lemma chartWeakDerivWord_mono {U V : Set PlaneCoord} (hVU : V ⊆ U)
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

private lemma isChartSobolev_mono_open {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {m : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m p f) :
    IsChartSobolev V m p f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨chartWeakDerivWord_mono hVU (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩

private lemma overlap_phi_smooth {a : ThickenedMap J β α} (H H' : Cover a)
    (i : Fin H.count) (i' : Fin H'.count) :
    let U := overlapDomain H H' i i'
    let Φ : PlaneCoord → PlaneCoord := fun u => H.coord i ((H'.coord i').symm u)
    (∀ r : ℕ, ContDiffOn ℝ r Φ U) ∧ MapsTo Φ U (H.core i) ∧ HasSmoothChartInverse U Φ := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  intro U Φ
  refine ⟨fun r u hu => ?_, fun _ hu => hu.2.2.1, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H'.coord i').symm u :=
      (H'.inv i').contMDiffAt ((H'.coord i').open_target.mem_nhds hu.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i) ((H'.coord i').symm u) :=
      (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hu.2.1)
    exact ((contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  · let S := {y | y ∈ H.core i ∧ (H.coord i).symm y ∈ (H'.coord i').source ∧
      a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H'.center i')).source}
    have hImg : Φ '' U = S := by
      ext y; constructor
      · rintro ⟨y', hy', rfl⟩
        have hleft : (H.coord i).symm (Φ y') = (H'.coord i').symm y' :=
          (H.coord i).left_inv hy'.2.1
        exact ⟨hy'.2.2.1, hleft.symm ▸ (H'.coord i').map_target hy'.1, hleft.symm ▸ hy'.2.2.2⟩
      · rintro ⟨hy_core, hz_src', hfit'⟩
        have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy_core)
        set z := (H.coord i).symm y
        have hz_src : z ∈ (H.coord i).source := (H.coord i).map_target hy_tgt
        refine ⟨H'.coord i' z, ⟨(H'.coord i').map_source hz_src', ?_, ?_, ?_⟩, ?_⟩
        · rwa [(H'.coord i').left_inv hz_src']
        · rwa [(H'.coord i').left_inv hz_src', (H.coord i).right_inv hy_tgt]
        · rwa [(H'.coord i').left_inv hz_src']
        · simp only [Φ, z, (H'.coord i').left_inv hz_src', (H.coord i).right_inv hy_tgt]
    have hS_open : IsOpen S := by
      let S₁ := H.core i ∩ (H.coord i).symm ⁻¹' (H'.coord i').source
      have hS₁ : IsOpen S₁ :=
        ((H.coord i).continuousOn_symm.mono (subset_closure.trans (H.compact i).2)).isOpen_inter_preimage
          (H.isOpen i) (H'.coord i').open_source
      have hc : ContinuousOn (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) S₁ :=
        a.smooth.continuous.comp_continuousOn
          ((H.coord i).continuousOn_symm.mono
            (Set.inter_subset_left.trans (subset_closure.trans (H.compact i).2)))
      convert hc.isOpen_inter_preimage hS₁ (chartAt V (H'.center i')).open_source using 1
      ext y; simp only [S, S₁, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto
    refine ⟨hImg ▸ hS_open, fun u => H'.coord i' ((H.coord i).symm u), fun r u hu => ?_, fun y' hy' => ?_⟩
    · rw [hImg] at hu
      have hu_tgt : u ∈ (H.coord i).target := (H.compact i).2 (subset_closure hu.1)
      have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm u :=
        (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hu_tgt)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H'.coord i') ((H.coord i).symm u) :=
        (H'.smooth i').contMDiffAt ((H'.coord i').open_source.mem_nhds hu.2.1)
      exact ((contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
    · dsimp only [Φ]
      rw [(H.coord i).left_inv hy'.2.1, (H'.coord i').right_inv hy'.1]

private lemma exists_finite_overlap_cover {a : ThickenedMap J β α} (H H' : Cover a)
    (i' : Fin H'.count) :
    ∃ (N : ℕ) (idx : Fin N → Fin H.count) (W : Fin N → Set PlaneCoord),
      (∀ r, IsOpen (W r)) ∧
      (∀ r, IsChartRelCompact (W r) (overlapDomain H H' (idx r) i')) ∧
      H'.core i' ⊆ ⋃ r, W r := by
  have hcov : ∀ y' ∈ closure (H'.core i'),
      ∃ i : Fin H.count, ∃ W : Set PlaneCoord,
        IsOpen W ∧ y' ∈ W ∧ IsChartRelCompact W (overlapDomain H H' i i') := by
    intro y' hy'
    obtain ⟨i, hz_src, hz_core⟩ := H.covers ((H'.coord i').symm y')
    have hy'_ov : y' ∈ overlapDomain H H' i i' :=
      ⟨(H'.compact i').2 hy', hz_src, hz_core, H'.fits i' y' hy'⟩
    obtain ⟨W, hW_open, hy'W, hW_sub, hW_comp⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton
        (isOpen_overlapDomain H H' i i') (singleton_subset_iff.mpr hy'_ov)
    exact ⟨i, W, hW_open, hy'W rfl, hW_comp, hW_sub⟩
  choose i_of W_of hW_open hW_mem hW_rel using hcov
  have hcl_sub : closure (H'.core i') ⊆ ⋃ y' : closure (H'.core i'), W_of y'.1 y'.2 := by
    intro y' hy'; exact mem_iUnion.mpr ⟨⟨y', hy'⟩, hW_mem y' hy'⟩
  obtain ⟨s, hs⟩ := (H'.compact i').1.elim_finite_subcover
    (fun y' : closure (H'.core i') => W_of y'.1 y'.2) (fun y' => hW_open y'.1 y'.2) hcl_sub
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun r => i_of (e r).1.1 (e r).1.2, fun r => W_of (e r).1.1 (e r).1.2,
    fun r => hW_open _ _, fun r => hW_rel _ _, ?_⟩
  intro y' hy'
  have hy's := hs (subset_closure hy')
  rw [mem_iUnion₂] at hy's
  obtain ⟨p, hp, hy'W⟩ := hy's
  exact mem_iUnion.mpr ⟨e.symm ⟨p, hp⟩, by
    have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
    rw [he]
    exact hy'W⟩

private def sourceTransMatrix {a : ThickenedMap J β α} (H H' : Cover a)
    (i : Fin H.count) (i' : Fin H'.count) (y' : PlaneCoord) :
    Matrix (Fin H'.dim) (Fin H.dim) ℝ :=
  fun j' j =>
    H'.frame (fderiv ℝ ((chartAt V (H'.center i')) ∘ (chartAt V (H.center i)).symm)
      (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm y'))))
      (H.frame.symm (Pi.single j 1))) j'

private lemma sourceTransMatrix_contDiffOn {a : ThickenedMap J β α} (H H' : Cover a)
    (i : Fin H.count) (i' : Fin H'.count) (j' : Fin H'.dim) (j : Fin H.dim) :
    ContDiffOn ℝ ∞ (fun u => sourceTransMatrix H H' i i' u j' j) (overlapDomain H H' i i') := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  intro y' hy'
  have hfit : a.u (a.domain.curve.ν ((H'.coord i').symm y')) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i (H.coord i ((H'.coord i').symm y')) (subset_closure hy'.2.2.1)
    rwa [(H.coord i).left_inv hy'.2.1] at h
  have hT_cd : ContDiffAt ℝ ∞ ((chartAt V (H'.center i')) ∘ (chartAt V (H.center i)).symm)
      (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm y')))) :=
    chartTrans_contDiffAt hfit hy'.2.2.2
  have hg_cd : ContDiffAt ℝ ∞ (fun u => chartAt V (H.center i) (a.u (a.domain.curve.ν ((H'.coord i').symm u)))) y' := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H'.coord i').symm y' :=
      (H'.inv i').contMDiffAt ((H'.coord i').open_target.mem_nhds hy'.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) ((H'.coord i').symm y') :=
      a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H.center i))
        (a.u (a.domain.curve.ν ((H'.coord i').symm y'))) :=
      (contMDiffOn_chart (H := V) (x := H.center i)).contMDiffAt
        ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y' (h2.comp y' h1))
  let ev : V →L[ℝ] ℝ := (ContinuousLinearMap.proj j').comp H'.frame.toContinuousLinearMap
  exact (ev.contDiff.contDiffAt.comp y'
    (((hT_cd.fderiv_right (by exact_mod_cast le_top)).comp y' hg_cd).clm_apply contDiffAt_const)).contDiffWithinAt

private lemma source_eq_mulVec {a : ThickenedMap J β α} (H H' : Cover a)
    (i : Fin H.count) (i' : Fin H'.count) (s : Directions a)
    {y' : PlaneCoord} (hy' : y' ∈ overlapDomain H H' i i') (j' : Fin H'.dim) :
    H'.source s i' j' y' =
      ∑ j : Fin H.dim, sourceTransMatrix H H' i i' y' j' j *
        H.source s i j (H.coord i ((H'.coord i').symm y')) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  have hfit : a.u (a.domain.curve.ν ((H'.coord i').symm y')) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i (H.coord i ((H'.coord i').symm y')) (subset_closure hy'.2.2.1)
    rwa [(H.coord i).left_inv hy'.2.1] at h
  have htr := mfderiv_chartAt_eq_fderiv_trans hfit hy'.2.2.2
    (s (a.domain.curve.ν ((H'.coord i').symm y')))
  let w : Fin H.dim → ℝ := fun j => H.source s i j (H.coord i ((H'.coord i').symm y'))
  have hw : H.frame.symm w = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
      (a.u (a.domain.curve.ν ((H'.coord i').symm y'))) (s (a.domain.curve.ν ((H'.coord i').symm y'))) := by
    have hfun : w = H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν ((H'.coord i').symm y'))) (s (a.domain.curve.ν ((H'.coord i').symm y')))) := by
      funext j
      dsimp only [w, Cover.source, Cover.components]
      rw [(H.coord i).left_inv hy'.2.1]
    rw [hfun, H.frame.symm_apply_apply]
  have hw_sum : w = ∑ j : Fin H.dim, w j • (Pi.single j (1 : ℝ) : Fin H.dim → ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  dsimp only [Cover.source, Cover.components, sourceTransMatrix]
  rw [htr, ← hw, hw_sum, map_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → PlaneCoord → ℝ}
    {y : PlaneCoord} (hf : ∀ i ∈ s, ContinuousAt (f i) y) :
    ContinuousAt (fun u => ∑ i ∈ s, f i u) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem source_mem_range {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) (v : M₁.U) :
    M₁.ξ v ∈ Set.range M₂.ξ := by
  have hp := isSobolevExponent_of_order M₁
  have hdim : M₁.H.dim = M₂.H.dim := cover_dim_eq M₁.H M₂.H
  let eDim : Fin M₂.H.dim ≃ Fin M₁.H.dim := finCongr hdim.symm
  have hv_sob := (M₁.source (M₁.ξ v)).1 ⟨v, rfl⟩
  rw [M₂.source]
  intro i₂ j₂
  obtain ⟨N, idx, W, hW_open, hW_rel, hcov⟩ := exists_finite_overlap_cover M₁.H M₂.H i₂
  have hpiece : ∀ r : Fin N,
      IsChartSobolev (W r) k (ENNReal.ofReal p) (M₂.H.source (M₁.ξ v) i₂ j₂) := by
    intro r
    set i₁ := idx r
    set U := overlapDomain M₁.H M₂.H i₁ i₂
    have hU : IsOpen U := isOpen_overlapDomain M₁.H M₂.H i₁ i₂
    let Φ : PlaneCoord → PlaneCoord := fun u => M₁.H.coord i₁ ((M₂.H.coord i₂).symm u)
    obtain ⟨hΦ_cd, hΦ_maps, hΦ_inv⟩ := overlap_phi_smooth M₁.H M₂.H i₁ i₂
    obtain ⟨_, _, V', _, hV'_rel, _, hpull⟩ :=
      chartCalculus.2.1 (Fin M₁.H.dim) U (M₁.H.core i₁) hU (M₁.H.isOpen i₁) Φ hΦ_cd hΦ_maps hΦ_inv
        k (ENNReal.ofReal p) hp (W r) (hW_open r) (hW_rel r)
    let Mat : PlaneCoord → Matrix (Fin M₁.H.dim) (Fin M₁.H.dim) ℝ :=
      fun u j₁' j₁ => sourceTransMatrix M₁.H M₂.H i₁ i₂ u (eDim.symm j₁') j₁
    have hMat_cd : ∀ d : ℕ, ContDiffOn ℝ d (fun u a b => Mat u a b) U := fun d =>
      contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
        (sourceTransMatrix_contDiffOn M₁.H M₂.H i₁ i₂ (eDim.symm a) b).of_le (by exact_mod_cast le_top)
    obtain ⟨_, _, hmul⟩ :=
      chartCalculus.2.2.1 (Fin M₁.H.dim) U hU Mat hMat_cd k (ENNReal.ofReal p) hp
        (W r) (hW_open r) (hW_rel r)
    let f : PlaneCoord → Fin M₁.H.dim → ℝ := fun y j₁ => M₁.H.source (M₁.ξ v) i₁ j₁ y
    have hfV' : IsChartSobolevVec V' k (ENNReal.ofReal p) f := fun j₁ =>
      isChartSobolev_mono_open (subset_closure.trans hV'_rel.2) (hv_sob i₁ j₁).1
    obtain ⟨hfpW, _⟩ := hpull f hfV'
    obtain ⟨hMW, _⟩ := hmul (fun u => f (Φ u)) hfpW
    have heqW : (fun u => (Mat u).mulVec (f (Φ u)) (eDim j₂)) =ᵐ[volume.restrict (W r)]
        M₂.H.source (M₁.ξ v) i₂ j₂ := by
      refine (ae_restrict_iff' (hW_open r).measurableSet).2 (Eventually.of_forall fun u hu => ?_)
      dsimp only [Matrix.mulVec, dotProduct, Mat, f, Φ]
      rw [Equiv.symm_apply_apply]
      exact (source_eq_mulVec M₁.H M₂.H i₁ i₂ (M₁.ξ v) ((subset_closure.trans (hW_rel r).2) hu) j₂).symm
    exact (chartCalculus.1 (W r) (hW_open r) k (ENNReal.ofReal p) hp _ _ heqW (hMW (eDim j₂))).1
  refine ⟨(chartCalculus.2.2.2 (Fin N) (M₂.H.core i₂) (M₂.H.isOpen i₂) W hW_open hcov
    k (ENNReal.ofReal p) hp (fun _ => M₂.H.source (M₁.ξ v) i₂ j₂) hpiece
    (M₂.H.source (M₁.ξ v) i₂ j₂) (fun _ => EventuallyEq.rfl)).1, ?_⟩
  intro y₂ hy₂
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov hy₂)
  have hU := isOpen_overlapDomain M₁.H M₂.H (idx r) i₂
  have hy₂U : y₂ ∈ overlapDomain M₁.H M₂.H (idx r) i₂ := (subset_closure.trans (hW_rel r).2) hr
  have hcont_sum : ContinuousAt (fun u => ∑ j₁ : Fin M₁.H.dim,
      sourceTransMatrix M₁.H M₂.H (idx r) i₂ u j₂ j₁ *
        M₁.H.source (M₁.ξ v) (idx r) j₁ (M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u))) y₂ := by
    refine continuousAt_finset_sum' Finset.univ fun j₁ _ => ContinuousAt.mul ?_ ?_
    · exact ((sourceTransMatrix_contDiffOn M₁.H M₂.H (idx r) i₂ j₂ j₁).continuousOn).continuousAt
        (hU.mem_nhds hy₂U)
    · have hΦ_cont : ContinuousAt (fun u => M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u)) y₂ :=
        ((overlap_phi_smooth M₁.H M₂.H (idx r) i₂).1 0).continuousOn.continuousAt (hU.mem_nhds hy₂U)
      exact ContinuousAt.comp
        (f := fun u => M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u))
        ((hv_sob (idx r) j₁).2.continuousAt ((M₁.H.isOpen (idx r)).mem_nhds hy₂U.2.2.1)) hΦ_cont
  refine (hcont_sum.congr ?_).continuousWithinAt
  filter_upwards [hU.mem_nhds hy₂U] with u hu
  exact (source_eq_mulVec M₁.H M₂.H (idx r) i₂ (M₁.ξ v) hu j₂).symm

theorem target_mem_range {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M₁ M₂ : Model a k p) (y : M₁.Y) :
    M₁.η y ∈ Set.range M₂.η := by
  have hp := isSobolevExponent_of_order M₁
  have hdim : M₁.H.dim = M₂.H.dim := cover_dim_eq M₁.H M₂.H
  let eDim : Fin M₂.H.dim ≃ Fin M₁.H.dim := finCongr hdim.symm
  have hy_all := (M₁.target (M₁.η y)).1 ⟨y, rfl⟩
  have hform : Form a (M₁.η y) := hy_all.1
  have hy_sob := hy_all.2
  rw [M₂.target]
  refine ⟨hform, fun l₂ i₂ j₂ => ?_⟩
  obtain ⟨N, idx, W, hW_open, hW_rel, hcov⟩ := exists_finite_overlap_cover M₁.H M₂.H i₂
  have hpiece : ∀ r : Fin N,
      IsChartSobolev (W r) (k - 1) (ENNReal.ofReal p) (M₂.H.target (M₁.η y) l₂ i₂ j₂) := by
    intro r
    set i₁ := idx r
    set U := overlapDomain M₁.H M₂.H i₁ i₂
    have hU : IsOpen U := isOpen_overlapDomain M₁.H M₂.H i₁ i₂
    let Φ : PlaneCoord → PlaneCoord := fun u => M₁.H.coord i₁ ((M₂.H.coord i₂).symm u)
    obtain ⟨hΦ_cd, hΦ_maps, hΦ_inv⟩ := overlap_phi_smooth M₁.H M₂.H i₁ i₂
    obtain ⟨_, _, V', _, hV'_rel, _, hpull⟩ :=
      chartCalculus.2.1 (Fin 2 × Fin M₁.H.dim) U (M₁.H.core i₁) hU (M₁.H.isOpen i₁) Φ hΦ_cd hΦ_maps hΦ_inv
        (k - 1) (ENNReal.ofReal p) hp (W r) (hW_open r) (hW_rel r)
    let Mat : PlaneCoord → Matrix (Fin 2 × Fin M₁.H.dim) (Fin 2 × Fin M₁.H.dim) ℝ :=
      fun u p' q => targetTransMatrix M₁.H M₂.H i₁ i₂ u (p'.1, eDim.symm p'.2) q
    have hMat_cd : ∀ d : ℕ, ContDiffOn ℝ d (fun u a b => Mat u a b) U := fun d =>
      contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
        (targetTransMatrix_contDiffOn M₁.H M₂.H i₁ i₂ (a.1, eDim.symm a.2) b).of_le (by exact_mod_cast le_top)
    obtain ⟨_, _, hmul⟩ :=
      chartCalculus.2.2.1 (Fin 2 × Fin M₁.H.dim) U hU Mat hMat_cd (k - 1) (ENNReal.ofReal p) hp
        (W r) (hW_open r) (hW_rel r)
    let f : PlaneCoord → (Fin 2 × Fin M₁.H.dim) → ℝ := fun u q => M₁.H.target (M₁.η y) q.1 i₁ q.2 u
    have hfV' : IsChartSobolevVec V' (k - 1) (ENNReal.ofReal p) f := fun q =>
      isChartSobolev_mono_open (subset_closure.trans hV'_rel.2) (hy_sob q.1 i₁ q.2).1
    obtain ⟨hfpW, _⟩ := hpull f hfV'
    obtain ⟨hMW, _⟩ := hmul (fun u => f (Φ u)) hfpW
    have heqW : (fun u => (Mat u).mulVec (f (Φ u)) (l₂, eDim j₂)) =ᵐ[volume.restrict (W r)]
        M₂.H.target (M₁.η y) l₂ i₂ j₂ := by
      refine (ae_restrict_iff' (hW_open r).measurableSet).2 (Eventually.of_forall fun u hu => ?_)
      dsimp only [Matrix.mulVec, dotProduct, Mat, f, Φ]
      rw [Equiv.symm_apply_apply]
      exact (target_eq_mulVec M₁.H M₂.H i₁ i₂ (fun z => (hform z).1)
        ((subset_closure.trans (hW_rel r).2) hu) l₂ j₂).symm
    exact (chartCalculus.1 (W r) (hW_open r) (k - 1) (ENNReal.ofReal p) hp _ _ heqW (hMW (l₂, eDim j₂))).1
  refine ⟨(chartCalculus.2.2.2 (Fin N) (M₂.H.core i₂) (M₂.H.isOpen i₂) W hW_open hcov
    (k - 1) (ENNReal.ofReal p) hp (fun _ => M₂.H.target (M₁.η y) l₂ i₂ j₂) hpiece
    (M₂.H.target (M₁.η y) l₂ i₂ j₂) (fun _ => EventuallyEq.rfl)).1, ?_⟩
  intro y₂ hy₂
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov hy₂)
  have hU := isOpen_overlapDomain M₁.H M₂.H (idx r) i₂
  have hy₂U : y₂ ∈ overlapDomain M₁.H M₂.H (idx r) i₂ := (subset_closure.trans (hW_rel r).2) hr
  have hcont_sum : ContinuousAt (fun u => ∑ q : Fin 2 × Fin M₁.H.dim,
      targetTransMatrix M₁.H M₂.H (idx r) i₂ u (l₂, j₂) q *
        M₁.H.target (M₁.η y) q.1 (idx r) q.2 (M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u))) y₂ := by
    refine continuousAt_finset_sum' Finset.univ fun q _ => ContinuousAt.mul ?_ ?_
    · exact ((targetTransMatrix_contDiffOn M₁.H M₂.H (idx r) i₂ (l₂, j₂) q).continuousOn).continuousAt
        (hU.mem_nhds hy₂U)
    · have hΦ_cont : ContinuousAt (fun u => M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u)) y₂ :=
        ((overlap_phi_smooth M₁.H M₂.H (idx r) i₂).1 0).continuousOn.continuousAt (hU.mem_nhds hy₂U)
      exact ContinuousAt.comp
        (f := fun u => M₁.H.coord (idx r) ((M₂.H.coord i₂).symm u))
        ((hy_sob q.1 (idx r) q.2).2.continuousAt ((M₁.H.isOpen (idx r)).mem_nhds hy₂U.2.2.1)) hΦ_cont
  refine (hcont_sum.congr ?_).continuousWithinAt
  filter_upwards [hU.mem_nhds hy₂U] with u hu
  exact (target_eq_mulVec M₁.H M₂.H (idx r) i₂ (fun z => (hform z).1) hu l₂ j₂).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivSameOrder
