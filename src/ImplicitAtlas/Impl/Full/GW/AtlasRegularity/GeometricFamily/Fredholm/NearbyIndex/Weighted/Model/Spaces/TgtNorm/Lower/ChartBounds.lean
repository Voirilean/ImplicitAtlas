import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower.Bridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmoothHelpers
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Local
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic

/-!
# Chart and compact-cylinder lower bounds for `XT3_GW_WMODEL_TGT_NORM_LOWER`

Establishes:
1. `isOpen_puncturedCore_model` and `puncturedCore_inl_eq`.
2. `core_chart_lower_bound`: bounds each core disk `a i` from `CompactSq` by `C * tgtNorm²`.
3. `tgtMap_isChartSobolevVec`: `(A.tgtMap w η).1 a` lies in `W^{k-1,2}` on `puncturedCore a`.
4. `compact_cyl_lower_bound`: bounds the unweighted `pieceJets` L² integral of `neckForm` on
   any open rectangle `(0, 1) × (0, T)` whose closure maps into `coreSurf` by `C * tgtNorm²`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators ENNReal Topology Pointwise
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

lemma isChartSobolev_congr_ae {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞}
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) (hf : IsChartSobolev U k p f) :
    IsChartSobolev U k p g := by
  rcases hf with ⟨G, hG⟩
  exact ⟨G, (hasChartWeakJet_congr h G).mp hG⟩

/-! ### 1. Punctured core openness and core disk identity -/
lemma isOpen_puncturedCore_model {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) := by
  let A := modelWeightedAtlasData hg hp
  have heq : A.dummyData.puncturedCore a = A.S.core a ∩ A.dummyData.puncturedTarget a := by
    ext y
    exact ⟨fun hy => ⟨hy.1, (subset_closure.trans (A.S.relCompact_core a).2) hy.1, hy.2⟩,
      fun hy => ⟨hy.1, hy.2.2⟩⟩
  rw [heq]
  exact (A.S.isOpen_core a).inter
    (A.dummyData.isOpen_puncturedTarget_of_separated A.separatedAtlas a)

lemma puncturedCore_inl_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl i) = disk 1 := by
  let A := modelWeightedAtlasData hg hp
  ext y
  constructor
  · intro hy; exact hy.1
  · intro hy
    refine ⟨hy, ?_⟩
    intro hex
    rw [CylindricalEllipticData.excisedSurf, Set.mem_iUnion] at hex
    rcases hex with ⟨e, z, hz, hzeq⟩
    have hy2 : y ∈ disk 2 := by
      simp only [disk, Metric.mem_ball, dist_zero_right] at hy ⊢; linarith
    have hdisk_mem : g.c.pos p i y ∈ g.c.disks p 2 := ⟨i, y, hy2, rfl⟩
    have hz1 : z ∈ disk 1 := (modelEndGeom hg hp e).excised_sub hz
    have hz_norm : ‖planeToC z‖ < Real.exp (-1) := by
      rw [norm_planeToC]
      have hz_le : ‖z‖ ≤ Real.exp (-2) := by
        simpa [A, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
          WeightedEndGeom.toCylindricalEnd, modelWeightedAtlasData, modelEndGeom,
          Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt hz_le (Real.exp_lt_exp.mpr (by norm_num))
    have hnu : g.c.pos p i y =
        g.c.pair p e.1.1 (if e.1.2 then (planeToC z, 0) else (0, planeToC z)) := by
      have h1 : (g.D.norm p).ν (nodeDiscMap hg hp e z) = (g.D.norm p).ν (g.c.patch p i y) :=
        congrArg (g.D.norm p).ν hzeq
      rw [nodeDiscMap_nu hg hp e hz1] at h1
      exact h1.symm
    have hmid_mem : g.c.pos p i y ∈ g.c.middle p (Real.exp (-1)) := by
      refine ⟨e.1.1, (if e.1.2 then (planeToC z, 0) else (0, planeToC z)), ?_, hnu.symm⟩
      cases e.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, ann, mem_setOf_eq,
        mul_zero, zero_mul, norm_zero]
      · exact ⟨e.2.symm, Real.exp_pos _, hz_norm⟩
      · exact ⟨e.2.symm, hz_norm, Real.exp_pos _⟩
    exact Set.disjoint_left.mp (hg.2.1.2 p hp).2.2.1 hdisk_mem hmid_mem

/-! ### 2. `CompactSq` → `IsChartSobolevVec` on `disk 1` -/

lemma isChartSobolevVec_of_compactSq {ι : Type} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    {f : PlaneCoord → ι → ℝ} {r : ℝ} (hC : CompactSq m f r) :
    IsChartSobolevVec (disk 1) m 2 f := by
  obtain ⟨_, J, hJ, hwf, -⟩ := hC
  have hsub : disk 1 ⊆ disk 2 := fun x hx => by
    simp only [disk, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
  have hJ1 : HasCovJet (disk 1) 0 m f J := hasCovJet_mono hsub Metric.isOpen_ball.measurableSet hJ
  have hint_E : IntegrableOn (fun x => ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J x j) ^ 2)
      (disk 1) volume := by
    have h1 : Integrable (fun x => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J x j) ^ 2) *
        Real.exp (2 * (0 : ℝ) * (0 : ℝ))) (volume.restrict (disk 1)) := hwf
    simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using h1
  intro i
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab x =>
    if ab = (0, 0) then f x i else J (multiWord ab) x i
  refine ⟨H, fun ab hab => ?_⟩
  have hweak : chartWeakDerivMulti (disk 1) ab (fun x => f x i) (H ab) := by
    have hlen : (multiWord ab).length ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab; simpa using hab.2
    unfold chartWeakDerivMulti
    rw [← multiWord_map_planeDir]
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte, multiWord, List.replicate_zero, List.append_nil, List.map_nil]
      exact EventuallyEq.rfl
    · simp only [H, h0, ↓reduceIte]
      exact chartWeakCovWord_zero_to_derivWord (hJ1 (multiWord ab) hlen) i
  have hmeas : AEStronglyMeasurable (H ab) (volume.restrict (disk 1)) := by
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      have h1 := hJ1 [0] (by simpa using hm)
      rcases h1 with ⟨mid, hmid, h', hh', -⟩
      have hloc_mid : LocallyIntegrableOn (fun x => mid x i) (disk 1) volume := (hh' i).1
      have hae_mid : (fun x => f x i) =ᵐ[volume.restrict (disk 1)] (fun x => mid x i) :=
        hmid.mono fun x hx => congrFun hx i
      exact hloc_mid.aestronglyMeasurable.congr hae_mid.symm
    · have hne : chartDirectionWord ab ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [chartDirectionWord, List.length_append, List.length_replicate,
          List.length_nil] at this
        exact h0 (Prod.ext (by omega) (by omega))
      cases hword : chartDirectionWord ab with
      | nil => exact absurd hword hne
      | cons v rest =>
        rw [chartWeakDerivMulti, hword] at hweak
        rcases hweak with ⟨_, _, hd⟩
        exact hd.2.1.aestronglyMeasurable
  have hbound : ∀ x, (H ab x) ^ 2 ≤ ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J x j) ^ 2 := by
    intro x
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      have hnn : 0 ≤ frameNormSq (f x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (f x i) ^ 2 ≤ (pieceJets 0 f J x 0) ^ 2 := by
        rw [pieceJets, sub_zero, Real.sq_sqrt hnn]
        exact Finset.single_le_sum (f := fun i' => (f x i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f J x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m)))
    · simp only [H, h0, ↓reduceIte]
      have hpos : 1 ≤ ab.1 + ab.2 := by
        rcases ab with ⟨a, b⟩
        by_contra hc; push_neg at hc
        exact h0 (Prod.ext (by omega) (by omega))
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ab.1 + ab.2 ≠ 0)
      have hnn : 0 ≤ covTensorNormSq J (j' + 1) x :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (J (multiWord ab) x i) ^ 2 ≤ (pieceJets 0 f J x (j' + 1)) ^ 2 := by
        rw [pieceJets, Real.sq_sqrt hnn]
        have := sq_le_covTensorNormSq J (multiWord ab) x i
        rwa [multiWord_length, hj'] at this
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f J x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
  have hsq_int : Integrable (fun x => (H ab x) ^ 2) (volume.restrict (disk 1)) := by
    refine hint_E.mono' (hmeas.pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x
  exact ⟨hweak, (memℒp_two_iff_integrable_sq hmeas).mpr hsq_int⟩

/-! ### 3. Smoothness of derivative ratios and frame-change matrices -/

lemma contDiffAt_deriv_ratio {I : Context} {g : G I} {p : g.D.P}
    {f₁ f₂ : PlaneCoord → g.D.Riem p} {φ : PlaneCoord → PlaneCoord}
    {s₁ s₂ : Set PlaneCoord} {y₀ : PlaneCoord} {v₁ v₂ : PlaneCoord}
    (hs₁ : IsOpen s₁) (hy₀₁ : y₀ ∈ s₁)
    (hf₁ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₁ s₁)
    (hs₂ : IsOpen s₂) (hy₀₂ : φ y₀ ∈ s₂)
    (hf₂ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₂ s₂)
    (hφ : ContDiffAt ℝ ∞ φ y₀)
    (heq_pt : ∀ᶠ y in 𝓝 y₀, f₁ y = f₂ (φ y))
    (hne : g.deriv p f₂ (φ y₀) v₂ ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => g.deriv p f₁ y v₁ / g.deriv p f₂ (φ y) v₂) y₀ := by
  let x₀ : g.D.Riem p := f₁ y₀
  let e : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x₀
  have hx₀_e : x₀ ∈ e.source := mem_chart_source ℂ x₀
  have heq0 : x₀ = f₂ (φ y₀) := heq_pt.self_of_nhds
  have hf₁_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₁ y₀ :=
    hf₁.contMDiffAt (hs₁.mem_nhds hy₀₁)
  have hf₂_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₂ (φ y₀) :=
    hf₂.contMDiffAt (hs₂.mem_nhds hy₀₂)
  have hf₁_nhds : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₁ y :=
    Filter.Eventually.mono (hs₁.mem_nhds hy₀₁) fun y hy => hf₁.contMDiffAt (hs₁.mem_nhds hy)
  have hf₂_nhds : ∀ᶠ z in 𝓝 (φ y₀), ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f₂ z :=
    Filter.Eventually.mono (hs₂.mem_nhds hy₀₂) fun z hz => hf₂.contMDiffAt (hs₂.mem_nhds hz)
  have h1_sm : ContDiffAt ℝ ∞ (e ∘ f₁) y₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt
        (e.open_source.mem_nhds hx₀_e)).comp y₀ hf₁_at)
  have h2_sm : ContDiffAt ℝ ∞ (e ∘ f₂) (φ y₀) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt
        (e.open_source.mem_nhds (heq0 ▸ hx₀_e))).comp (φ y₀) hf₂_at)
  let num : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ f₁) y v₁
  let den : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ f₂) (φ y) v₂
  have hnum_sm : ContDiffAt ℝ ∞ num y₀ :=
    (h1_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hden_sm : ContDiffAt ℝ ∞ den y₀ :=
    ((h2_sm.fderiv_right (m := ∞) (by simp)).comp y₀ hφ).clm_apply contDiffAt_const
  have hrel : ∀ᶠ y in 𝓝 y₀,
      g.deriv p f₁ y v₁ / g.deriv p f₂ (φ y) v₂ = num y / den y ∧
      (y = y₀ → den y ≠ 0) := by
    filter_upwards [hf₁_nhds, hφ.continuousAt.eventually hf₂_nhds, heq_pt,
      hf₁_at.continuousAt.eventually (e.open_source.mem_nhds hx₀_e)] with y hfy₁ hfy₂ hpt hye
    let x := f₁ y
    let e' : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x
    have hx_e' : x ∈ e'.source := mem_chart_source ℂ x
    have hch_holo : DifferentiableAt ℂ (e ∘ e'.symm) (e' x) := by
      have ha : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e'.symm (e' x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_target.mem_nhds (e'.map_source hx_e'))
      have hb : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (e'.symm (e' x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_source.mem_nhds (by rw [e'.left_inv hx_e']; exact hye))
      exact (contMDiffAt_iff_contDiffAt.mp (hb.comp (e' x) ha)).differentiableAt (by simp)
    have hch_inv : DifferentiableAt ℂ (e' ∘ e.symm) (e x) := by
      have ha : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hye))
      have hb : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e' (e.symm (e x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_source.mem_nhds (by rw [e.left_inv hye]; exact hx_e'))
      exact (contMDiffAt_iff_contDiffAt.mp (hb.comp (e x) ha)).differentiableAt (by simp)
    have hlam_ne : deriv (e ∘ e'.symm) (e' x) ≠ 0 := by
      have hcomp_id : ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) =ᶠ[𝓝 (e' x)] id := by
        have hopen_t : IsOpen (e'.symm.trans e).source := (e'.symm.trans e).open_source
        have hmem : e' x ∈ (e'.symm.trans e).source :=
          ⟨e'.map_source hx_e', by change e'.symm (e' x) ∈ e.source; rw [e'.left_inv hx_e']; exact hye⟩
        filter_upwards [hopen_t.mem_nhds hmem] with w hw
        have hw1 : w ∈ e'.target := hw.1
        have hw2 : e'.symm w ∈ e.source := hw.2
        change e' (e.symm (e (e'.symm w))) = w
        rw [e.left_inv hw2, e'.right_inv hw1]
      have h1 : deriv ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) (e' x) = 1 := by
        rw [hcomp_id.deriv_eq, deriv_id]
      have h2 := deriv_comp (e' x) (by simpa [Function.comp_def, e'.left_inv hx_e'] using hch_inv)
        hch_holo
      intro h0
      rw [h0, mul_zero] at h2
      exact one_ne_zero (h1.symm.trans h2)
    have hch_r : HasFDerivAt (e ∘ e'.symm)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x))).restrictScalars ℝ)
        (e' x) :=
      (hch_holo.hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have hnum_eq : num y = deriv (e ∘ e'.symm) (e' x) * g.deriv p f₁ y v₁ := by
      have hmd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f₁ y := hfy₁.mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f₁ y = fderiv ℝ (e' ∘ f₁) y := by
        rw [hmd.mfderiv]; simp [e', x, extChartAt, fderivWithin_univ, Function.comp_def]
      have hev : (e ∘ f₁) =ᶠ[𝓝 y] ((e ∘ e'.symm) ∘ (e' ∘ f₁)) := by
        filter_upwards [hmd.continuousAt (e'.open_source.mem_nhds hx_e')] with w hw
        change e (f₁ w) = e (e'.symm (e' (f₁ w))); rw [e'.left_inv hw]
      have hda : DifferentiableAt ℝ (e' ∘ f₁) y :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
            (e'.open_source.mem_nhds hx_e')).comp y hfy₁)).differentiableAt (by simp)
      have hcomp_fd := (hch_r.comp y hda.hasFDerivAt).fderiv
      dsimp only [num]
      rw [hev.fderiv_eq, hcomp_fd, ContinuousLinearMap.comp_apply]
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x)))
        ((fderiv ℝ (e' ∘ f₁) y) v₁) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
        smul_eq_mul, mul_comm, G.deriv, hmf]
      rfl
    have hden_eq : den y = deriv (e ∘ e'.symm) (e' x) * g.deriv p f₂ (φ y) v₂ := by
      have hmd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f₂ (φ y) :=
        hfy₂.mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f₂ (φ y) = fderiv ℝ (e' ∘ f₂) (φ y) := by
        rw [hmd.mfderiv]; simp [e', x, hpt, extChartAt, fderivWithin_univ, Function.comp_def]
      have hev : (e ∘ f₂) =ᶠ[𝓝 (φ y)] ((e ∘ e'.symm) ∘ (e' ∘ f₂)) := by
        filter_upwards [hmd.continuousAt (e'.open_source.mem_nhds (hpt ▸ hx_e'))] with w hw
        change e (f₂ w) = e (e'.symm (e' (f₂ w))); rw [e'.left_inv hw]
      have hda : DifferentiableAt ℝ (e' ∘ f₂) (φ y) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
            (e'.open_source.mem_nhds (hpt ▸ hx_e'))).comp (φ y) hfy₂)).differentiableAt (by simp)
      have hch_r₂ : HasFDerivAt (e ∘ e'.symm)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x))).restrictScalars ℝ)
          ((e' ∘ f₂) (φ y)) := by
        change HasFDerivAt (e ∘ e'.symm) _ (e' (f₂ (φ y)))
        rw [← hpt]; exact hch_r
      have hcomp_fd := (hch_r₂.comp (φ y) hda.hasFDerivAt).fderiv
      dsimp only [den]
      rw [hev.fderiv_eq, hcomp_fd, ContinuousLinearMap.comp_apply]
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x)))
        ((fderiv ℝ (e' ∘ f₂) (φ y)) v₂) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
        smul_eq_mul, mul_comm, G.deriv, hmf]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hlam_ne]
    · rintro rfl; rw [hden_eq]; exact mul_ne_zero hlam_ne hne
  have hden0 : den y₀ ≠ 0 := (hrel.self_of_nhds).2 rfl
  have hinv_sm : ContDiffAt ℝ ∞ (fun y => (den y)⁻¹) y₀ :=
    ((contDiffAt_inv ℝ hden0 : ContDiffAt ℝ ∞ (Inv.inv : ℂ → ℂ) (den y₀))).comp y₀ hden_sm
  have hdiv_sm : ContDiffAt ℝ ∞ (fun y => num y / den y) y₀ := by
    simpa only [div_eq_mul_inv] using hnum_sm.mul hinv_sm
  exact hdiv_sm.congr_of_eventuallyEq (hrel.mono fun _ hy => hy.1)

/-- Smoothness of `y ↦ g.nodeFrame j (g.tube.pt (s y).1 (g.node j) (s y).2)` for a smooth
tangent-bundle section `s` whose base stays in `g.tube.target` with `g.node j` on `S`. -/
lemma contDiffOn_anchored_section {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.D.N) {S : Set PlaneCoord} {s : PlaneCoord → I.TX}
    (hs : letI := I.J.ac.manifold; ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s S)
    (htgt : ∀ y ∈ S, ((s y).1, g.node j) ∈ g.tube.target) :
    ContDiffOn ℝ ∞ (fun y => g.nodeFrame j (g.tube.pt (s y).1 (g.node j) (s y).2)) S := by
  letI := I.J.ac.manifold
  have hpt_sm := hg.2.2.2.1.2.2.2.2.1
  have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
      (fun y => (s y, g.node j)) S := hs.prod_mk contMDiffOn_const
  have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨g.node j, g.tube.pt (s y).1 (g.node j) (s y).2⟩ : I.TX)) S :=
    hpt_sm.comp hpair (fun y hy => htgt y hy)
  let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _) (g.node j)
  have hx0 : g.node j ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g.node j)
  let L : I.V ≃L[ℝ] I.V := tr.continuousLinearEquivAt ℝ (g.node j) hx0
  have htr_m : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
      (fun y => tr ⟨g.node j, g.tube.pt (s y).1 (g.node j) (s y).2⟩) S :=
    (tr.contMDiffOn (IB := 𝓘(ℝ, I.V)) (n := ∞)).comp hcomp (fun _ _ => by
      change (⟨g.node j, _⟩ : I.TX) ∈ tr.source
      rw [tr.mem_source]; exact hx0)
  have htr : ContDiffOn ℝ ∞ (fun y => L (g.tube.pt (s y).1 (g.node j) (s y).2)) S := by
    have hsnd_m : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
        (fun y => (tr ⟨g.node j, g.tube.pt (s y).1 (g.node j) (s y).2⟩).2) S :=
      contMDiff_snd.comp_contMDiffOn htr_m
    exact (contMDiffOn_iff_contDiffOn.mp hsnd_m).congr fun _ _ => rfl
  haveI : T2Space I.V := ⟨fun x y hxy => by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle_right x y z, dist_comm z x, dist_comm z y]⟩
  haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame j).symm
  let F : I.V →L[ℝ] I.R :=
    ((g.nodeFrame j).toLinearMap.comp L.symm.toLinearMap).toContinuousLinearMap
  exact (F.contDiff.comp_contDiffOn htr).congr (fun y _ => by
    dsimp only [Function.comp_apply, F]
    rw [LinearMap.coe_toContinuousLinearMap']
    change g.nodeFrame j (g.tube.pt (s y).1 (g.node j) (s y).2) =
      g.nodeFrame j (L.symm (L (g.tube.pt (s y).1 (g.node j) (s y).2)))
    rw [L.symm_apply_apply])

/-! ### 4. Core disk lower bound -/

/-- Transition matrix expressing `coreForm (1, ·)` in terms of `coreForm (0, ·)` on `disk 2`. -/
def coreDirMatrix {I : Context} {g : G I} {p : g.D.P}
    (i : Fin g.c.m) (z : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  let c : ℂ := g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)
  LinearMap.toMatrix'
    ((g.frame i z).toLinearMap.comp
      ((complexEndo I (g.u p (g.c.pos p i z)) c).comp
        (g.frame i z).symm.toLinearMap))

lemma coreDirMatrix_contDiffOn {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContDiffOn ℝ ∞ (fun z r c => coreDirMatrix (g := g) (p := p) i z r c) (disk 2) := by
  letI := I.J.ac.manifold
  have hdisk2 : IsOpen (disk 2) := Metric.isOpen_ball
  have hpatch_sm := ((hg.2.1.2 p hp).2.2.2.1 i).1
  have hc_on : ContDiffOn ℝ ∞
      (fun z => g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0))
      (disk 2) := by
    intro z₀ hz₀
    have hne0 : g.deriv p (g.c.patch p i) z₀ (planeDir 0) ≠ 0 := by
      have hbij := ((hg.2.1.2 p hp).2.2.2.1 i).2 z₀ hz₀ |>.2
      intro h0
      have hdir_ne : (planeDir 0 : PlaneCoord) ≠ 0 := by
        intro h; have := congrArg (fun v : PlaneCoord => v 0) h; simp [planeDir] at this
      exact hdir_ne (hbij.1 (h0.trans (map_zero _).symm))
    exact (contDiffAt_deriv_ratio (f₁ := g.c.patch p i) (f₂ := g.c.patch p i) (φ := id)
      (v₁ := planeDir 1) (v₂ := planeDir 0)
      hdisk2 hz₀ hpatch_sm hdisk2 hz₀ hpatch_sm
      contDiffAt_id (Filter.Eventually.of_forall fun _ => rfl) hne0).contDiffWithinAt
  have hre_on : ContDiffOn ℝ ∞
      (fun z => (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)).re)
      (disk 2) := Complex.reCLM.contDiff.comp_contDiffOn hc_on
  have him_on : ContDiffOn ℝ ∞
      (fun z => (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)).im)
      (disk 2) := Complex.imCLM.contDiff.comp_contDiffOn hc_on
  rw [contDiffOn_pi]
  intro r
  rw [contDiffOn_pi]
  intro col
  let v₀ : I.R := Pi.single col (1 : ℝ)
  have hs := contMDiffOn_srcTriv_symm hg hp (.inl i) v₀
  have hJs := I.J.smooth.comp_contMDiffOn hs
  have hv1 := contDiffOn_srcTriv_snd hg hp (.inl i) (modelChart_isOpen_target hg hp (.inl i))
    contDiffOn_id (fun _ hz => hz) hs (fun _ _ => rfl)
  have hv2 := contDiffOn_srcTriv_snd hg hp (.inl i) (modelChart_isOpen_target hg hp (.inl i))
    contDiffOn_id (fun _ hz => hz) hJs (fun _ _ => rfl)
  have hcomb : ContDiffOn ℝ ∞
      (fun z =>
        (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)).re *
          modelSrcTriv hg hp (.inl i) ((modelChart hg hp (.inl i)).symm z)
            ((modelSrcTriv hg hp (.inl i) ((modelChart hg hp (.inl i)).symm z)).symm v₀) r -
        (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)).im *
          modelSrcTriv hg hp (.inl i) ((modelChart hg hp (.inl i)).symm z)
            (I.J.ac.endo (g.u p ((g.D.norm p).ν ((modelChart hg hp (.inl i)).symm z)))
              ((modelSrcTriv hg hp (.inl i) ((modelChart hg hp (.inl i)).symm z)).symm v₀)) r)
      (disk 2) :=
    (hre_on.mul ((contDiff_apply ℝ ℝ r).comp_contDiffOn hv1)).sub
      (him_on.mul ((contDiff_apply ℝ ℝ r).comp_contDiffOn hv2))
  refine hcomb.congr fun z hz => ?_
  have hrinv : (coreDiskChart hg hp i) ((coreDiskChart hg hp i).symm z) = z :=
    (coreDiskChart hg hp i).right_inv hz
  have hcol_eq : coreDirMatrix (g := g) (p := p) i z r col =
      (coreDirMatrix (g := g) (p := p) i z).mulVec v₀ r := by
    simp [v₀, Matrix.mulVec_single]
  rw [hcol_eq]
  unfold coreDirMatrix
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, complexEndo_apply,
    map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    modelSrcTriv, modelChart, hrinv]
  rfl

lemma core_chart_lower_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (ai : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      CompactSq (g.D.k - 1) (g.coreForm p (w.form p η) i) ai →
      ai ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
  dsimp only
  let A := modelWeightedAtlasData hg hp
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hm : 1 ≤ g.D.k - 1 := by omega
  obtain ⟨Cm, hCm_pos, hCm⟩ := matrixMultiplier (G.UnitFrame (I := I)) (disk 2) Metric.isOpen_ball
    (coreDirMatrix (g := g) (p := p) i)
    (fun r => (coreDirMatrix_contDiffOn hg hp i).of_le (WithTop.coe_le_coe.mpr le_top))
    (g.D.k - 1) 2 isSobolevExponent_two (disk 1) Metric.isOpen_ball (isChartRelCompact_disk (by norm_num) (by norm_num))
  refine ⟨(2 : ℝ) ^ g.D.k * (1 + Cm) ^ 2, by positivity, fun η ai hT hC => ?_⟩
  have hsob_full : IsChartSobolevVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i) :=
    isChartSobolevVec_of_compactSq hm hC
  have heq0 : ∀ z ∈ disk 1, ∀ r : G.UnitFrame (I := I),
      g.coreForm p (w.form p η) i z (0, r) = (A.tgtMap w η).1 (.inl i) z r := by
    intro z hz r
    have hz2 : z ∈ disk 2 := by
      simp only [disk, Metric.mem_ball, dist_zero_right] at hz ⊢; linarith
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i z) = z := (coreDiskChart hg hp i).right_inv hz2
    change g.frame i z (w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 0))) r =
      g.frame i ((coreDiskChart hg hp i) (g.c.patch p i z))
        (w.form p η (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) ((coreDiskChart hg hp i) (g.c.patch p i z)) (planeDir 0))) r
    rw [hrinv]
  have heq1 : ∀ z ∈ disk 1, ∀ r : G.UnitFrame (I := I),
      g.coreForm p (w.form p η) i z (1, r) =
        ((coreDirMatrix (g := g) (p := p) i z).mulVec ((A.tgtMap w η).1 (.inl i) z)) r := by
    intro z hz r
    have hz2 : z ∈ disk 2 := by
      simp only [disk, Metric.mem_ball, dist_zero_right] at hz ⊢; linarith
    have hne0 : g.deriv p (g.c.patch p i) z (planeDir 0) ≠ 0 := by
      have hbij := ((hg.2.1.2 p hp).2.2.2.1 i).2 z hz2 |>.2
      intro h0
      have hdir_ne : (planeDir 0 : PlaneCoord) ≠ 0 := by
        intro h; have := congrArg (fun v : PlaneCoord => v 0) h; simp [planeDir] at this
      exact hdir_ne (hbij.1 (h0.trans (map_zero _).symm))
    obtain ⟨⟨l, hl⟩, _, hanti⟩ := hT.1 (g.c.patch p i z)
    have hvec : g.deriv p (g.c.patch p i) z (planeDir 1) =
        (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0)) *
          g.deriv p (g.c.patch p i) z (planeDir 0) :=
      (div_mul_cancel₀ _ hne0).symm
    have hca : w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 1)) =
        complexEndo I (g.u p (g.c.pos p i z))
          (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0))
          (w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 0))) := by
      have h1 := complexEndo_antilinear I (g.u p (g.c.pos p i z)) l
        (by simpa [hl] using hanti)
        (g.deriv p (g.c.patch p i) z (planeDir 1) / g.deriv p (g.c.patch p i) z (planeDir 0))
        (g.deriv p (g.c.patch p i) z (planeDir 0))
      rw [← hvec, ← hl] at h1
      exact h1
    have h0z : (A.tgtMap w η).1 (.inl i) z =
        g.frame i z (w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 0))) := by
      funext s; exact (heq0 z hz s).symm
    unfold coreDirMatrix
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change g.frame i z (w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 1))) r =
      g.frame i z (complexEndo I (g.u p (g.c.pos p i z)) _ ((g.frame i z).symm ((A.tgtMap w η).1 (.inl i) z))) r
    rw [h0z, LinearEquiv.symm_apply_apply, hca]
  have hsob0 : IsChartSobolevVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i)) := by
    intro r
    have h := hsob_full (0, r)
    exact isChartSobolev_congr_ae
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz => heq0 z hz r) h
  have hmul_b := (hCm ((A.tgtMap w η).1 (.inl i)) hsob0).2
  have hcnorm_le : chartSobolevNormVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i) ≤
      (1 + Cm) * chartSobolevNormVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i)) := by
    unfold chartSobolevNormVec
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hs0 : (∑ r : G.UnitFrame (I := I),
        chartSobolevNorm (disk 1) (g.D.k - 1) 2 (fun z => g.coreForm p (w.form p η) i z (0, r))) =
        ∑ r : G.UnitFrame (I := I),
        chartSobolevNorm (disk 1) (g.D.k - 1) 2 (fun z => (A.tgtMap w η).1 (.inl i) z r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact chartSobolevNorm_congr_ae
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz => heq0 z hz r)
    have hs1 : (∑ r : G.UnitFrame (I := I),
        chartSobolevNorm (disk 1) (g.D.k - 1) 2 (fun z => g.coreForm p (w.form p η) i z (1, r))) =
        ∑ r : G.UnitFrame (I := I),
        chartSobolevNorm (disk 1) (g.D.k - 1) 2
          (fun z => ((coreDirMatrix (g := g) (p := p) i z).mulVec ((A.tgtMap w η).1 (.inl i) z)) r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact chartSobolevNorm_congr_ae
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz => heq1 z hz r)
    rw [hs0, hs1]
    change chartSobolevNormVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i)) +
        chartSobolevNormVec (disk 1) (g.D.k - 1) 2
          (fun z => (coreDirMatrix (g := g) (p := p) i z).mulVec ((A.tgtMap w η).1 (.inl i) z)) ≤
      (1 + Cm) * chartSobolevNormVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i))
    linarith
  have hcore_le : chartSobolevNormVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i)) ≤
      tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    rw [← puncturedCore_inl_eq hg hp i]
    exact core_le_tgtNorm (D := A.dummyData) (k := g.D.k) (δb := g.D.δ) (δm := 1 / 2)
      (A.tgtMap w η) (.inl i)
  obtain ⟨_, J, hJ, -, hai_eq⟩ := hC
  have hsub : disk 1 ⊆ disk 2 := fun x hx => by
    simp only [disk, Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
  have hJ1 : HasCovJet (disk 1) 0 (g.D.k - 1) (g.coreForm p (w.form p η) i) J :=
    hasCovJet_mono hsub Metric.isOpen_ball.measurableSet hJ
  have hai_int : ai = ∫ x in disk 1,
      ∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2 := by
    simpa only [zero_add, weightedIntegral, mul_zero, zero_mul, Real.exp_zero, mul_one] using hai_eq
  have hwsq := (weightedSq_le_chartSobolevNormVec_sq Metric.isOpen_ball hJ1 hsob_full).2
  have hk_eq : g.D.k - 1 + 1 = g.D.k := by omega
  have hnn1 : 0 ≤ chartSobolevNormVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i) :=
    cnorm_nonneg _ _ _
  have hnn2 : 0 ≤ (1 + Cm) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) :=
    mul_nonneg (by linarith) (tgtNorm_nonneg _)
  have hsq_le : (chartSobolevNormVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i)) ^ 2 ≤
      ((1 + Cm) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    have h1 : chartSobolevNormVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i) ≤
        (1 + Cm) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) :=
      hcnorm_le.trans (mul_le_mul_of_nonneg_left hcore_le (by linarith))
    nlinarith
  rw [hai_int]
  calc ∫ x in disk 1,
          ∑ j ∈ Finset.range (g.D.k - 1 + 1), (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2
      ≤ (2 : ℝ) ^ (g.D.k - 1 + 1) *
          (chartSobolevNormVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (w.form p η) i)) ^ 2 := hwsq
    _ ≤ (2 : ℝ) ^ g.D.k * ((1 + Cm) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
        rw [hk_eq]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (2 : ℝ) ^ g.D.k * (1 + Cm) ^ 2 *
          (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by ring

/-! ### 5. `IsChartSobolevVec` of `(A.tgtMap w η).1 a` on `puncturedCore a` -/

/-- Local smooth logarithm inverting `endToDisc` around any `z₀ ≠ 0`. -/
def localEndLog (z₀ : PlaneCoord) : PlaneCoord → PlaneCoord :=
  let w₀ : ℂ := planeToC z₀
  let y₀ : PlaneCoord := plane (-Real.log ‖w₀‖) (-Complex.arg w₀ / (2 * Real.pi))
  fun z => y₀ + discLogInvCLM (Complex.log (planeToC z / w₀))

lemma localEndLog_eventually_contDiffAt {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (localEndLog z₀) z := by
  let w₀ : ℂ := planeToC z₀
  have hw₀ : w₀ ≠ 0 := by intro h; exact hz₀ (planeToC.injective (h.trans (map_zero _).symm))
  have hslit0 : planeToC z₀ / w₀ ∈ Complex.slitPlane := by
    change w₀ / w₀ ∈ Complex.slitPlane; rw [div_self hw₀]; exact Complex.one_mem_slitPlane
  have hlog_on : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
    fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
  have hlog_cd : ContDiffOn ℂ ∞ Complex.log Complex.slitPlane :=
    hlog_on.contDiffOn Complex.isOpen_slitPlane
  have hcont : Continuous (fun z : PlaneCoord => planeToC z / w₀) :=
    planeToC.continuous.div_const w₀
  filter_upwards [hcont.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit0)] with z hz
  have hdiv : ContDiffAt ℝ ∞ (fun w : PlaneCoord => planeToC w / w₀) z :=
    planeToC.contDiff.contDiffAt.div_const w₀
  have hlog : ContDiffAt ℝ ∞ Complex.log (planeToC z / w₀) :=
    (hlog_cd.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hz)).restrict_scalars ℝ
  have hlog_div : ContDiffAt ℝ ∞ (Complex.log ∘ fun w : PlaneCoord => planeToC w / w₀) z :=
    hlog.comp z hdiv
  have hcomp : ContDiffAt ℝ ∞ (discLogInvCLM ∘ (Complex.log ∘ fun w : PlaneCoord => planeToC w / w₀)) z :=
    (discLogInvCLM.contDiff.contDiffAt (x := Complex.log (planeToC z / w₀))).comp z hlog_div
  exact contDiffAt_const.add hcomp

lemma localEndLog_contDiffAt {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (localEndLog z₀) z₀ :=
  (localEndLog_eventually_contDiffAt hz₀).self_of_nhds

lemma localEndLog_right_inv {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, endToDisc (localEndLog z₀ z) = z := by
  let w₀ : ℂ := planeToC z₀
  have hw₀ : w₀ ≠ 0 := by intro h; exact hz₀ (planeToC.injective (h.trans (map_zero _).symm))
  let y₀ : PlaneCoord := plane (-Real.log ‖w₀‖) (-Complex.arg w₀ / (2 * Real.pi))
  have hdisc_y₀ : disc y₀ = w₀ := disc_plane_log_arg hw₀
  have hne : ∀ᶠ z in 𝓝 z₀, planeToC z ≠ 0 :=
    planeToC.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hw₀)
  filter_upwards [hne] with z hzne
  have hdw : disc (localEndLog z₀ z) = planeToC z := by
    change disc (y₀ + discLogInvCLM (Complex.log (planeToC z / w₀))) = planeToC z
    rw [Residual.Small.disc_eq_exp, map_add, discLogCLM_comp_inv, Complex.exp_add,
      ← Residual.Small.disc_eq_exp, hdisc_y₀, Complex.exp_log (div_ne_zero hzne hw₀),
      mul_div_cancel₀ _ hw₀]
  apply planeToC.injective
  rw [planeToC_endToDisc, hdw]

lemma localEndLog_apply_self {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    localEndLog z₀ z₀ = plane (-Real.log ‖planeToC z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi)) := by
  have hw₀ : planeToC z₀ ≠ 0 := by intro h; exact hz₀ (planeToC.injective (h.trans (map_zero _).symm))
  simp [localEndLog, div_self hw₀]

lemma fderiv_localEndLog_bijective {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    Function.Bijective (fderiv ℝ (localEndLog z₀) z₀) := by
  have hcomp : (endToDisc ∘ localEndLog z₀) =ᶠ[𝓝 z₀] id := localEndLog_right_inv hz₀
  have hd1 : DifferentiableAt ℝ endToDisc (localEndLog z₀ z₀) :=
    endToDisc_contDiff.contDiffAt.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (localEndLog z₀) z₀ :=
    (localEndLog_contDiffAt hz₀).differentiableAt (by simp)
  have hfd : (fderiv ℝ endToDisc (localEndLog z₀ z₀)).comp (fderiv ℝ (localEndLog z₀) z₀) =
      ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [← fderiv_comp z₀ hd1 hd2, hcomp.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (localEndLog z₀) z₀) := by
    intro u v huv
    have := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L u) hfd
    have := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L v) hfd
    have hu : (fderiv ℝ endToDisc (localEndLog z₀ z₀)) ((fderiv ℝ (localEndLog z₀) z₀) u) = u := by
      simpa using congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L u) hfd
    have hv : (fderiv ℝ endToDisc (localEndLog z₀ z₀)) ((fderiv ℝ (localEndLog z₀) z₀) v) = v := by
      simpa using congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L v) hfd
    rw [← hu, ← hv, huv]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (localEndLog z₀) z₀).toLinearMap) hinj⟩

/-- Matrix expressing `(A.tgtMap w η).1 a z` from `neckForm j b (ψ z) (1, ·)` on a chart `a`
whose inverse locally agrees with `g.c.cyl p j b ∘ ψ`. -/
def chartFromCylMatrix {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (j : Fin g.D.N) (b : Bool) (ψ : PlaneCoord → PlaneCoord) (z : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  let c : ℂ := g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
    g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)
  LinearMap.toMatrix'
    ((g.nodeFrame j).toLinearMap.comp
      ((complexEndo I (g.node j) c).comp
        (g.nodeFrame j).symm.toLinearMap))

lemma chartFromCylMatrix_apply {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (j : Fin g.D.N) (b : Bool) (ψ : PlaneCoord → PlaneCoord) {z : PlaneCoord}
    (hz_tgt : z ∈ (modelChart hg hp a).target)
    (hpt : (modelChart hg hp a).symm z = g.c.cyl p j b (ψ z))
    (hψw : ψ z ∈ wide (p.1 j))
    (htgt : (g.u p (g.c.endPt p j b (ψ z)), g.node j) ∈ g.tube.target)
    (htriv : ∀ v : I.V, modelTgtTriv hg hp a ((modelChart hg hp a).symm z) v =
      g.anchored p j b (ψ z) v)
    (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p j b (ψ z))) (h v)) :
    modelTgtTriv hg hp a ((modelChart hg hp a).symm z)
        (h (modelTgtVec hg hp a ((modelChart hg hp a).symm z))) =
      (chartFromCylMatrix hg hp a j b ψ z).mulVec
        (g.anchored p j b (ψ z) (h (g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)))) := by
  have hcyl_bij := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 b |>.2 (ψ z) hψw |>.2.2.1
  have hne1 : g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1) ≠ 0 := by
    intro h0
    have hdir_ne : (planeDir 1 : PlaneCoord) ≠ 0 := by
      intro h'; have := congrArg (fun v : PlaneCoord => v 1) h'; simp [planeDir] at this
    exact hdir_ne (hcyl_bij.1 (h0.trans (map_zero _).symm))
  have hrinv : (modelChart hg hp a) ((modelChart hg hp a).symm z) = z :=
    (modelChart hg hp a).right_inv hz_tgt
  have hv_eq : modelTgtVec hg hp a ((modelChart hg hp a).symm z) =
      (g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
        g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)) *
      g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1) := by
    change g.deriv p (fun w => (modelChart hg hp a).symm w)
        ((modelChart hg hp a) ((modelChart hg hp a).symm z)) (planeDir 0) = _
    rw [hrinv, div_mul_cancel₀ _ hne1]
  have hca := complexEndo_antilinear I (g.u p (g.c.endPt p j b (ψ z))) h hanti
    (g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
      g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1))
    (g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1))
  rw [← hv_eq] at hca
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p j b (ψ z))) (g.node j)
        (I.J.ac.endo (g.u p (g.c.endPt p j b (ψ z))) v) =
      I.J.ac.endo (g.node j)
        (g.tube.pt (g.u p (g.c.endPt p j b (ψ z))) (g.node j) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).2
  unfold chartFromCylMatrix
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [htriv, hca]
  dsimp only [G.anchored]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    complexEndo_apply, map_sub, _root_.map_smul, hpt_J]

lemma chartFromCylMatrix_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) (j : Fin g.D.N) (b : Bool)
    {ψ : PlaneCoord → PlaneCoord} {z₀ : PlaneCoord}
    (hz₀_tgt : z₀ ∈ (modelChart hg hp a).target)
    (hψ_sm : ContDiffAt ℝ ∞ ψ z₀)
    (hψw : ψ z₀ ∈ wide (p.1 j))
    (heq : ∀ᶠ z in 𝓝 z₀, (modelChart hg hp a).symm z = g.c.cyl p j b (ψ z)) :
    ContDiffAt ℝ ∞ (fun z r c => chartFromCylMatrix hg hp a j b ψ z r c) z₀ := by
  have hopen_wide : IsOpen (wide (p.1 j)) := by
    by_cases ha : p.1 j = 0
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext y; simp [wide, ha]
      rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1 ∧ y 1 < 6 * length (p.1 j) + 1 / 4} := by
        ext y; simp [wide, ha]
      rw [this]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hcyl_bij := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 b |>.2 (ψ z₀) hψw |>.2.2.1
  have hne1 : g.deriv p (g.c.cyl p j b) (ψ z₀) (planeDir 1) ≠ 0 := by
    intro h0
    have hdir_ne : (planeDir 1 : PlaneCoord) ≠ 0 := by
      intro h'; have := congrArg (fun v : PlaneCoord => v 1) h'; simp [planeDir] at this
    exact hdir_ne (hcyl_bij.1 (h0.trans (map_zero _).symm))
  have hc_sm : ContDiffAt ℝ ∞
      (fun z => g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
        g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)) z₀ :=
    contDiffAt_deriv_ratio (modelChart_isOpen_target hg hp a) hz₀_tgt
      (modelChart_contMDiffOn_symm hg hp a) hopen_wide hψw
      (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1 hψ_sm heq hne1
  rw [contDiffAt_pi]; intro r; rw [contDiffAt_pi]; intro col
  have hfun : (fun z => chartFromCylMatrix hg hp a j b ψ z r col) =
      fun z =>
        (g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
          g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)).re *
          (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) r col -
        (g.deriv p (fun w => (modelChart hg hp a).symm w) z (planeDir 0) /
          g.deriv p (g.c.cyl p j b) (ψ z) (planeDir 1)).im * endJ g j r col := by
    funext z
    have hcol_eq : chartFromCylMatrix hg hp a j b ψ z r col =
        (chartFromCylMatrix hg hp a j b ψ z).mulVec (Pi.single col (1 : ℝ)) r := by
      simp [Matrix.mulVec_single]
    rw [hcol_eq]
    unfold chartFromCylMatrix
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, complexEndo_apply,
      map_sub, _root_.map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (Pi.single col (1 : ℝ) : G.UnitFrame (I := I) → ℝ) r =
        (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) r col := by
      by_cases hrc : r = col <;> simp [hrc, Matrix.one_apply, Pi.single_apply]
    have h2 : g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (Pi.single col 1))) r =
        endJ g j r col := by
      have := congrArg (fun v : G.UnitFrame (I := I) → ℝ => v r)
        (show (endJ g j).mulVec (Pi.single col (1 : ℝ)) =
          g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (Pi.single col 1))) by
          unfold endJ; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl)
      rw [Matrix.mulVec_single] at this
      simpa using this.symm
    rw [h1, h2]
  rw [hfun]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp z₀ hc_sm).mul contDiffAt_const).sub
    ((Complex.imCLM.contDiff.contDiffAt.comp z₀ hc_sm).mul contDiffAt_const)

lemma tgtMap_isChartSobolevVec {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (η : (w.f p).H) (hT : g.TargetSq p (w.form p η) (‖η‖ ^ 2))
    (a : ModelChart g p) :
    let A := modelWeightedAtlasData hg hp
    IsChartSobolevVec (A.dummyData.puncturedCore a) (g.D.k - 1) 2 ((A.tgtMap w η).1 a) := by
  dsimp only
  let A := modelWeightedAtlasData hg hp
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hm : 1 ≤ g.D.k - 1 := by omega
  have hδ0 : 0 ≤ g.D.δ := le_of_lt hg.1.2.2.2.2.2.2.2.2.2.1
  rcases hT with ⟨hanti, ac, bc, ha, hb, -⟩
  rcases a with i | e | j
  · rw [puncturedCore_inl_eq hg hp i]
    have hsob := isChartSobolevVec_of_compactSq hm (ha i)
    intro r
    refine isChartSobolev_congr_ae ?_ (hsob (0, r))
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz => ?_
    have hz2 : z ∈ disk 2 := by
      simp only [disk, Metric.mem_ball, dist_zero_right] at hz ⊢; linarith
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i z) = z := (coreDiskChart hg hp i).right_inv hz2
    change g.frame i z (w.form p η (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir 0))) r =
      g.frame i ((coreDiskChart hg hp i) (g.c.patch p i z))
        (w.form p η (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) ((coreDiskChart hg hp i) (g.c.patch p i z)) (planeDir 0))) r
    rw [hrinv]
  · -- Node disk chart `.inr (.inl e)`
    let U := A.dummyData.puncturedCore (.inr (.inl e))
    have hU_open : IsOpen U := isOpen_puncturedCore_model hg hp (.inr (.inl e))
    have hU_sub : U ⊆ {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8)} := by
      intro z hz
      refine ⟨?_, ?_⟩
      · by_contra hle; push_neg at hle
        exact hz.2 (Set.mem_iUnion.mpr ⟨e, z, by
          simpa [A, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
            WeightedEndGeom.toCylindricalEnd, modelWeightedAtlasData, modelEndGeom,
            Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩)
      · simpa [A, WeightedAtlasData.dummyData, WeightedAtlasData.toData, modelWeightedAtlasData,
          modelChartSystem, modelCore, disk, Metric.mem_ball, dist_zero_right] using hz.1
    have hK_closed : IsClosed {z : PlaneCoord | Real.exp (-2) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hcl_sub : closure U ⊆ {z : PlaneCoord | Real.exp (-2) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} :=
      closure_minimal (fun z hz => ⟨le_of_lt (hU_sub hz).1, le_of_lt (hU_sub hz).2⟩) hK_closed
    have hU_cpt : IsCompact (closure U) :=
      (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-1 / 8))).of_isClosed_subset isClosed_closure
        (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using (hcl_sub hz).2)
    have hbc := hb e.1.1
    simp only [CylSq, e.2, ↓reduceIte] at hbc
    have hpiece : IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm p (w.form p η) e.1.1 e.1.2) ∧
        ∃ s, HasPieceNormSq (CylinderRegion.positive 0) 0 (g.D.k - 1) g.D.δ 0
          (g.neckForm p (w.form p η) e.1.1 e.1.2) s := by
      rcases hbc with ⟨sx, sy, hpx, hpy, -⟩
      cases hb_val : e.1.2
      · exact ⟨hpy.2.1, sy, hpy.2.2.2⟩
      · exact ⟨hpx.2.1, sx, hpx.2.2.2⟩
    have hlocal : ∀ z₀ ∈ closure U,
        ∃ Ω : Set PlaneCoord, IsOpen Ω ∧ z₀ ∈ Ω ∧
          ∃ V' : Set PlaneCoord, IsOpen V' ∧ Bornology.IsBounded V' ∧
            V' ⊆ (CylinderRegion.positive 0).strip ∧
            MapsTo (localEndLog z₀) Ω V' ∧
            (∀ r : ℕ, ContDiffOn ℝ r (localEndLog z₀) Ω) ∧
            HasSmoothChartInverse Ω (localEndLog z₀) ∧
            (∀ r : ℕ, ContDiffOn ℝ r (fun z r' c' =>
              chartFromCylMatrix hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog z₀) z r' c') Ω) ∧
            ∀ z ∈ Ω, (A.tgtMap w η).1 (.inr (.inl e)) z =
              (chartFromCylMatrix hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog z₀) z).mulVec
                (fun r => g.neckForm p (w.form p η) e.1.1 e.1.2 (localEndLog z₀ z) (1, r)) := by
      intro z₀ hz₀
      have hz₀_bounds := hcl_sub hz₀
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0; rw [h0] at hz₀_bounds
        simp only [mem_setOf_eq, norm_zero] at hz₀_bounds
        linarith [Real.exp_pos (-2 : ℝ)]
      have hz₀_disk : z₀ ∈ disk 1 := by
        simp only [disk, Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hz₀_bounds.2 (Real.exp_lt_one_iff.mpr (by norm_num))
      have hψ_ev_sm : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (localEndLog z₀) z :=
        localEndLog_eventually_contDiffAt hz₀_ne
      have hψ_sm : ContDiffAt ℝ ∞ (localEndLog z₀) z₀ := hψ_ev_sm.self_of_nhds
      obtain ⟨Uinv, hUinv_open, hz₀_inv, hinv⟩ :=
        hasSmoothChartInverse_of_contDiffAt_bijective hψ_ev_sm (fderiv_localEndLog_bijective hz₀_ne)
      have hψ0_y1 : 0 < (localEndLog z₀ z₀) 1 := by
        rw [localEndLog_apply_self hz₀_ne, plane_apply_one, norm_planeToC]
        exact neg_pos.mpr (Real.log_neg (lt_of_lt_of_le (Real.exp_pos _) hz₀_bounds.1)
          (lt_of_le_of_lt hz₀_bounds.2 (Real.exp_lt_one_iff.mpr (by norm_num))))
      have hopen_pos : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      have hmap_eq : ∀ᶠ z in 𝓝 z₀,
          (modelChart hg hp (.inr (.inl e))).symm z = g.c.cyl p e.1.1 e.1.2 (localEndLog z₀ z) := by
        filter_upwards [localEndLog_right_inv hz₀_ne,
          hψ_sm.continuousAt.eventually (hopen_pos.mem_nhds hψ0_y1)] with z hrinv hy1
        change nodeDiscMap hg hp e z = g.c.cyl p e.1.1 e.1.2 (localEndLog z₀ z)
        conv_lhs => rw [← hrinv]
        exact nodeDiscMap_endToDisc hg hp e hy1
      let V' : Set PlaneCoord := Metric.ball (localEndLog z₀ z₀) ((localEndLog z₀ z₀) 1 / 2)
      have hV'_open : IsOpen V' := Metric.isOpen_ball
      have hV'_bdd : Bornology.IsBounded V' := Metric.isBounded_ball
      have hV'_sub : V' ⊆ (CylinderRegion.positive 0).strip := by
        intro y hy
        have hdist : |y 1 - (localEndLog z₀ z₀) 1| < (localEndLog z₀ z₀) 1 / 2 := by
          have h1 : |y 1 - (localEndLog z₀ z₀) 1| ≤ ‖y - localEndLog z₀ z₀‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
            have hsq : |y 1 - (localEndLog z₀ z₀) 1| ^ 2 ≤
                |(y - localEndLog z₀ z₀) 0| ^ 2 + |(y - localEndLog z₀ z₀) 1| ^ 2 := by
              change |y 1 - (localEndLog z₀ z₀) 1| ^ 2 ≤
                |y 0 - (localEndLog z₀ z₀) 0| ^ 2 + |y 1 - (localEndLog z₀ z₀) 1| ^ 2
              nlinarith [sq_nonneg |y 0 - (localEndLog z₀ z₀) 0|]
            calc |y 1 - (localEndLog z₀ z₀) 1| = Real.sqrt (|y 1 - (localEndLog z₀ z₀) 1| ^ 2) :=
                  (Real.sqrt_sq (abs_nonneg _)).symm
              _ ≤ Real.sqrt (|(y - localEndLog z₀ z₀) 0| ^ 2 + |(y - localEndLog z₀ z₀) 1| ^ 2) :=
                  Real.sqrt_le_sqrt hsq
          exact lt_of_le_of_lt h1 (by simpa [V', Metric.mem_ball, dist_eq_norm] using hy)
        change 0 < y 1
        linarith [(abs_lt.mp hdist).1]
      have hM_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞
          (fun w r' c' => chartFromCylMatrix hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog z₀) w r' c') z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz₀_disk, hψ_ev_sm,
          hψ_sm.continuousAt.eventually (hV'_open.mem_nhds (Metric.mem_ball_self (half_pos hψ0_y1))),
          hmap_eq.eventually_nhds] with z hz_d hz_sm hz_v hz_eq
        have hy1 : 0 < (localEndLog z₀ z) 1 := hV'_sub hz_v
        exact chartFromCylMatrix_contDiffAt hg hp (.inr (.inl e)) e.1.1 e.1.2 hz_d hz_sm
          ⟨by linarith, Or.inl e.2⟩ hz_eq
      have hmem_all : ∀ᶠ z in 𝓝 z₀,
          z ∈ Uinv ∧ z ∈ disk 1 ∧ localEndLog z₀ z ∈ V' ∧
          ContDiffAt ℝ ∞ (localEndLog z₀) z ∧
          ContDiffAt ℝ ∞ (fun w r' c' =>
            chartFromCylMatrix hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog z₀) w r' c') z ∧
          (modelChart hg hp (.inr (.inl e))).symm z = g.c.cyl p e.1.1 e.1.2 (localEndLog z₀ z) := by
        filter_upwards [hUinv_open.mem_nhds hz₀_inv, Metric.isOpen_ball.mem_nhds hz₀_disk,
          hψ_sm.continuousAt.eventually (hV'_open.mem_nhds (Metric.mem_ball_self (half_pos hψ0_y1))),
          hψ_ev_sm, hM_ev, hmap_eq] with z h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨Ω, hΩ_sub, hΩ_open, hz₀Ω⟩ := _root_.mem_nhds_iff.mp hmem_all
      refine ⟨Ω, hΩ_open, hz₀Ω, V', hV'_open, hV'_bdd, hV'_sub, fun z hz => (hΩ_sub hz).2.2.1,
        fun r z hz => ((hΩ_sub hz).2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
        ?_,
        fun r z hz => ((hΩ_sub hz).2.2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
        fun z hz => ?_⟩
      · rcases hinv with ⟨himg_open, ginv, hginv_sm, hleft⟩
        have hΩ_Uinv : Ω ⊆ Uinv := fun z hz => (hΩ_sub hz).1
        have hΩ_img_open : IsOpen (localEndLog z₀ '' Ω) := by
          have heq_img : localEndLog z₀ '' Ω = (localEndLog z₀ '' Uinv) ∩ ginv ⁻¹' Ω := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩
              refine ⟨⟨z, hΩ_Uinv hz, rfl⟩, ?_⟩
              change ginv (localEndLog z₀ z) ∈ Ω
              rw [hleft (hΩ_Uinv hz)]; exact hz
            · rintro ⟨⟨z, hz, rfl⟩, hgw⟩
              change ginv (localEndLog z₀ z) ∈ Ω at hgw
              rw [hleft hz] at hgw; exact ⟨z, hgw, rfl⟩
          rw [heq_img]
          exact (hginv_sm 0).continuousOn.isOpen_inter_preimage himg_open hΩ_open
        exact ⟨hΩ_img_open, ginv, fun r => (hginv_sm r).mono (Set.image_mono hΩ_Uinv),
          fun z hz => hleft (hΩ_Uinv hz)⟩
      · have hz_all := hΩ_sub hz
        have hpt := hz_all.2.2.2.2.2
        have hy1 : 0 < (localEndLog z₀ z) 1 := hV'_sub hz_all.2.2.1
        have hψw : localEndLog z₀ z ∈ wide (p.1 e.1.1) := ⟨by linarith, Or.inl e.2⟩
        have htgt : (g.u p (g.c.endPt p e.1.1 e.1.2 (localEndLog z₀ z)), g.node e.1.1) ∈ g.tube.target := by
          have h1 := (nodeDiscMap_tube_target hg hp e hz_all.2.1).1
          change (g.u p ((g.D.norm p).ν ((modelChart hg hp (.inr (.inl e))).symm z)), g.node e.1.1) ∈ g.tube.target at h1
          rwa [hpt] at h1
        obtain ⟨⟨l, hl⟩, _, hl_anti⟩ := hanti (g.c.cyl p e.1.1 e.1.2 (localEndLog z₀ z))
        have hres := chartFromCylMatrix_apply hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog z₀)
          hz_all.2.1 hpt hψw htgt
          (fun v => by
            change g.nodeFrame e.1.1 (g.tube.pt (g.u p ((g.D.norm p).ν ((modelChart hg hp (.inr (.inl e))).symm z))) (g.node e.1.1) v) = _
            rw [hpt]; rfl)
          l (by simpa [hl] using hl_anti)
        change modelTgtTriv hg hp (.inr (.inl e)) ((modelChart hg hp (.inr (.inl e))).symm z)
            (w.form p η ((modelChart hg hp (.inr (.inl e))).symm z)
              (modelTgtVec hg hp (.inr (.inl e)) ((modelChart hg hp (.inr (.inl e))).symm z))) = _
        rw [hpt, hl, ← hpt]
        simpa [G.neckForm, hl] using hres
    choose Ω hΩ_open hz₀Ω V' hV'_open hV'_bdd hV'_sub hmaps hΦ_sm hinv hM_sm hpt_eq using hlocal
    obtain ⟨t, ht⟩ := hU_cpt.elim_finite_subcover (fun x : closure U => Ω x.1 x.2)
      (fun x => hΩ_open x.1 x.2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hz₀Ω x hx⟩)
    have hcov : closure U ⊆ ⋃ x : t, Ω x.1.1 x.1.2 := fun z hz => by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩
    obtain ⟨C, _, htr⟩ := transport (ι := G.UnitFrame (I := I)) (κ := t) (g.D.k - 1) U hU_open hU_cpt
      (fun x => Ω x.1.1 x.1.2) (fun x => hΩ_open x.1.1 x.1.2) hcov
      (fun x => localEndLog x.1.1) (fun x => hΦ_sm x.1.1 x.1.2)
      (fun x => hinv x.1.1 x.1.2)
      (fun x => V' x.1.1 x.1.2) (fun x => hV'_open x.1.1 x.1.2)
      (fun x => hmaps x.1.1 x.1.2)
      (fun x => chartFromCylMatrix hg hp (.inr (.inl e)) e.1.1 e.1.2 (localEndLog x.1.1))
      (fun x => hM_sm x.1.1 x.1.2)
    have hf_sob : ∀ x : t, IsChartSobolevVec (V' x.1.1 x.1.2) (g.D.k - 1) 2
        (fun y r => g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, r)) := by
      intro x
      obtain ⟨s, hs⟩ := hpiece.2
      have hfull := isChartSobolevVec_of_pieceNormSq_open (hV'_open x.1.1 x.1.2)
        (hV'_bdd x.1.1 x.1.2) (hV'_sub x.1.1 x.1.2) hm hδ0 hpiece.1 hs
      exact fun r => hfull (1, r)
    exact (htr _ hf_sob ((A.tgtMap w η).1 (.inr (.inl e))) fun x =>
      ae_restrict_of_forall_mem (hΩ_open x.1.1 x.1.2).measurableSet fun z hz => hpt_eq x.1.1 x.1.2 z hz).1
  · -- Neck annulus chart `.inr (.inr j)`
    let U := A.dummyData.puncturedCore (.inr (.inr j))
    have hU_open : IsOpen U := isOpen_puncturedCore_model hg hp (.inr (.inr j))
    have hU_sub : U ⊆ {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8)} :=
      fun _ hz => hz.1
    have hK_closed : IsClosed {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hcl_sub : closure U ⊆ {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} :=
      closure_minimal (fun z hz => ⟨le_of_lt (hU_sub hz).1, le_of_lt (hU_sub hz).2⟩) hK_closed
    have hU_cpt : IsCompact (closure U) :=
      (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-1 / 8))).of_isClosed_subset isClosed_closure
        (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using (hcl_sub hz).2)
    have hbc := hb j.1
    simp only [CylSq, j.2, ↓reduceIte] at hbc
    rcases hbc with ⟨c, -, hper, hc0, hpiece⟩
    subst hc0
    have hlocal : ∀ z₀ ∈ closure U,
        ∃ Ω : Set PlaneCoord, IsOpen Ω ∧ z₀ ∈ Ω ∧
          ∃ V' : Set PlaneCoord, IsOpen V' ∧ Bornology.IsBounded V' ∧
            V' ⊆ (CylinderRegion.finite 0 (6 * length (p.1 j.1))).strip ∧
            MapsTo (localEndLog z₀) Ω V' ∧
            (∀ r : ℕ, ContDiffOn ℝ r (localEndLog z₀) Ω) ∧
            HasSmoothChartInverse Ω (localEndLog z₀) ∧
            (∀ r : ℕ, ContDiffOn ℝ r (fun z r' c' =>
              chartFromCylMatrix hg hp (.inr (.inr j)) j.1 true (localEndLog z₀) z r' c') Ω) ∧
            ∀ z ∈ Ω, (A.tgtMap w η).1 (.inr (.inr j)) z =
              (chartFromCylMatrix hg hp (.inr (.inr j)) j.1 true (localEndLog z₀) z).mulVec
                (fun r => g.neckForm p (w.form p η) j.1 true (localEndLog z₀ z) (1, r)) := by
      intro z₀ hz₀
      have hz₀_bounds := hcl_sub hz₀
      have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
      have hgt_a : ‖p.1 j.1‖ < ‖z₀‖ := by
        have h1 : 1 < Real.exp (1 / 8 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
        nlinarith [hz₀_bounds.1]
      have hlt_1 : ‖z₀‖ < 1 := lt_of_le_of_lt hz₀_bounds.2 (Real.exp_lt_one_iff.mpr (by norm_num))
      have hz₀_tgt : z₀ ∈ neckTarget g p j := ⟨hgt_a, hlt_1⟩
      have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (lt_trans ha_pos hgt_a)
      have hψ_ev_sm : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (localEndLog z₀) z :=
        localEndLog_eventually_contDiffAt hz₀_ne
      have hψ_sm : ContDiffAt ℝ ∞ (localEndLog z₀) z₀ := hψ_ev_sm.self_of_nhds
      obtain ⟨Uinv, hUinv_open, hz₀_inv, hinv⟩ :=
        hasSmoothChartInverse_of_contDiffAt_bijective hψ_ev_sm (fderiv_localEndLog_bijective hz₀_ne)
      have hψ0_y1_pos : 0 < (localEndLog z₀ z₀) 1 := by
        rw [localEndLog_apply_self hz₀_ne, plane_apply_one, norm_planeToC]
        exact neg_pos.mpr (Real.log_neg (lt_trans ha_pos hgt_a) hlt_1)
      have hψ0_y1_lt : (localEndLog z₀ z₀) 1 < 6 * length (p.1 j.1) := by
        rw [localEndLog_apply_self hz₀_ne, plane_apply_one, norm_planeToC, length]
        have := Real.log_lt_log ha_pos hgt_a
        linarith
      have hopen_band : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1 ∧ y 1 < 6 * length (p.1 j.1)} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
      have hmap_eq : ∀ᶠ z in 𝓝 z₀,
          (modelChart hg hp (.inr (.inr j))).symm z = g.c.cyl p j.1 true (localEndLog z₀ z) := by
        filter_upwards [localEndLog_right_inv hz₀_ne,
          hψ_sm.continuousAt.eventually (hopen_band.mem_nhds ⟨hψ0_y1_pos, hψ0_y1_lt⟩)] with z hrinv ⟨hy1, hy2⟩
        change neckAnnulusMap g p j z = g.c.cyl p j.1 true (localEndLog z₀ z)
        conv_lhs => rw [← hrinv]
        exact neckAnnulusMap_endToDisc hg hp j hy1 hy2
      let rad : ℝ := min ((localEndLog z₀ z₀) 1 / 2) ((6 * length (p.1 j.1) - (localEndLog z₀ z₀) 1) / 2)
      have hrad_pos : 0 < rad := lt_min (half_pos hψ0_y1_pos) (half_pos (by linarith))
      let V' : Set PlaneCoord := Metric.ball (localEndLog z₀ z₀) rad
      have hV'_open : IsOpen V' := Metric.isOpen_ball
      have hV'_bdd : Bornology.IsBounded V' := Metric.isBounded_ball
      have hV'_sub : V' ⊆ (CylinderRegion.finite 0 (6 * length (p.1 j.1))).strip := by
        intro y hy
        have hdist : |y 1 - (localEndLog z₀ z₀) 1| < rad := by
          have h1 : |y 1 - (localEndLog z₀ z₀) 1| ≤ ‖y - localEndLog z₀ z₀‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
            have hsq : |y 1 - (localEndLog z₀ z₀) 1| ^ 2 ≤
                |(y - localEndLog z₀ z₀) 0| ^ 2 + |(y - localEndLog z₀ z₀) 1| ^ 2 := by
              change |y 1 - (localEndLog z₀ z₀) 1| ^ 2 ≤
                |y 0 - (localEndLog z₀ z₀) 0| ^ 2 + |y 1 - (localEndLog z₀ z₀) 1| ^ 2
              nlinarith [sq_nonneg |y 0 - (localEndLog z₀ z₀) 0|]
            calc |y 1 - (localEndLog z₀ z₀) 1| = Real.sqrt (|y 1 - (localEndLog z₀ z₀) 1| ^ 2) :=
                  (Real.sqrt_sq (abs_nonneg _)).symm
              _ ≤ Real.sqrt (|(y - localEndLog z₀ z₀) 0| ^ 2 + |(y - localEndLog z₀ z₀) 1| ^ 2) :=
                  Real.sqrt_le_sqrt hsq
          exact lt_of_le_of_lt h1 (by simpa [V', Metric.mem_ball, dist_eq_norm] using hy)
        have hlo : -rad < y 1 - (localEndLog z₀ z₀) 1 := (abs_lt.mp hdist).1
        have hhi : y 1 - (localEndLog z₀ z₀) 1 < rad := (abs_lt.mp hdist).2
        have hrad1 : rad ≤ (localEndLog z₀ z₀) 1 / 2 := min_le_left _ _
        have hrad2 : rad ≤ (6 * length (p.1 j.1) - (localEndLog z₀ z₀) 1) / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hM_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞
          (fun w r' c' => chartFromCylMatrix hg hp (.inr (.inr j)) j.1 true (localEndLog z₀) w r' c') z := by
        filter_upwards [(isOpen_neckTarget g p j).mem_nhds hz₀_tgt, hψ_ev_sm,
          hψ_sm.continuousAt.eventually (hV'_open.mem_nhds (Metric.mem_ball_self hrad_pos)),
          hmap_eq.eventually_nhds] with z hz_t hz_sm hz_v hz_eq
        have hyb := hV'_sub hz_v
        exact chartFromCylMatrix_contDiffAt hg hp (.inr (.inr j)) j.1 true hz_t hz_sm
          ⟨by linarith [hyb.1], Or.inr (by linarith [hyb.2])⟩ hz_eq
      have hmem_all : ∀ᶠ z in 𝓝 z₀,
          z ∈ Uinv ∧ z ∈ neckTarget g p j ∧ localEndLog z₀ z ∈ V' ∧
          ContDiffAt ℝ ∞ (localEndLog z₀) z ∧
          ContDiffAt ℝ ∞ (fun w r' c' =>
            chartFromCylMatrix hg hp (.inr (.inr j)) j.1 true (localEndLog z₀) w r' c') z ∧
          (modelChart hg hp (.inr (.inr j))).symm z = g.c.cyl p j.1 true (localEndLog z₀ z) := by
        filter_upwards [hUinv_open.mem_nhds hz₀_inv, (isOpen_neckTarget g p j).mem_nhds hz₀_tgt,
          hψ_sm.continuousAt.eventually (hV'_open.mem_nhds (Metric.mem_ball_self hrad_pos)),
          hψ_ev_sm, hM_ev, hmap_eq] with z h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨Ω, hΩ_sub, hΩ_open, hz₀Ω⟩ := _root_.mem_nhds_iff.mp hmem_all
      refine ⟨Ω, hΩ_open, hz₀Ω, V', hV'_open, hV'_bdd, hV'_sub, fun z hz => (hΩ_sub hz).2.2.1,
        fun r z hz => ((hΩ_sub hz).2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
        ?_,
        fun r z hz => ((hΩ_sub hz).2.2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
        fun z hz => ?_⟩
      · rcases hinv with ⟨himg_open, ginv, hginv_sm, hleft⟩
        have hΩ_Uinv : Ω ⊆ Uinv := fun z hz => (hΩ_sub hz).1
        have hΩ_img_open : IsOpen (localEndLog z₀ '' Ω) := by
          have heq_img : localEndLog z₀ '' Ω = (localEndLog z₀ '' Uinv) ∩ ginv ⁻¹' Ω := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩
              refine ⟨⟨z, hΩ_Uinv hz, rfl⟩, ?_⟩
              change ginv (localEndLog z₀ z) ∈ Ω
              rw [hleft (hΩ_Uinv hz)]; exact hz
            · rintro ⟨⟨z, hz, rfl⟩, hgw⟩
              change ginv (localEndLog z₀ z) ∈ Ω at hgw
              rw [hleft hz] at hgw; exact ⟨z, hgw, rfl⟩
          rw [heq_img]
          exact (hginv_sm 0).continuousOn.isOpen_inter_preimage himg_open hΩ_open
        exact ⟨hΩ_img_open, ginv, fun r => (hginv_sm r).mono (Set.image_mono hΩ_Uinv),
          fun z hz => hleft (hΩ_Uinv hz)⟩
      · have hz_all := hΩ_sub hz
        have hpt := hz_all.2.2.2.2.2
        have hyb := hV'_sub hz_all.2.2.1
        have hψw : localEndLog z₀ z ∈ wide (p.1 j.1) := ⟨by linarith [hyb.1], Or.inr (by linarith [hyb.2])⟩
        have htgt : (g.u p (g.c.endPt p j.1 true (localEndLog z₀ z)), g.node j.1) ∈ g.tube.target := by
          have h1 := (neckAnnulusMap_tube_target hg hp j hz_all.2.1).1
          change (g.u p ((g.D.norm p).ν ((modelChart hg hp (.inr (.inr j))).symm z)), g.node j.1) ∈ g.tube.target at h1
          rwa [hpt] at h1
        obtain ⟨⟨l, hl⟩, _, hl_anti⟩ := hanti (g.c.cyl p j.1 true (localEndLog z₀ z))
        have hres := chartFromCylMatrix_apply hg hp (.inr (.inr j)) j.1 true (localEndLog z₀)
          hz_all.2.1 hpt hψw htgt
          (fun v => by
            change g.nodeFrame j.1 (g.tube.pt (g.u p ((g.D.norm p).ν ((modelChart hg hp (.inr (.inr j))).symm z))) (g.node j.1) v) = _
            rw [hpt]; rfl)
          l (by simpa [hl] using hl_anti)
        change modelTgtTriv hg hp (.inr (.inr j)) ((modelChart hg hp (.inr (.inr j))).symm z)
            (w.form p η ((modelChart hg hp (.inr (.inr j))).symm z)
              (modelTgtVec hg hp (.inr (.inr j)) ((modelChart hg hp (.inr (.inr j))).symm z))) = _
        rw [hpt, hl, ← hpt]
        simpa [G.neckForm, hl] using hres
    choose Ω hΩ_open hz₀Ω V' hV'_open hV'_bdd hV'_sub hmaps hΦ_sm hinv hM_sm hpt_eq using hlocal
    obtain ⟨t, ht⟩ := hU_cpt.elim_finite_subcover (fun x : closure U => Ω x.1 x.2)
      (fun x => hΩ_open x.1 x.2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hz₀Ω x hx⟩)
    have hcov : closure U ⊆ ⋃ x : t, Ω x.1.1 x.1.2 := fun z hz => by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩
    obtain ⟨C, _, htr⟩ := transport (ι := G.UnitFrame (I := I)) (κ := t) (g.D.k - 1) U hU_open hU_cpt
      (fun x => Ω x.1.1 x.1.2) (fun x => hΩ_open x.1.1 x.1.2) hcov
      (fun x => localEndLog x.1.1) (fun x => hΦ_sm x.1.1 x.1.2)
      (fun x => hinv x.1.1 x.1.2)
      (fun x => V' x.1.1 x.1.2) (fun x => hV'_open x.1.1 x.1.2)
      (fun x => hmaps x.1.1 x.1.2)
      (fun x => chartFromCylMatrix hg hp (.inr (.inr j)) j.1 true (localEndLog x.1.1))
      (fun x => hM_sm x.1.1 x.1.2)
    have hf_sob : ∀ x : t, IsChartSobolevVec (V' x.1.1 x.1.2) (g.D.k - 1) 2
        (fun y r => g.neckForm p (w.form p η) j.1 true y (1, r)) := by
      intro x
      have hfull := isChartSobolevVec_of_pieceNormSq_open (hV'_open x.1.1 x.1.2)
        (hV'_bdd x.1.1 x.1.2) (hV'_sub x.1.1 x.1.2) hm hδ0 hper hpiece
      exact fun r => hfull (1, r)
    exact (htr _ hf_sob ((A.tgtMap w η).1 (.inr (.inr j))) fun x =>
      ae_restrict_of_forall_mem (hΩ_open x.1.1 x.1.2).measurableSet fun z hz => hpt_eq x.1.1 x.1.2 z hz).1

/-! ### 6. Compact cylinder rectangle lower bound -/

/-- Matrix expressing `neckForm j b y (l, ·)` in terms of `(A.tgtMap w η).1 a (chart a (cyl y))`. -/
def cylToChartTgtMatrix {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (j : Fin g.D.N) (b : Bool) (l : Fin 2) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  let x := g.c.cyl p j b y
  let c : ℂ := g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a x
  LinearMap.toMatrix'
    ((g.nodeFrame j).toLinearMap.comp
      ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).toLinearMap.comp
        ((complexEndo I (g.u p (g.c.endPt p j b y)) c).comp
          (modelTgtTriv hg hp a x).symm.toLinearMap)))

lemma cylToChartTgtMatrix_apply {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (j : Fin g.D.N) (b : Bool) (l : Fin 2) {y : PlaneCoord}
    (hsrc : g.c.cyl p j b y ∈ (modelChart hg hp a).source)
    (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p j b y)) (h v)) :
    g.anchored p j b y (h (g.deriv p (g.c.cyl p j b) y (planeDir l))) =
      (cylToChartTgtMatrix hg hp a j b l y).mulVec
        (modelTgtTriv hg hp a (g.c.cyl p j b y) (h (modelTgtVec hg hp a (g.c.cyl p j b y)))) := by
  have hne : modelTgtVec hg hp a (g.c.cyl p j b y) ≠ 0 := modelTgtVec_ne_zero hg hp a hsrc
  have hvec : g.deriv p (g.c.cyl p j b) y (planeDir l) =
      (g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a (g.c.cyl p j b y)) *
        modelTgtVec hg hp a (g.c.cyl p j b y) :=
    (div_mul_cancel₀ _ hne).symm
  have hca := complexEndo_antilinear I (g.u p (g.c.endPt p j b y)) h hanti
    (g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a (g.c.cyl p j b y))
    (modelTgtVec hg hp a (g.c.cyl p j b y))
  rw [← hvec] at hca
  unfold cylToChartTgtMatrix
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [← hca]
  rfl

lemma cylToChartTgtMatrix_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (a : ModelChart g p) (j : Fin g.D.N) (b : Bool) (l : Fin 2)
    {y₀ : PlaneCoord} (hyw : y₀ ∈ wide (p.1 j))
    (hsrc : g.c.cyl p j b y₀ ∈ (modelChart hg hp a).source)
    (htgt : (g.u p (g.c.endPt p j b y₀), g.node j) ∈ g.tube.target) :
    ContDiffAt ℝ ∞ (fun y r c => cylToChartTgtMatrix hg hp a j b l y r c) y₀ := by
  letI := I.J.ac.manifold
  have hopen_wide : IsOpen (wide (p.1 j)) := by
    by_cases ha : p.1 j = 0
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext y; simp [wide, ha]
      rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1 ∧ y 1 < 6 * length (p.1 j) + 1 / 4} := by
        ext y; simp [wide, ha]
      rw [this]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hcyl_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  have hcyl_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) y₀ :=
    hcyl_on.contMDiffAt (hopen_wide.mem_nhds hyw)
  let Φ : PlaneCoord → PlaneCoord := fun y => (modelChart hg hp a) (g.c.cyl p j b y)
  have hΦ_sm : ContDiffAt ℝ ∞ Φ y₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
        ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)).comp y₀ hcyl_sm)
  have heq_pt : ∀ᶠ y in 𝓝 y₀, g.c.cyl p j b y = (modelChart hg hp a).symm (Φ y) := by
    filter_upwards [hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)] with y hy
    exact ((modelChart hg hp a).left_inv hy).symm
  have hne : g.deriv p (fun w => (modelChart hg hp a).symm w) (Φ y₀) (planeDir 0) ≠ 0 :=
    modelTgtVec_ne_zero hg hp a hsrc
  have hc_sm : ContDiffAt ℝ ∞
      (fun y => g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a (g.c.cyl p j b y)) y₀ :=
    contDiffAt_deriv_ratio hopen_wide hyw hcyl_on
      (modelChart_isOpen_target hg hp a) ((modelChart hg hp a).map_source hsrc)
      (modelChart_contMDiffOn_symm hg hp a) hΦ_sm heq_pt hne
  have hre_sm := Complex.reCLM.contDiff.contDiffAt.comp y₀ hc_sm
  have him_sm := Complex.imCLM.contDiff.contDiffAt.comp y₀ hc_sm
  let uΦ : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm (Φ y)))
  have huΦ_cont : ContinuousAt uΦ y₀ :=
    ContinuousAt.comp (g := fun z => g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm z))) (f := Φ)
      ((contMDiffOn_modelU hg hp a).contMDiffAt
        ((modelChart_isOpen_target hg hp a).mem_nhds ((modelChart hg hp a).map_source hsrc))).continuousAt
      hΦ_sm.continuousAt
  have hopen_tgt_pair : IsOpen {x : I.X | (x, g.node j) ∈ g.tube.target} :=
    hg.2.2.2.1.2.1.preimage (continuous_id.prod_mk continuous_const)
  have huΦ0_tgt : (uΦ y₀, g.node j) ∈ g.tube.target := by
    change (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm (Φ y₀))), g.node j) ∈ g.tube.target
    rw [(modelChart hg hp a).left_inv hsrc]; exact htgt
  let S : Set PlaneCoord :=
    wide (p.1 j) ∩ g.c.cyl p j b ⁻¹' (modelChart hg hp a).source ∩
      uΦ ⁻¹' {x : I.X | (x, g.node j) ∈ g.tube.target}
  have hS_nhds : S ∈ 𝓝 y₀ :=
    Filter.inter_mem
      (Filter.inter_mem (hopen_wide.mem_nhds hyw)
        (hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)))
      (huΦ_cont.eventually (hopen_tgt_pair.mem_nhds huΦ0_tgt))
  obtain ⟨W, hW_sub, hW_open, hy₀W⟩ := _root_.mem_nhds_iff.mp hS_nhds
  have hΦ_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ W :=
    (modelChart_contMDiffOn_toFun hg hp a).comp (hcyl_on.mono fun y hy => (hW_sub hy).1.1)
      (fun y hy => (hW_sub hy).1.2)
  rw [contDiffAt_pi]; intro r; rw [contDiffAt_pi]; intro col
  let v₀ : I.R := Pi.single col (1 : ℝ)
  let s : PlaneCoord → I.TX := fun y =>
    ⟨uΦ y, (modelSrcTriv hg hp a ((modelChart hg hp a).symm (Φ y))).symm v₀⟩
  have hs_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s W :=
    (contMDiffOn_srcTriv_symm hg hp a v₀).comp hΦ_on
      (fun y hy => (modelChart hg hp a).map_source (hW_sub hy).1.2)
  have hJs_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨(s y).1, I.J.ac.endo (s y).1 (s y).2⟩ : I.TX)) W :=
    I.J.smooth.comp_contMDiffOn hs_on
  have hv1 := (contDiffOn_anchored_section hg j hs_on (fun y hy => (hW_sub hy).2)).contDiffAt
    (hW_open.mem_nhds hy₀W)
  have hv2 := (contDiffOn_anchored_section hg j hJs_on (fun y hy => (hW_sub hy).2)).contDiffAt
    (hW_open.mem_nhds hy₀W)
  have hcomb : ContDiffAt ℝ ∞
      (fun y =>
        (g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a (g.c.cyl p j b y)).re *
          g.nodeFrame j (g.tube.pt (s y).1 (g.node j) (s y).2) r -
        (g.deriv p (g.c.cyl p j b) y (planeDir l) / modelTgtVec hg hp a (g.c.cyl p j b y)).im *
          g.nodeFrame j (g.tube.pt (s y).1 (g.node j) (I.J.ac.endo (s y).1 (s y).2)) r) y₀ :=
    (hre_sm.mul ((contDiffAt_pi.mp hv1) r)).sub (him_sm.mul ((contDiffAt_pi.mp hv2) r))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [heq_pt] with y hy
  have hcol_eq : cylToChartTgtMatrix hg hp a j b l y r col =
      (cylToChartTgtMatrix hg hp a j b l y).mulVec v₀ r := by
    simp [v₀, Matrix.mulVec_single]
  rw [hcol_eq]
  unfold cylToChartTgtMatrix
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, complexEndo_apply,
    map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [s, uΦ]
  rw [← hy]
  rfl

lemma compact_cyl_lower_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool) {T : ℝ} (hT_pos : 0 < T)
    (hcover_core : ∀ y : PlaneCoord, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ T →
      y ∈ wide (p.1 j) ∧ valid (p.1 j) (y 1) ∧
      g.c.cyl p j b y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf) :
    let A := modelWeightedAtlasData hg hp
    let U : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < T}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (G : List (Fin 2) → PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      HasCovJet U 0 (g.D.k - 1) (g.neckForm p (w.form p η) j b) G →
      ∫ y in U, ∑ r ∈ Finset.range g.D.k, (pieceJets 0 (g.neckForm p (w.form p η) j b) G y r) ^ 2 ≤
        C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
  dsimp only
  let A := modelWeightedAtlasData hg hp
  let U : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < T}
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
     (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  let Rbox : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ T}
  have hRbox_closed : IsClosed Rbox :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
     (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hcl_sub : closure U ⊆ Rbox :=
    closure_minimal (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩)
      hRbox_closed
  have hU_cpt : IsCompact (closure U) := by
    have hRbox_bdd : Rbox ⊆ Metric.closedBall (0 : PlaneCoord) (1 + T) := by
      intro y hy
      simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.norm_eq_abs]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have h0 : |y 0| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2.1⟩
      have h1 : |y 1| ≤ T := abs_le.mpr ⟨by linarith [hy.2.2.1], hy.2.2.2⟩
      nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    exact (isCompact_closedBall (0 : PlaneCoord) (1 + T)).of_isClosed_subset isClosed_closure
      (hcl_sub.trans hRbox_bdd)
  have hopen_wide : IsOpen (wide (p.1 j)) := by
    by_cases ha : p.1 j = 0
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext y; simp [wide, ha]
      rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    · have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1 ∧ y 1 < 6 * length (p.1 j) + 1 / 4} := by
        ext y; simp [wide, ha]
      rw [this]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hlocal : ∀ y₀ ∈ closure U,
      ∃ (a : ModelChart g p) (Ω : Set PlaneCoord), IsOpen Ω ∧ y₀ ∈ Ω ∧
        MapsTo (fun y => (modelChart hg hp a) (g.c.cyl p j b y)) Ω (A.dummyData.puncturedCore a) ∧
        (∀ r : ℕ, ContDiffOn ℝ r (fun y => (modelChart hg hp a) (g.c.cyl p j b y)) Ω) ∧
        HasSmoothChartInverse Ω (fun y => (modelChart hg hp a) (g.c.cyl p j b y)) ∧
        (∀ l : Fin 2, ∀ r : ℕ, ContDiffOn ℝ r
          (fun y r' c' => cylToChartTgtMatrix hg hp a j b l y r' c') Ω) ∧
        ∀ y ∈ Ω, g.c.cyl p j b y ∈ (modelChart hg hp a).source := by
    intro y₀ hy₀
    have hyb := hcl_sub hy₀
    obtain ⟨hyw, hval, hcore⟩ := hcover_core y₀ hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2
    obtain ⟨a, hsrc, hpc⟩ := A.dummyData.puncturedCore_cover hcore
    let Φ : PlaneCoord → PlaneCoord := fun y => (modelChart hg hp a) (g.c.cyl p j b y)
    have hcyl_on : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
      (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
    have hcyl_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) y₀ :=
      hcyl_on.contMDiffAt (hopen_wide.mem_nhds hyw)
    have hch_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (modelChart hg hp a) (g.c.cyl p j b y₀) :=
      (modelChart_contMDiffOn_toFun hg hp a).contMDiffAt ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)
    have hΦ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ Φ y := by
      filter_upwards [hopen_wide.mem_nhds hyw,
        hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)] with y hy_w hy_s
      exact contMDiffAt_iff_contDiffAt.mp
        (((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
          ((modelChart_isOpen_source hg hp a).mem_nhds hy_s)).comp y
          (hcyl_on.contMDiffAt (hopen_wide.mem_nhds hy_w)))
    have hΦ_sm : ContDiffAt ℝ ∞ Φ y₀ := hΦ_ev.self_of_nhds
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ y₀) := by
      have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀) :=
        hch_sm.mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀ :=
        hcyl_sm.mdifferentiableAt (by simp)
      have hmf : (fderiv ℝ Φ y₀) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀) := by
        rw [← mfderiv_eq_fderiv]; exact mfderiv_comp y₀ hmd1 hmd2
      have hbij_cyl := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 b |>.2 y₀ hyw |>.2.2.1
      have hbij_ch : Function.Bijective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀)) := by
        have hsymm_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (modelChart hg hp a).symm (Φ y₀) :=
          (modelChart_contMDiffOn_symm hg hp a).contMDiffAt
            ((modelChart_isOpen_target hg hp a).mem_nhds ((modelChart hg hp a).map_source hsrc))
        have hmd_s := hsymm_sm.mdifferentiableAt (by simp)
        have hcomp_s : ((modelChart hg hp a).symm ∘ (modelChart hg hp a)) =ᶠ[𝓝 (g.c.cyl p j b y₀)] id := by
          filter_upwards [(modelChart_isOpen_source hg hp a).mem_nhds hsrc] with x hx
          exact (modelChart hg hp a).left_inv hx
        have hcomp_fd := mfderiv_comp (g.c.cyl p j b y₀) hmd_s hmd1
        rw [hcomp_s.mfderiv_eq, mfderiv_id] at hcomp_fd
        have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀)) := by
          intro u v huv
          have hu : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm (Φ y₀))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀)) u) = u := by
            simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_fd.symm
          have hv : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (modelChart hg hp a).symm (Φ y₀))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) (g.c.cyl p j b y₀)) v) = v := by
            simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_fd.symm
          rw [← hu, ← hv, huv]
        have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ PlaneCoord := by
          rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
      rw [hmf]; exact hbij_ch.comp hbij_cyl
    obtain ⟨Uinv, hUinv_open, hy₀_inv, hinv⟩ :=
      hasSmoothChartInverse_of_contDiffAt_bijective hΦ_ev hΦ_bij
    have htgt : (g.u p (g.c.endPt p j b y₀), g.node j) ∈ g.tube.target := by
      have hfl := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y₀ hval
      have h1 : (g.node j, g.u p (g.c.endPt p j b y₀)) ∈ g.tube.target := by
        rw [hfl.1]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hfl.2.1).1
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h1).1
    have htgt_ev : ∀ᶠ y in 𝓝 y₀, (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
      letI := I.J.ac.manifold
      let uΦ : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm (Φ y)))
      have huΦ_cont : ContinuousAt uΦ y₀ :=
        ContinuousAt.comp (g := fun z => g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm z))) (f := Φ)
          ((contMDiffOn_modelU hg hp a).contMDiffAt
            ((modelChart_isOpen_target hg hp a).mem_nhds ((modelChart hg hp a).map_source hsrc))).continuousAt
          hΦ_sm.continuousAt
      have hopen_tgt_pair : IsOpen {x : I.X | (x, g.node j) ∈ g.tube.target} :=
        hg.2.2.2.1.2.1.preimage (continuous_id.prod_mk continuous_const)
      have huΦ0 : (uΦ y₀, g.node j) ∈ g.tube.target := by
        change (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm (Φ y₀))), g.node j) ∈ g.tube.target
        rw [(modelChart hg hp a).left_inv hsrc]; exact htgt
      filter_upwards [huΦ_cont.eventually (hopen_tgt_pair.mem_nhds huΦ0),
        hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)] with y hy_t hy_s
      change (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm (Φ y))), g.node j) ∈ g.tube.target at hy_t
      rwa [(modelChart hg hp a).left_inv hy_s] at hy_t
    have hM0_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z r' c' => cylToChartTgtMatrix hg hp a j b 0 z r' c') y := by
      filter_upwards [hopen_wide.mem_nhds hyw,
        hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc),
        htgt_ev] with y hy_w hy_s hy_t
      exact cylToChartTgtMatrix_contDiffAt hg hp a j b 0 hy_w hy_s hy_t
    have hM1_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z r' c' => cylToChartTgtMatrix hg hp a j b 1 z r' c') y := by
      filter_upwards [hopen_wide.mem_nhds hyw,
        hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc),
        htgt_ev] with y hy_w hy_s hy_t
      exact cylToChartTgtMatrix_contDiffAt hg hp a j b 1 hy_w hy_s hy_t
    have hmem_all : ∀ᶠ y in 𝓝 y₀,
        y ∈ Uinv ∧ Φ y ∈ A.dummyData.puncturedCore a ∧ ContDiffAt ℝ ∞ Φ y ∧
        ContDiffAt ℝ ∞ (fun z r' c' => cylToChartTgtMatrix hg hp a j b 0 z r' c') y ∧
        ContDiffAt ℝ ∞ (fun z r' c' => cylToChartTgtMatrix hg hp a j b 1 z r' c') y ∧
        g.c.cyl p j b y ∈ (modelChart hg hp a).source := by
      filter_upwards [hUinv_open.mem_nhds hy₀_inv,
        hΦ_sm.continuousAt.eventually ((isOpen_puncturedCore_model hg hp a).mem_nhds hpc),
        hΦ_ev, hM0_ev, hM1_ev,
        hcyl_sm.continuousAt.eventually ((modelChart_isOpen_source hg hp a).mem_nhds hsrc)]
        with y h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨Ω, hΩ_sub, hΩ_open, hy₀Ω⟩ := _root_.mem_nhds_iff.mp hmem_all
    refine ⟨a, Ω, hΩ_open, hy₀Ω, fun y hy => (hΩ_sub hy).2.1,
      fun r y hy => ((hΩ_sub hy).2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
      ?_, fun l r y hy => ?_, fun y hy => (hΩ_sub hy).2.2.2.2.2⟩
    · rcases hinv with ⟨himg_open, ginv, hginv_sm, hleft⟩
      have hΩ_Uinv : Ω ⊆ Uinv := fun y hy => (hΩ_sub hy).1
      have hΩ_img_open : IsOpen (Φ '' Ω) := by
        have heq_img : Φ '' Ω = (Φ '' Uinv) ∩ ginv ⁻¹' Ω := by
          ext w; constructor
          · rintro ⟨y, hy, rfl⟩
            refine ⟨⟨y, hΩ_Uinv hy, rfl⟩, ?_⟩
            change ginv (Φ y) ∈ Ω
            rw [hleft (hΩ_Uinv hy)]; exact hy
          · rintro ⟨⟨y, hy, rfl⟩, hgw⟩
            change ginv (Φ y) ∈ Ω at hgw
            rw [hleft hy] at hgw; exact ⟨y, hgw, rfl⟩
        rw [heq_img]
        exact (hginv_sm 0).continuousOn.isOpen_inter_preimage himg_open hΩ_open
      exact ⟨hΩ_img_open, ginv, fun r => (hginv_sm r).mono (Set.image_mono hΩ_Uinv),
        fun y hy => hleft (hΩ_Uinv hy)⟩
    · fin_cases l
      · exact ((hΩ_sub hy).2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      · exact ((hΩ_sub hy).2.2.2.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  choose idx Ω hΩ_open hy₀Ω hmaps hΦ_sm hinv hM_sm hsrc_on using hlocal
  obtain ⟨t, ht⟩ := hU_cpt.elim_finite_subcover (fun x : closure U => Ω x.1 x.2)
    (fun x => hΩ_open x.1 x.2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hy₀Ω x hx⟩)
  have hcov : closure U ⊆ ⋃ x : t, Ω x.1.1 x.1.2 := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hyx⟩
  obtain ⟨C0, hC0, htr0⟩ := transport (ι := G.UnitFrame (I := I)) (κ := t) (g.D.k - 1) U hU_open hU_cpt
    (fun x => Ω x.1.1 x.1.2) (fun x => hΩ_open x.1.1 x.1.2) hcov
    (fun x y => (modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y))
    (fun x => hΦ_sm x.1.1 x.1.2) (fun x => hinv x.1.1 x.1.2)
    (fun x => A.dummyData.puncturedCore (idx x.1.1 x.1.2))
    (fun x => isOpen_puncturedCore_model hg hp (idx x.1.1 x.1.2))
    (fun x => hmaps x.1.1 x.1.2)
    (fun x => cylToChartTgtMatrix hg hp (idx x.1.1 x.1.2) j b 0)
    (fun x => hM_sm x.1.1 x.1.2 0)
  obtain ⟨C1, hC1, htr1⟩ := transport (ι := G.UnitFrame (I := I)) (κ := t) (g.D.k - 1) U hU_open hU_cpt
    (fun x => Ω x.1.1 x.1.2) (fun x => hΩ_open x.1.1 x.1.2) hcov
    (fun x y => (modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y))
    (fun x => hΦ_sm x.1.1 x.1.2) (fun x => hinv x.1.1 x.1.2)
    (fun x => A.dummyData.puncturedCore (idx x.1.1 x.1.2))
    (fun x => isOpen_puncturedCore_model hg hp (idx x.1.1 x.1.2))
    (fun x => hmaps x.1.1 x.1.2)
    (fun x => cylToChartTgtMatrix hg hp (idx x.1.1 x.1.2) j b 1)
    (fun x => hM_sm x.1.1 x.1.2 1)
  let K : ℝ := (C0 + C1) * (Fintype.card t : ℝ)
  refine ⟨(2 : ℝ) ^ g.D.k * K ^ 2, by positivity, fun η G hT hG => ?_⟩
  have hcomp_eq : ∀ (l : Fin 2) (x : t),
      ∀ᵐ y ∂(volume.restrict (Ω x.1.1 x.1.2)),
        (fun r => g.neckForm p (w.form p η) j b y (l, r)) =
          (cylToChartTgtMatrix hg hp (idx x.1.1 x.1.2) j b l y).mulVec
            ((A.tgtMap w η).1 (idx x.1.1 x.1.2) ((modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y))) := by
    intro l x
    refine ae_restrict_of_forall_mem (hΩ_open x.1.1 x.1.2).measurableSet fun y hy => ?_
    have hsrc_y := hsrc_on x.1.1 x.1.2 y hy
    obtain ⟨⟨lin, hlin⟩, _, hl_anti⟩ := hT.1 (g.c.cyl p j b y)
    have hres := cylToChartTgtMatrix_apply hg hp (idx x.1.1 x.1.2) j b l hsrc_y lin
      (by simpa [hlin] using hl_anti)
    have hli : (modelChart hg hp (idx x.1.1 x.1.2)).symm
        ((modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y)) = g.c.cyl p j b y :=
      (modelChart hg hp (idx x.1.1 x.1.2)).left_inv hsrc_y
    change g.anchored p j b y (w.form p η (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l))) =
      (cylToChartTgtMatrix hg hp (idx x.1.1 x.1.2) j b l y).mulVec
        (modelTgtTriv hg hp (idx x.1.1 x.1.2)
          ((modelChart hg hp (idx x.1.1 x.1.2)).symm ((modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y)))
          (w.form p η ((modelChart hg hp (idx x.1.1 x.1.2)).symm ((modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y)))
            (modelTgtVec hg hp (idx x.1.1 x.1.2)
              ((modelChart hg hp (idx x.1.1 x.1.2)).symm ((modelChart hg hp (idx x.1.1 x.1.2)) (g.c.cyl p j b y))))))
    rw [hli, hlin]
    exact hres
  have hf_sob : ∀ x : t, IsChartSobolevVec (A.dummyData.puncturedCore (idx x.1.1 x.1.2)) (g.D.k - 1) 2
      ((A.tgtMap w η).1 (idx x.1.1 x.1.2)) := fun x =>
    tgtMap_isChartSobolevVec w hg hp η hT (idx x.1.1 x.1.2)
  have hres0 := htr0 _ hf_sob (fun y r => g.neckForm p (w.form p η) j b y (0, r)) (hcomp_eq 0)
  have hres1 := htr1 _ hf_sob (fun y r => g.neckForm p (w.form p η) j b y (1, r)) (hcomp_eq 1)
  have hsob_full : IsChartSobolevVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b) := by
    rintro ⟨l, r⟩
    fin_cases l
    · exact hres0.1 r
    · exact hres1.1 r
  have hsum_le : ∑ x : t, chartSobolevNormVec (A.dummyData.puncturedCore (idx x.1.1 x.1.2)) (g.D.k - 1) 2
        ((A.tgtMap w η).1 (idx x.1.1 x.1.2)) ≤
      (Fintype.card t : ℝ) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    calc ∑ x : t, chartSobolevNormVec (A.dummyData.puncturedCore (idx x.1.1 x.1.2)) (g.D.k - 1) 2
            ((A.tgtMap w η).1 (idx x.1.1 x.1.2))
        ≤ ∑ _x : t, tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) :=
          Finset.sum_le_sum fun x _ => core_le_tgtNorm (A.tgtMap w η) (idx x.1.1 x.1.2)
      _ = (Fintype.card t : ℝ) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcnorm_le : chartSobolevNormVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b) ≤
      K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    have hsplit : chartSobolevNormVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b) =
        chartSobolevNormVec U (g.D.k - 1) 2 (fun y r => g.neckForm p (w.form p η) j b y (0, r)) +
        chartSobolevNormVec U (g.D.k - 1) 2 (fun y r => g.neckForm p (w.form p η) j b y (1, r)) := by
      unfold chartSobolevNormVec; rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsplit]
    have h01 := add_le_add hres0.2 hres1.2
    rw [← add_mul] at h01
    calc _ ≤ (C0 + C1) * ∑ x : t, chartSobolevNormVec (A.dummyData.puncturedCore (idx x.1.1 x.1.2))
              (g.D.k - 1) 2 ((A.tgtMap w η).1 (idx x.1.1 x.1.2)) := h01
      _ ≤ (C0 + C1) * ((Fintype.card t : ℝ) * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) :=
          mul_le_mul_of_nonneg_left hsum_le (add_nonneg hC0 hC1)
      _ = K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by dsimp only [K]; ring
  have hwsq := (weightedSq_le_chartSobolevNormVec_sq hU_open hG hsob_full).2
  have hk_eq : g.D.k - 1 + 1 = g.D.k := by omega
  have hnn1 : 0 ≤ chartSobolevNormVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b) :=
    cnorm_nonneg _ _ _
  have hK_nn : 0 ≤ K := mul_nonneg (add_nonneg hC0 hC1) (Nat.cast_nonneg _)
  have hsq_le : (chartSobolevNormVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b)) ^ 2 ≤
      (K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    nlinarith [tgtNorm_nonneg (D := A.dummyData) (k := g.D.k) (δb := g.D.δ) (δm := 1 / 2) (A.tgtMap w η)]
  rw [← hk_eq]
  calc ∫ y in U, ∑ r ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (w.form p η) j b) G y r) ^ 2
      ≤ (2 : ℝ) ^ (g.D.k - 1 + 1) *
          (chartSobolevNormVec U (g.D.k - 1) 2 (g.neckForm p (w.form p η) j b)) ^ 2 := hwsq
    _ ≤ (2 : ℝ) ^ (g.D.k - 1 + 1) * (K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (2 : ℝ) ^ (g.D.k - 1 + 1) * K ^ 2 *
          (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower
