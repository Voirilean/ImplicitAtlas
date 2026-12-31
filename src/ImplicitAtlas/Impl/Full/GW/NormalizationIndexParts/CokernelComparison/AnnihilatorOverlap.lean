import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.AnnihilatorDensity

/-!
# Overlap transformation of the local holomorphic density `localHolDensity`

Proves `pushY_change` (invariance of `pushY` under chart change) and `localHolDensity_overlap`
(the local holomorphic densities on overlapping `SplitPatch`es satisfy the exact cocycle law
of `Overlap.localDensity_overlap`).
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

local instance (priority := high) instT2PlaneCoord' : T2Space PlaneCoord := planeCoord_t2

private lemma isClosed_of_isCompact_plane' {K : Set PlaneCoord} (hK : IsCompact K) : IsClosed K :=
  isClosed_of_isCompact_plane hK

section AnnihilatorOverlap

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Continuity of `dualFrame (P.coordFrame x) (H x)` on `P.coordOpen` when `H` is continuous. -/
lemma dualFrame_continuousOn (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ)
    {H : PlaneCoord → Fin n → ℂ} (hH : ∀ j : Fin n, ContinuousOn (fun x => H x j) P.coordOpen) :
    ContinuousOn (fun x => dualFrame (P.coordFrame x) (H x)) P.coordOpen := by
  refine continuousOn_pi.2 fun i => ?_
  have hsym := (frame_symm_contDiffOn (P.isOpen_coordOpen hHol) P.coordFrame
    (P.coordFrame_contDiffOn hHol) (Pi.single i 1)).continuousOn
  have hterm : ∀ j : Fin n, ContinuousOn
      (fun x => ((P.coordFrame x).symm (Pi.single i 1) j * H x j).re) P.coordOpen := fun j =>
    Complex.continuous_re.continuousOn.comp
      (((continuous_apply j).continuousOn.comp hsym (fun _ _ => mem_univ _)).mul (hH j))
      (fun _ _ => mem_univ _)
  simpa [dualFrame] using continuousOn_finset_sum Finset.univ fun j _ => hterm j

/-- Pointwise invariance of `glue` under chart change for compactly supported sections. -/
lemma glue_change_eq (a₁ a₂ : A) {K₁ : Set PlaneCoord} (hK₁ : K₁ ⊆ B.S.overlap a₁ a₂)
    {v₁ : PlaneCoord → ι → ℝ} (hsupp₁ : ∀ z ∉ K₁, v₁ z = 0)
    (b : A) {x : PlaneCoord} (hx : x ∈ (B.S.chart b).target) :
    glue B B.F a₁ v₁ b x = glue B B.F a₂ (glue B B.F a₁ v₁ a₂) b x := by
  set p := (B.S.chart b).symm x
  have hpb : p ∈ (B.S.chart b).source := (B.S.chart b).map_target hx
  by_cases hx₁ : x ∈ B.S.overlap b a₁
  · set y₁ := B.S.change b a₁ x
    have hpa₁ : p ∈ (B.S.chart a₁).source := ((mem_overlap B).1 hx₁).2
    have hy₁p : (B.S.chart a₁).symm y₁ = p := (B.S.chart a₁).left_inv hpa₁
    by_cases hy₁K : y₁ ∈ K₁
    · have hpa₂ : p ∈ (B.S.chart a₂).source := by
        have ho := ((mem_overlap B).1 (hK₁ hy₁K)).2
        rwa [hy₁p] at ho
      have hx₂ : x ∈ B.S.overlap b a₂ := (mem_overlap B).2 ⟨hx, hpa₂⟩
      set y₂ := B.S.change b a₂ x
      have hy₂t : y₂ ∈ (B.S.chart a₂).target := (B.S.chart a₂).map_source hpa₂
      have hy₂p : (B.S.chart a₂).symm y₂ = p := (B.S.chart a₂).left_inv hpa₂
      have hy₂o : y₂ ∈ B.S.overlap a₂ a₁ := (mem_overlap B).2 ⟨hy₂t, hy₂p.symm ▸ hpa₁⟩
      have hch₂₁ : B.S.change a₂ a₁ y₂ = y₁ := by
        show (B.S.chart a₁) ((B.S.chart a₂).symm y₂) = (B.S.chart a₁) p
        rw [hy₂p]
      simp only [glue, if_pos hx₁, if_pos hx₂]
      change B.F.trans a₁ b p *ᵥ v₁ y₁ =
        B.F.trans a₂ b p *ᵥ
          (if y₂ ∈ B.S.overlap a₂ a₁ then
            B.F.trans a₁ a₂ ((B.S.chart a₂).symm y₂) *ᵥ v₁ (B.S.change a₂ a₁ y₂) else 0)
      rw [if_pos hy₂o, hy₂p, hch₂₁, Matrix.mulVec_mulVec, B.F.trans_comp a₁ a₂ b p hpa₁ hpa₂ hpb]
    · simp only [glue, if_pos hx₁]
      change B.F.trans a₁ b p *ᵥ v₁ y₁ = _
      rw [hsupp₁ y₁ hy₁K, Matrix.mulVec_zero]
      symm
      split_ifs with hx₂ hy₂o
      · have hpa₂ : p ∈ (B.S.chart a₂).source := ((mem_overlap B).1 hx₂).2
        have hy₂p : (B.S.chart a₂).symm (B.S.change b a₂ x) = p := (B.S.chart a₂).left_inv hpa₂
        have hch₂₁ : B.S.change a₂ a₁ (B.S.change b a₂ x) = y₁ := by
          show (B.S.chart a₁) ((B.S.chart a₂).symm (B.S.change b a₂ x)) = (B.S.chart a₁) p
          rw [hy₂p]
        rw [hch₂₁, hsupp₁ y₁ hy₁K, Matrix.mulVec_zero, Matrix.mulVec_zero]
      · simp
      · rfl
  · simp only [glue, if_neg hx₁]
    symm
    split_ifs with hx₂ hy₂o
    · exfalso
      have hpa₂ : p ∈ (B.S.chart a₂).source := ((mem_overlap B).1 hx₂).2
      have hy₂p : (B.S.chart a₂).symm (B.S.change b a₂ x) = p := (B.S.chart a₂).left_inv hpa₂
      have hpa₁ : p ∈ (B.S.chart a₁).source := hy₂p ▸ ((mem_overlap B).1 hy₂o).2
      exact hx₁ ((mem_overlap B).2 ⟨hx, hpa₁⟩)
    · simp
    · rfl

/-- `pushY` is invariant under chart change when the support lies inside the overlap. -/
lemma pushY_change (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a₁ a₂ : A)
    {K₁ V₁ : Set PlaneCoord} (hK₁ : IsCompact K₁) (hV₁ : IsOpen V₁) (hKV₁ : K₁ ⊆ V₁)
    (hV₁c : V₁ ⊆ B.S.core a₁) (hK₁ov : K₁ ⊆ B.S.overlap a₁ a₂)
    {K₂ V₂ : Set PlaneCoord} (hK₂ : IsCompact K₂) (hV₂ : IsOpen V₂) (hKV₂ : K₂ ⊆ V₂)
    (hV₂c : V₂ ⊆ B.S.core a₂) (himg : B.S.change a₁ a₂ '' K₁ ⊆ K₂)
    {v₁ : PlaneCoord → ι → ℝ} (hv₁ : ContDiff ℝ ∞ v₁) (hsupp₁ : ∀ z ∉ K₁, v₁ z = 0)
    (hv₂ : ContDiff ℝ ∞ (glue B B.F a₁ v₁ a₂))
    (hsupp₂ : ∀ z ∉ K₂, glue B B.F a₁ v₁ a₂ z = 0) :
    pushY B RY a₁ hK₁ hV₁ hKV₁ hV₁c (hv₁.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp₁ =
      pushY B RY a₂ hK₂ hV₂ hKV₂ hV₂c (hv₂.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp₂ := by
  have _ := himg
  refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
  filter_upwards [pushY_sec B RY a₁ hK₁ hV₁ hKV₁ hV₁c _ hsupp₁ b,
    pushY_sec B RY a₂ hK₂ hV₂ hKV₂ hV₂c _ hsupp₂ b,
    ae_restrict_mem (B.S.isOpen_core b).measurableSet] with x h1 h2 hx
  rw [map_sub]
  show RY.sec _ b x - RY.sec _ b x = 0
  rw [h1, h2, glue_change_eq a₁ a₂ hK₁ov hsupp₁ b (extCore_sub B b hx), sub_self]

set_option maxHeartbeats 400000 in
/-- On any overlap of two `SplitPatch`es, `localHolDensity` satisfies the exact cocycle identity
of `Overlap.localDensity_overlap`. -/
lemma localHolDensity_overlap (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (P₁ P₂ : SplitPatch B d τ)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord) (j : Fin n) :
    localHolDensity hHol hKill hk RW RY D hD Λ hΛ P₁ y₁ j =
      localHolDensity hHol hKill hk RW RY D hD Λ hΛ P₂
        (B.S.change P₁.chartIdx P₂.chartIdx y₁) j *
        deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
        overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j := by
  let H₁ := localHolDensity hHol hKill hk RW RY D hD Λ hΛ P₁
  let H₂ := localHolDensity hHol hKill hk RW RY D hD Λ hΛ P₂
  refine overlap_density_of_pairing_eq P₁ P₂ hy₁ hne₁ ho hy₂ hne₂ (H₁ y₁)
    (H₂ (B.S.change P₁.chartIdx P₂.chartIdx y₁)) (fun η => ?_) j
  let a₁ := P₁.chartIdx
  let a₂ := P₂.chartIdx
  let ch := B.S.change a₁ a₂
  let S : Set PlaneCoord := P₁.coordOpen ∩ B.S.overlap a₁ a₂ ∩ ch ⁻¹' P₂.coordOpen
  have hS_open : IsOpen S := by
    have h2 := (B.smoothAtlas 0 a₁ a₂).continuousOn.isOpen_inter_preimage
      (B.hasOpenOverlaps a₁ a₂) (P₂.isOpen_coordOpen hHol)
    have hEq : S = P₁.coordOpen ∩ (B.S.overlap a₁ a₂ ∩ ch ⁻¹' P₂.coordOpen) := by
      ext x; simp [S, and_assoc]
    rw [hEq]; exact (P₁.isOpen_coordOpen hHol).inter h2
  have hy₁S : y₁ ∈ S := ⟨⟨hy₁, ho⟩, hy₂⟩
  let f₁ : PlaneCoord → ℝ := fun x => ∑ i : ι, η i * dualFrame (P₁.coordFrame x) (H₁ x) i
  let f₂ : PlaneCoord → ℝ := fun x =>
    |(fderiv ℝ ch x).det| *
      ∑ i : ι, (B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) i *
        dualFrame (P₂.coordFrame (ch x)) (H₂ (ch x)) i
  have hf₁_on : ContinuousOn f₁ S := by
    have hd := dualFrame_continuousOn hHol P₁ (localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ P₁)
    refine continuousOn_finset_sum Finset.univ fun i _ => continuousOn_const.mul ?_
    exact (continuous_apply i).continuousOn.comp (hd.mono fun x hx => hx.1.1) (fun _ _ => mem_univ _)
  have hf₂_on : ContinuousOn f₂ S := by
    have hfd : ContinuousOn (fderiv ℝ ch) (B.S.overlap a₁ a₂) :=
      (B.smoothAtlas 1 a₁ a₂).continuousOn_fderiv_of_isOpen (B.hasOpenOverlaps a₁ a₂) le_rfl
    have hdet : ContinuousOn (fun x => |(fderiv ℝ ch x).det|) S :=
      continuous_abs.continuousOn.comp
        (ContinuousLinearMap.continuous_det.continuousOn.comp
          (hfd.mono fun x hx => hx.1.2) (fun _ _ => mem_univ _))
        (fun _ _ => mem_univ _)
    have hch_c : ContinuousOn ch S := (B.smoothAtlas 0 a₁ a₂).continuousOn.mono fun x hx => hx.1.2
    have hd₂ := dualFrame_continuousOn hHol P₂ (localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ P₂)
    have htr_c : ContinuousOn (fun x => B.F.trans a₁ a₂ ((B.S.chart a₁).symm x)) S :=
      (smooth_target B 0 a₁ a₂).continuousOn.mono fun x hx => hx.1.2
    refine hdet.mul (continuousOn_finset_sum Finset.univ fun i _ => ?_)
    have hmv : ContinuousOn (fun x => (B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) i) S := by
      show ContinuousOn (fun x => ∑ l : ι, B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) i l * η l) S
      refine continuousOn_finset_sum Finset.univ fun l _ => ?_
      exact (((continuous_apply l).comp (continuous_apply i)).continuousOn.comp htr_c
        (fun _ _ => mem_univ _)).mul continuousOn_const
    exact hmv.mul ((continuous_apply i).continuousOn.comp
      (hd₂.comp hch_c fun x hx => hx.2) (fun _ _ => mem_univ _))
  have hf₁_cont : ContinuousAt f₁ y₁ := hf₁_on.continuousAt (hS_open.mem_nhds hy₁S)
  have hf₂_cont : ContinuousAt f₂ y₁ := hf₂_on.continuousAt (hS_open.mem_nhds hy₁S)
  by_contra hne
  set δ := f₂ y₁ - f₁ y₁
  have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
  let sgn : ℝ := if 0 < δ then 1 else -1
  have hpos : 0 < sgn * (f₂ y₁ - f₁ y₁) := by
    dsimp only [sgn, δ]
    split_ifs with h
    · simpa using h
    · push_neg at h
      have hlt : f₂ y₁ - f₁ y₁ < 0 := lt_of_le_of_ne h hδne
      linarith
  have hdiff_cont : ContinuousAt (fun x => sgn * (f₂ x - f₁ x)) y₁ :=
    continuousAt_const.mul (hf₂_cont.sub hf₁_cont)
  have hev : ∀ᶠ x in 𝓝 y₁, sgn * (f₂ y₁ - f₁ y₁) / 2 < sgn * (f₂ x - f₁ x) :=
    hdiff_cont.eventually (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hev.and (hS_open.mem_nhds hy₁S))
  let K₁ : Set PlaneCoord := closedBall y₁ (R / 2)
  let V₁ : Set PlaneCoord := ball y₁ R
  have hK₁ : IsCompact K₁ := isCompact_closedBall _ _
  have hKV₁ : K₁ ⊆ V₁ := closedBall_subset_ball (by linarith)
  have hV₁S : V₁ ⊆ S := fun x hx => (hRsub (ball_subset_closedBall hx)).2
  have hV₁P₁ : V₁ ⊆ P₁.coordOpen := fun x hx => (hV₁S hx).1.1
  have hK₁ov : K₁ ⊆ B.S.overlap a₁ a₂ := fun x hx => (hV₁S (hKV₁ hx)).1.2
  let b : ContDiffBump y₁ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let v₁ : PlaneCoord → ι → ℝ := fun x => (sgn * b x) • η
  have hv₁ : ContDiff ℝ ∞ v₁ := (contDiff_const.mul b.contDiff).smul contDiff_const
  have hsupp₁ : ∀ z ∉ K₁, v₁ z = 0 := fun z hz => by
    have hdist : R / 2 ≤ dist z y₁ := le_of_lt (not_le.1 fun hle => hz (mem_closedBall.2 hle))
    simp [v₁, b.zero_of_le_dist hdist]
  let K₂ : Set PlaneCoord := ch '' K₁
  have hK₂ : IsCompact K₂ := hK₁.image_of_continuousOn
    ((B.smoothAtlas 0 a₁ a₂).continuousOn.mono hK₁ov)
  have hK₂P₂ : K₂ ⊆ P₂.coordOpen := by
    rintro _ ⟨x, hx, rfl⟩; exact (hV₁S (hKV₁ hx)).2
  let v₂ : PlaneCoord → ι → ℝ := glue B B.F a₁ v₁ a₂
  have hsupp₂ : ∀ z ∉ K₂, v₂ z = 0 := fun z hz => by
    unfold v₂ glue
    split_ifs with hzo
    · obtain ⟨hback, _, _⟩ := extChange_back B a₂ a₁ hzo
      have hnotK₁ : B.S.change a₂ a₁ z ∉ K₁ := fun hm => hz ⟨_, hm, hback⟩
      rw [hsupp₁ _ hnotK₁, Matrix.mulVec_zero]
    · rfl
  have hv₂ : ContDiff ℝ ∞ v₂ := by
    refine contDiff_infty.2 fun m => contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ K₂
    · have hgs := glue_smooth B B.F (smooth_target B) a₁ a₂ hK₁
        (hKV₁.trans (hV₁P₁.trans (P₁.coordOpen_sub_core.trans (extCore_sub B a₁))))
        hsupp₁ m (hv₁.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      exact hgs.contDiffAt ((B.S.isOpen_target a₂).mem_nhds
        (extCore_sub B a₂ (P₂.coordOpen_sub_core (hK₂P₂ hy))))
    · refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_of_isCompact_plane' hK₂).isOpen_compl.mem_nhds hy] with z hz
      exact hsupp₂ z hz
  have hpush_eq := pushY_change RY a₁ a₂ hK₁ isOpen_ball hKV₁ (hV₁P₁.trans P₁.coordOpen_sub_core)
    hK₁ov hK₂ (P₂.isOpen_coordOpen hHol) hK₂P₂ P₂.coordOpen_sub_core Subset.rfl hv₁ hsupp₁ hv₂ hsupp₂
  have hL1 := annihilator_pushY_eq_integral hHol hKill hk RW RY D hD Λ hΛ P₁ hK₁ isOpen_ball hKV₁
    hV₁P₁ hv₁ hsupp₁
  have hL2 := annihilator_pushY_eq_integral hHol hKill hk RW RY D hD Λ hΛ P₂ hK₂
    (P₂.isOpen_coordOpen hHol) hK₂P₂ Subset.rfl hv₂ hsupp₂
  have heq_int : (∫ x in P₁.coordOpen, ∑ i : ι, v₁ x i * dualFrame (P₁.coordFrame x) (H₁ x) i) =
      ∫ y in P₂.coordOpen, ∑ i : ι, v₂ y i * dualFrame (P₂.coordFrame y) (H₂ y) i := by
    rw [← hL1, ← hL2, hpush_eq]
  have h1_eq : (∫ x in P₁.coordOpen, ∑ i : ι, v₁ x i * dualFrame (P₁.coordFrame x) (H₁ x) i) =
      ∫ x in K₁, (sgn * b x) * f₁ x := by
    rw [setIntegral_eq_of_subset_of_ae_diff_eq_zero (P₁.isOpen_coordOpen hHol).measurableSet.nullMeasurableSet
      (hKV₁.trans hV₁P₁) (Eventually.of_forall fun x hx => by simp [hsupp₁ x hx.2])]
    refine setIntegral_congr_fun hK₁.measurableSet fun x _ => ?_
    simp only [v₁, f₁, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h2_eq : (∫ y in P₂.coordOpen, ∑ i : ι, v₂ y i * dualFrame (P₂.coordFrame y) (H₂ y) i) =
      ∫ x in K₁, (sgn * b x) * f₂ x := by
    rw [setIntegral_eq_of_subset_of_ae_diff_eq_zero (P₂.isOpen_coordOpen hHol).measurableSet.nullMeasurableSet
      hK₂P₂ (Eventually.of_forall fun y hy => by simp [hsupp₂ y hy.2])]
    have hderiv : ∀ x ∈ K₁, HasFDerivWithinAt ch (fderiv ℝ ch x) K₁ x := fun x hx =>
      ((B.smoothAtlas 1 a₁ a₂).contDiffAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds (hK₁ov hx))
        |>.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn ch K₁ := fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 := (extChange_back B a₁ a₂ (hK₁ov hx₁)).1
      have h2 := (extChange_back B a₁ a₂ (hK₁ov hx₂)).1
      dsimp only [ch] at heq; rw [← h1, ← h2, heq]
    rw [show K₂ = ch '' K₁ from rfl,
      integral_image_eq_integral_abs_det_fderiv_smul volume hK₁.measurableSet hderiv hinj]
    refine setIntegral_congr_fun hK₁.measurableSet fun x hx => ?_
    obtain ⟨hback, hch_ov, hsymm⟩ := extChange_back B a₁ a₂ (hK₁ov hx)
    have hv₂x : v₂ (ch x) = (sgn * b x) • (B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) := by
      simp only [v₂, glue, ch, if_pos hch_ov, hback, hsymm, v₁, Matrix.mulVec_smul]
    rw [hv₂x, smul_eq_mul]
    simp only [f₂, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcont1 : ContinuousOn (fun x => (sgn * b x) * f₁ x) K₁ :=
    (continuousOn_const.mul b.continuous.continuousOn).mul (hf₁_on.mono (hKV₁.trans hV₁S))
  have hcont2 : ContinuousOn (fun x => (sgn * b x) * f₂ x) K₁ :=
    (continuousOn_const.mul b.continuous.continuousOn).mul (hf₂_on.mono (hKV₁.trans hV₁S))
  have hint_zero : ∫ x in K₁, b x * (sgn * (f₂ x - f₁ x)) = 0 := by
    have heq_sub : ∫ x in K₁, ((sgn * b x) * f₂ x - (sgn * b x) * f₁ x) = 0 := by
      rw [integral_sub (hcont2.integrableOn_compact hK₁) (hcont1.integrableOn_compact hK₁),
        ← h1_eq, ← h2_eq, heq_int, sub_self]
    rw [← heq_sub]
    refine setIntegral_congr_fun hK₁.measurableSet fun x _ => by ring
  have hnn : ∀ x ∈ K₁, 0 ≤ b x * (sgn * (f₂ x - f₁ x)) := fun x hx =>
    mul_nonneg b.nonneg (lt_trans (half_pos hpos) (hRsub (ball_subset_closedBall (hKV₁ hx))).1).le
  have hlb : ∫ x in ball y₁ (R / 4), (sgn * (f₂ y₁ - f₁ y₁) / 2) ≤
      ∫ x in K₁, b x * (sgn * (f₂ x - f₁ x)) := by
    have hball_sub : ball y₁ (R / 4) ⊆ K₁ :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hint_pos : IntegrableOn (fun x => b x * (sgn * (f₂ x - f₁ x))) K₁ volume :=
      (b.continuous.continuousOn.mul (continuousOn_const.mul
        ((hf₂_on.mono (hKV₁.trans hV₁S)).sub (hf₁_on.mono (hKV₁.trans hV₁S))))).integrableOn_compact hK₁
    calc ∫ x in ball y₁ (R / 4), (sgn * (f₂ y₁ - f₁ y₁) / 2)
        ≤ ∫ x in ball y₁ (R / 4), b x * (sgn * (f₂ x - f₁ x)) :=
          setIntegral_mono_on (integrableOn_const.2 (Or.inr measure_ball_lt_top))
            (hint_pos.mono_set hball_sub) measurableSet_ball fun x hx => by
              have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
              rw [hb1, one_mul]
              exact (hRsub (ball_subset_closedBall (hKV₁ (hball_sub hx)))).1.le
      _ ≤ ∫ x in K₁, b x * (sgn * (f₂ x - f₁ x)) :=
          setIntegral_mono_set hint_pos
            ((ae_restrict_iff' hK₁.measurableSet).2 (Eventually.of_forall hnn))
            (Eventually.of_forall hball_sub)
  rw [setIntegral_const, smul_eq_mul, hint_zero] at hlb
  have hvol_pos : 0 < (volume (ball y₁ (R / 4))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume y₁ (by positivity)).ne' measure_ball_lt_top.ne
  linarith [mul_pos hvol_pos (half_pos hpos)]

end AnnihilatorOverlap

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
