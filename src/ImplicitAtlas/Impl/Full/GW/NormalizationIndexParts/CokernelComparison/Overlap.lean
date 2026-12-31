import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.LocalDensity

/-!
# Overlap transformation laws for split frames, `(0,1)`-cocycles, and local holomorphic densities
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff Classical Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section ChangeOfCoords

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

/-- Complex-coordinate form of the chart transition `B.S.change a b`. -/
def changeC (a b : A) (w : ℂ) : ℂ :=
  planeToC (B.S.change a b (planeToC.symm w))

lemma planeToC_fderiv_change (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b)
    (v : PlaneCoord) :
    planeToC (fderiv ℝ (B.S.change a b) y v) =
      planeToC (fderiv ℝ (B.S.change a b) y (planeDir 0)) * planeToC v := by
  have hcr := B.holomorphicAtlas a b y hy
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [planeToC_apply, hcr.1, hcr.2] <;> ring

lemma hasDerivAt_changeC (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    HasDerivAt (changeC B a b)
      (planeToC (fderiv ℝ (B.S.change a b) y (planeDir 0))) (planeToC y) := by
  have hfd : HasFDerivAt (B.S.change a b) (fderiv ℝ (B.S.change a b) y) y :=
    ((B.smoothAtlas 1 a b).contDiffAt ((B.hasOpenOverlaps a b).mem_nhds hy)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun x => planeToC (B.S.change a b x))
      (planeToC.toContinuousLinearMap.comp (fderiv ℝ (B.S.change a b) y))
      (planeToC.symm (planeToC y)) := by
    simpa only [planeToC.symm_apply_apply] using planeToC.toContinuousLinearMap.hasFDerivAt.comp y hfd
  have hsymm : HasFDerivAt (planeToC.symm : ℂ → PlaneCoord)
      planeToC.symm.toContinuousLinearMap (planeToC y) :=
    planeToC.symm.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (changeC B a b)
      ((planeToC.toContinuousLinearMap.comp (fderiv ℝ (B.S.change a b) y)).comp
        planeToC.symm.toContinuousLinearMap) (planeToC y) :=
    h1.comp (planeToC y) hsymm
  rw [hasDerivAt_iff_isLittleO]
  refine hcomp.isLittleO.congr' (Eventually.of_forall fun w => ?_) (Eventually.of_forall fun _ => rfl)
  change changeC B a b w - changeC B a b (planeToC y) -
      planeToC (fderiv ℝ (B.S.change a b) y (planeToC.symm (w - planeToC y))) =
    changeC B a b w - changeC B a b (planeToC y) -
      (w - planeToC y) • planeToC (fderiv ℝ (B.S.change a b) y (planeDir 0))
  rw [planeToC_fderiv_change B a b hy, planeToC.apply_symm_apply, smul_eq_mul, mul_comm]

lemma deriv_changeC_eq (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    deriv (changeC B a b) (planeToC y) =
      planeToC (fderiv ℝ (B.S.change a b) y (planeDir 0)) :=
  (hasDerivAt_changeC B a b hy).deriv

lemma abs_det_fderiv_change (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    |(fderiv ℝ (B.S.change a b) y).det| = ‖deriv (changeC B a b) (planeToC y)‖ ^ 2 := by
  have hcr := B.holomorphicAtlas a b y hy
  have hdet : (fderiv ℝ (B.S.change a b) y).det =
      fderiv ℝ (B.S.change a b) y (planeDir 0) 0 ^ 2 +
        fderiv ℝ (B.S.change a b) y (planeDir 0) 1 ^ 2 := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    change fderiv ℝ (B.S.change a b) y (planeDir 0) 0 * fderiv ℝ (B.S.change a b) y (planeDir 1) 1 -
      fderiv ℝ (B.S.change a b) y (planeDir 1) 0 * fderiv ℝ (B.S.change a b) y (planeDir 0) 1 = _
    rw [hcr.1, hcr.2]; ring
  rw [hdet, deriv_changeC_eq B a b hy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [planeToC_apply, sq]
  exact abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

end ChangeOfCoords

section OverlapIdentities

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

lemma zeroOne_frame_apply (P : SplitPatch B d τ) (a : A) {y₁ : PlaneCoord}
    (ho : y₁ ∈ B.S.overlap a P.chartIdx)
    (hy₂ : B.S.change a P.chartIdx y₁ ∈ P.coordOpen) (η : ι → ℝ) :
    starRingEnd ℂ (deriv (changeC B a P.chartIdx) (planeToC y₁)) •
        (P.coordFrame (B.S.change a P.chartIdx y₁)).symm
          (B.F.trans a P.chartIdx ((B.S.chart a).symm y₁) *ᵥ η) =
      (P.coordFrame (B.S.change a P.chartIdx y₁)).symm
        (B.T.trans a P.chartIdx ((B.S.chart a).symm y₁) *ᵥ η) := by
  set y₂ := B.S.change a P.chartIdx y₁
  set α := deriv (changeC B a P.chartIdx) (planeToC y₁)
  set w := (P.coordFrame y₂).symm (B.F.trans a P.chartIdx ((B.S.chart a).symm y₁) *ᵥ η)
  apply (P.coordFrame y₂).injective
  rw [LinearEquiv.apply_symm_apply]
  have hconj : starRingEnd ℂ α • w = (α.re : ℝ) • w - (α.im : ℝ) • (Complex.I • w) := by
    ext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    have hre : (α.re : ℂ) - (α.im : ℂ) * Complex.I = starRingEnd ℂ α := by
      apply Complex.ext <;> simp
    rw [← hre]; ring
  rw [hconj, map_sub, map_smul, map_smul, P.coordFrame_complex hy₂, LinearEquiv.apply_symm_apply]
  have hα : α = planeToC (fderiv ℝ (B.S.change a P.chartIdx) y₁ (planeDir 0)) :=
    deriv_changeC_eq B a P.chartIdx ho
  have hre : α.re = fderiv ℝ (B.S.change a P.chartIdx) y₁ (planeDir 0) 0 := by
    rw [hα]; simp [planeToC_apply]
  have him : α.im = fderiv ℝ (B.S.change a P.chartIdx) y₁ (planeDir 0) 1 := by
    rw [hα]; simp [planeToC_apply]
  have hzo := congrArg (fun M => M *ᵥ η) (B.zeroOne a P.chartIdx y₁ ho)
  dsimp only at hzo
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hzo
  rw [hre, him, hzo]

/-- Diagonal factor `λ_{12,j}` relating `P₁.coordFrame` and `P₂.coordFrame` on overlaps. -/
def overlapFactor (P₁ P₂ : SplitPatch B d τ) (y₁ y₂ : PlaneCoord) (j : Fin n) : ℂ :=
  (P₂.toCenter y₂ - chartAt ℂ P₂.p P₂.p) ^ d P₂.K j P₂.p /
    (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ d P₁.K j P₁.p

lemma frame_transition_diag (P₁ P₂ : SplitPatch B d τ)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord)
    (u : Fin n → ℂ) :
    B.T.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ P₁.coordFrame y₁ u =
      P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁)
        (fun j => overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j * u j) := by
  set y₂ := B.S.change P₁.chartIdx P₂.chartIdx y₁
  set q₁ := P₁.toPiece y₁
  set q₂ := P₂.toPiece y₂
  have hval : q₁.val = q₂.val := by
    rw [P₁.toPiece_val hy₁, P₂.toPiece_val hy₂]
    exact ((B.S.chart P₂.chartIdx).left_inv ho.2).symm
  have hq₁_src : q₁.val ∈ (B.S.chart P₂.chartIdx).source := by rw [P₁.toPiece_val hy₁]; exact ho.2
  have hq₂_src : q₂.val ∈ (B.S.chart P₂.chartIdx).source := P₂.U_sub_source q₂ (P₂.toPiece_mem_U hy₂)
  let v : Fin n → ℂ := fun j => (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) * u j
  have h1 := P₁.frame_eq q₁ (P₁.toPiece_mem_U hy₁) (Or.inl (P₁.toPiece_ne_center hy₁ hne₁))
    P₂.chartIdx hq₁_src v
  have h2 := P₂.frame_eq q₂ (P₂.toPiece_mem_U hy₂) (Or.inl (P₂.toPiece_ne_center hy₂ hne₂))
    P₂.chartIdx hq₂_src v
  rw [B.T.trans_self P₂.chartIdx q₂.val hq₂_src, Matrix.one_mulVec] at h2
  rw [hval] at h1
  have h1' : B.T.trans P₁.chartIdx P₂.chartIdx q₂.val *ᵥ P₁.coordFrame y₁ u = τ P₂.chartIdx q₂.val v := by
    rw [h1]
    apply congrArg (B.T.trans P₁.chartIdx P₂.chartIdx q₂.val *ᵥ ·)
    change P₁.e q₁ u = P₁.e q₁ _
    congr 1; ext j
    have hne : P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p ≠ 0 :=
      sub_ne_zero.mpr (P₁.toCenter_ne_center hy₁ hne₁)
    change u j = (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ d P₁.K j P₁.p *
        ((P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) * u j)
    rw [← mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
  rw [← P₁.toPiece_val hy₁, hval, h1', h2]
  congr 1; ext j
  simp only [overlapFactor, v, SplitPatch.toCenter, div_eq_mul_inv, zpow_neg]; ring

private lemma localDensity_overlap_same_K (hHol : HolomorphicCharts Γ B)
    {K : ConnectedComponents Γ.N} (P₁ P₂ : SplitPatch B d τ)
    (hK₁ : P₁.K = K) (hK₂ : P₂.K = K) (g : DualSpace d)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord) (j : Fin n) :
    localDensity P₁ g y₁ j =
      localDensity P₂ g (B.S.change P₁.chartIdx P₂.chartIdx y₁) j *
        deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
        overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j := by
  subst hK₁
  rcases P₂ with ⟨K₂, p₂, a₂, U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
  dsimp only at hK₂; subst hK₂
  let P₂ : SplitPatch B d τ := ⟨P₁.K, p₂, a₂, U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
  set y₂ := B.S.change P₁.chartIdx P₂.chartIdx y₁
  have hq_eq : P₁.toPiece y₁ = P₂.toPiece y₂ := by
    apply Subtype.ext
    rw [P₁.toPiece_val hy₁, P₂.toPiece_val hy₂]
    exact ((B.S.chart P₂.chartIdx).left_inv ho.2).symm
  rw [localDensity_eq_off_center P₁ g hne₁ j, localDensity_eq_off_center P₂ g hne₂ j]
  have hcf := chartFactor_change P₁.p P₂.p
    (P₁.U_sub_chartAt (P₁.toPiece_mem_U hy₁))
    (hq_eq ▸ P₂.U_sub_chartAt (P₂.toPiece_mem_U hy₂))
  let ψ₁ : ℂ → ℂ := fun w => P₁.toCenter (planeToC.symm w)
  let ψ₂ : ℂ → ℂ := fun w => P₂.toCenter (planeToC.symm w)
  let tr : ℂ → ℂ := fun z => chartAt ℂ P₂.p ((chartAt ℂ P₁.p).symm z)
  have hch_diff : DifferentiableAt ℂ (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) :=
    (hasDerivAt_changeC B P₁.chartIdx P₂.chartIdx ho).differentiableAt
  have hch_at : changeC B P₁.chartIdx P₂.chartIdx (planeToC y₁) = planeToC y₂ := by
    simp only [changeC, planeToC.symm_apply_apply, y₂]
  have hev_comp : (ψ₂ ∘ changeC B P₁.chartIdx P₂.chartIdx) =ᶠ[𝓝 (planeToC y₁)] (tr ∘ ψ₁) := by
    have h1_ev := (P₁.isOpen_planeToC_coordOpen hHol).mem_nhds (mem_image_of_mem planeToC hy₁)
    have h2_ev := hch_diff.continuousAt.eventually
      ((P₂.isOpen_planeToC_coordOpen hHol).mem_nhds (by rw [hch_at]; exact mem_image_of_mem planeToC hy₂))
    have ho_ev : ∀ᶠ w in 𝓝 (planeToC y₁), planeToC.symm w ∈ B.S.overlap P₁.chartIdx P₂.chartIdx :=
      planeToC.symm.continuous.continuousAt.eventually
        ((B.hasOpenOverlaps P₁.chartIdx P₂.chartIdx).mem_nhds
          (by simpa only [planeToC.symm_apply_apply] using ho))
    filter_upwards [h1_ev, h2_ev, ho_ev] with w hw1 hw2 hwo
    rcases hw1 with ⟨x, hx, rfl⟩
    simp only [planeToC.symm_apply_apply] at hwo
    have hx2 : B.S.change P₁.chartIdx P₂.chartIdx x ∈ P₂.coordOpen := by
      rcases hw2 with ⟨x', hx', heq⟩
      have : x' = B.S.change P₁.chartIdx P₂.chartIdx x := by
        apply planeToC.injective; simpa only [changeC, planeToC.symm_apply_apply] using heq
      rwa [← this]
    simp only [Function.comp_apply, ψ₂, ψ₁, tr, changeC, planeToC.symm_apply_apply, SplitPatch.toCenter]
    rw [(chartAt ℂ P₁.p).left_inv (P₁.U_sub_chartAt (P₁.toPiece_mem_U hx))]
    congr 1; apply Subtype.ext
    rw [P₂.toPiece_val hx2, P₁.toPiece_val hx]
    exact (B.S.chart P₂.chartIdx).left_inv hwo.2
  have htr_diff : DifferentiableAt ℂ tr (ψ₁ (planeToC y₁)) := by
    have h1 : ψ₁ (planeToC y₁) = chartAt ℂ P₁.p (P₁.toPiece y₁) := by
      simp only [ψ₁, planeToC.symm_apply_apply, SplitPatch.toCenter]
    rw [h1]
    exact (chart_transition_analyticAt P₁.p P₂.p (P₁.U_sub_chartAt (P₁.toPiece_mem_U hy₁))
      (hq_eq ▸ P₂.U_sub_chartAt (P₂.toPiece_mem_U hy₂))).differentiableAt
  have hchain : deriv ψ₂ (planeToC y₂) * deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) =
      deriv tr (P₁.toCenter y₁) * deriv ψ₁ (planeToC y₁) := by
    have hL := deriv_comp (planeToC y₁) (hch_at ▸ P₂.toCenter_differentiableAt_C hHol hy₂) hch_diff
    have hR := deriv_comp (planeToC y₁) htr_diff (P₁.toCenter_differentiableAt_C hHol hy₁)
    rw [hch_at] at hL
    have hψ1 : ψ₁ (planeToC y₁) = P₁.toCenter y₁ := by simp only [ψ₁, planeToC.symm_apply_apply]
    rw [hψ1] at hR; rw [← hL, ← hR, hev_comp.deriv_eq]
  have hne2 : P₂.toCenter y₂ - chartAt ℂ P₂.p P₂.p ≠ 0 :=
    sub_ne_zero.mpr (P₂.toCenter_ne_center hy₂ hne₂)
  have hpow : (P₂.toCenter y₂ - chartAt ℂ P₂.p P₂.p) ^ (-d P₁.K j P₂.p) *
      overlapFactor P₁ P₂ y₁ y₂ j = (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) := by
    simp only [overlapFactor, div_eq_mul_inv, zpow_neg]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hne2), one_mul]
  change (g P₁.K j).val (P₁.toPiece y₁) *
      chartFactor (Piece ℂ P₁.K) P₁.p (chartAt ℂ P₁.p (P₁.toPiece y₁)) *
      (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) * deriv ψ₁ (planeToC y₁) =
    (g P₁.K j).val (P₂.toPiece y₂) *
      chartFactor (Piece ℂ P₁.K) P₂.p (chartAt ℂ P₂.p (P₂.toPiece y₂)) *
      (P₂.toCenter y₂ - chartAt ℂ P₂.p P₂.p) ^ (-d P₁.K j P₂.p) * deriv ψ₂ (planeToC y₂) *
      deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) * overlapFactor P₁ P₂ y₁ y₂ j
  rw [hcf, ← hq_eq]
  calc (g P₁.K j).val (P₁.toPiece y₁) *
          (deriv tr (P₁.toCenter y₁) * chartFactor (Piece ℂ P₁.K) P₂.p (chartAt ℂ P₂.p (P₁.toPiece y₁))) *
          (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) * deriv ψ₁ (planeToC y₁)
      = (g P₁.K j).val (P₁.toPiece y₁) * chartFactor (Piece ℂ P₁.K) P₂.p (chartAt ℂ P₂.p (P₁.toPiece y₁)) *
          (P₁.toCenter y₁ - chartAt ℂ P₁.p P₁.p) ^ (-d P₁.K j P₁.p) *
          (deriv tr (P₁.toCenter y₁) * deriv ψ₁ (planeToC y₁)) := by ring
    _ = (g P₁.K j).val (P₁.toPiece y₁) * chartFactor (Piece ℂ P₁.K) P₂.p (chartAt ℂ P₂.p (P₁.toPiece y₁)) *
          ((P₂.toCenter y₂ - chartAt ℂ P₂.p P₂.p) ^ (-d P₁.K j P₂.p) * overlapFactor P₁ P₂ y₁ y₂ j) *
          (deriv ψ₂ (planeToC y₂) * deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁)) := by
        rw [← hchain, ← hpow]
    _ = _ := by ring

lemma localDensity_overlap (hHol : HolomorphicCharts Γ B)
    (P₁ P₂ : SplitPatch B d τ) (g : DualSpace d)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord) (j : Fin n) :
    localDensity P₁ g y₁ j =
      localDensity P₂ g (B.S.change P₁.chartIdx P₂.chartIdx y₁) j *
        deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
        overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j := by
  have hK : P₁.K = P₂.K := by
    have h1 := (P₁.toPiece y₁).property
    have h2 := (P₂.toPiece (B.S.change P₁.chartIdx P₂.chartIdx y₁)).property
    have hval : (P₁.toPiece y₁).val = (P₂.toPiece (B.S.change P₁.chartIdx P₂.chartIdx y₁)).val := by
      rw [P₁.toPiece_val hy₁, P₂.toPiece_val hy₂]
      exact ((B.S.chart P₂.chartIdx).left_inv ho.2).symm
    change ConnectedComponents.mk (P₁.toPiece y₁).val = P₁.K at h1
    change ConnectedComponents.mk (P₂.toPiece _).val = P₂.K at h2
    rw [← h1, hval, h2]
  exact localDensity_overlap_same_K hHol P₁ P₂ rfl hK.symm g hy₁ hne₁ ho hy₂ hne₂ j

lemma pairing_eq_of_density_overlap (P₁ P₂ : SplitPatch B d τ)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord)
    (H₁ H₂ : Fin n → ℂ)
    (hH : ∀ j, H₁ j = H₂ j * deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
      overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j)
    (η : ι → ℝ) :
    |(fderiv ℝ (B.S.change P₁.chartIdx P₂.chartIdx) y₁).det| *
        ∑ i : ι, (B.F.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η) i *
          dualFrame (P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁)) H₂ i =
      ∑ i : ι, η i * dualFrame (P₁.coordFrame y₁) H₁ i := by
  set y₂ := B.S.change P₁.chartIdx P₂.chartIdx y₁
  set α := deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁)
  set u := (P₁.coordFrame y₁).symm η
  set w := (P₂.coordFrame y₂).symm
    (B.F.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η)
  have hη : η = P₁.coordFrame y₁ u := ((P₁.coordFrame y₁).apply_symm_apply η).symm
  have hFη : B.F.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η =
      P₂.coordFrame y₂ w := ((P₂.coordFrame y₂).apply_symm_apply _).symm
  rw [abs_det_fderiv_change B P₁.chartIdx P₂.chartIdx ho, hFη, sum_mul_dualFrame]
  conv_rhs => rw [hη, sum_mul_dualFrame]
  have hzo : starRingEnd ℂ α • w = fun j => overlapFactor P₁ P₂ y₁ y₂ j * u j := by
    have h1 := zeroOne_frame_apply P₂ P₁.chartIdx ho hy₂ η
    have h2 := frame_transition_diag P₁ P₂ hy₁ hne₁ ho hy₂ hne₂ u
    rw [← hη] at h2; rw [h1, h2, LinearEquiv.symm_apply_apply]
  have hnorm : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * starRingEnd ℂ α := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrFun hzo j; simp only [Pi.smul_apply, smul_eq_mul] at hj
  rw [hnorm, hH j]
  calc α * starRingEnd ℂ α * (w j * H₂ j)
      = (starRingEnd ℂ α * w j) * (H₂ j * α) := by ring
    _ = (overlapFactor P₁ P₂ y₁ y₂ j * u j) * (H₂ j * α) := by rw [hj]
    _ = u j * (H₂ j * α * overlapFactor P₁ P₂ y₁ y₂ j) := by ring

lemma overlap_density_of_pairing_eq (P₁ P₂ : SplitPatch B d τ)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (hne₁ : y₁ ≠ P₁.centerCoord)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen)
    (hne₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ≠ P₂.centerCoord)
    (H₁ H₂ : Fin n → ℂ)
    (hpair : ∀ η : ι → ℝ,
      |(fderiv ℝ (B.S.change P₁.chartIdx P₂.chartIdx) y₁).det| *
          ∑ i : ι, (B.F.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η) i *
            dualFrame (P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁)) H₂ i =
        ∑ i : ι, η i * dualFrame (P₁.coordFrame y₁) H₁ i) :
    ∀ j, H₁ j = H₂ j * deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
      overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j := by
  let H₁' : Fin n → ℂ := fun j =>
    H₂ j * deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁) *
      overlapFactor P₁ P₂ y₁ (B.S.change P₁.chartIdx P₂.chartIdx y₁) j
  have hEq : dualFrame (P₁.coordFrame y₁) H₁ = dualFrame (P₁.coordFrame y₁) H₁' := by
    ext i
    have h1 := hpair (Pi.single i 1)
    have h2 := pairing_eq_of_density_overlap P₁ P₂ hy₁ hne₁ ho hy₂ hne₂ H₁' H₂ (fun _ => rfl)
      (Pi.single i 1)
    have h12 : ∑ k : ι, (Pi.single i (1 : ℝ) : ι → ℝ) k * dualFrame (P₁.coordFrame y₁) H₁ k =
        ∑ k : ι, (Pi.single i (1 : ℝ) : ι → ℝ) k * dualFrame (P₁.coordFrame y₁) H₁' k :=
      h1.symm.trans h2
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using h12
  intro j
  exact congrFun (dualFrame_injective (P₁.coordFrame y₁) hEq) j

end OverlapIdentities

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
