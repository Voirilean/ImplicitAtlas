import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitCover

/-!
# Local coordinate frame and holomorphic chart change on a `SplitPatch`
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

/-- Diagonal complex multiplication as a real-linear equivalence on `Fin n → ℂ`. -/
def diagMulEquiv {n : ℕ} (c : Fin n → ℂ) (hc : ∀ j, c j ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) where
  toFun v j := c j * v j
  invFun v j := (c j)⁻¹ * v j
  map_add' u v := by ext j; simp [mul_add]
  map_smul' r v := by ext j; simp [Complex.real_smul]; ring
  left_inv v := by ext j; simp [inv_mul_cancel_left₀ (hc j)]
  right_inv v := by ext j; simp [mul_inv_cancel_left₀ (hc j)]

namespace SplitPatch

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

lemma coordOpen_sub_target (P : SplitPatch B d τ) :
    P.coordOpen ⊆ (B.S.chart P.chartIdx).target :=
  P.coordOpen_sub_core.trans (subset_closure.trans (B.S.relCompact_core P.chartIdx).2)

/-- The coordinate of the center `P.p` in chart `P.chartIdx`. -/
def centerCoord (P : SplitPatch B d τ) : PlaneCoord :=
  B.S.chart P.chartIdx P.p.val

lemma centerCoord_mem (P : SplitPatch B d τ) : P.centerCoord ∈ P.coordOpen :=
  ⟨P.p.val, P.mem_ambientOpen, rfl⟩

/-- Map a coordinate point `y ∈ P.coordOpen` back to `Piece ℂ P.K` (defaulting to `P.p` outside). -/
def toPiece (P : SplitPatch B d τ) (y : PlaneCoord) : Piece ℂ P.K :=
  if hy : y ∈ P.coordOpen then
    ⟨(B.S.chart P.chartIdx).symm y, by
      rcases hy with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [(B.S.chart P.chartIdx).left_inv (P.U_sub_source q hq)]
      exact q.property⟩
  else P.p

lemma toPiece_val (P : SplitPatch B d τ) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    (P.toPiece y).val = (B.S.chart P.chartIdx).symm y := by
  simp only [toPiece, dif_pos hy]

lemma toPiece_mem_U (P : SplitPatch B d τ) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    P.toPiece y ∈ P.U := by
  rcases hy with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hmem : B.S.chart P.chartIdx q.val ∈ P.coordOpen := ⟨q.val, ⟨q, hq, rfl⟩, rfl⟩
  have hval : (P.toPiece (B.S.chart P.chartIdx q.val)).val = q.val := by
    rw [P.toPiece_val hmem, (B.S.chart P.chartIdx).left_inv (P.U_sub_source q hq)]
  have heq : P.toPiece (B.S.chart P.chartIdx q.val) = q := Subtype.ext hval
  rw [heq]; exact hq

lemma chart_toPiece (P : SplitPatch B d τ) {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    B.S.chart P.chartIdx (P.toPiece y).val = y := by
  rw [P.toPiece_val hy, (B.S.chart P.chartIdx).right_inv (P.coordOpen_sub_target hy)]

lemma toPiece_center (P : SplitPatch B d τ) : P.toPiece P.centerCoord = P.p := by
  apply Subtype.ext
  rw [P.toPiece_val P.centerCoord_mem]
  exact (B.S.chart P.chartIdx).left_inv (P.U_sub_source P.p P.mem_U)

lemma toPiece_ne_center (P : SplitPatch B d τ) {y : PlaneCoord}
    (hy : y ∈ P.coordOpen) (hne : y ≠ P.centerCoord) : P.toPiece y ≠ P.p := by
  intro h
  apply hne
  rw [← P.chart_toPiece hy, h]
  rfl

/-- The smooth complex local frame in chart coordinates on `P.coordOpen`. -/
def coordFrame (P : SplitPatch B d τ) (y : PlaneCoord) : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ) :=
  P.e (P.toPiece y)

lemma coordFrame_complex (P : SplitPatch B d τ) {y : PlaneCoord} (hy : y ∈ P.coordOpen)
    (v : Fin n → ℂ) :
    P.coordFrame y (Complex.I • v) = (B.J.J P.chartIdx y).mulVec (P.coordFrame y v) := by
  have h := P.e_complex (P.toPiece y) (P.toPiece_mem_U hy) v
  rwa [P.chart_toPiece hy] at h

/-- Complex coordinate transition from `P.coordOpen` to the centered manifold chart `chartAt ℂ P.p`. -/
def toCenter (P : SplitPatch B d τ) (y : PlaneCoord) : ℂ :=
  chartAt ℂ P.p (P.toPiece y)

lemma toCenter_center (P : SplitPatch B d τ) :
    P.toCenter P.centerCoord = chartAt ℂ P.p P.p := by
  simp only [toCenter, P.toPiece_center]

lemma toCenter_ne_center (P : SplitPatch B d τ) {y : PlaneCoord}
    (hy : y ∈ P.coordOpen) (hne : y ≠ P.centerCoord) :
    P.toCenter y ≠ chartAt ℂ P.p P.p := by
  intro h
  apply P.toPiece_ne_center hy hne
  exact (chartAt ℂ P.p).injOn (P.U_sub_chartAt (P.toPiece_mem_U hy))
    (P.U_sub_chartAt P.mem_U) h

lemma isOpen_planeToC_coordOpen (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ) :
    IsOpen (planeToC '' P.coordOpen) := by
  have heq : planeToC '' P.coordOpen = planeToC.symm ⁻¹' P.coordOpen := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, planeToC.symm_apply_apply] using hy
    · intro hw; exact ⟨planeToC.symm w, hw, planeToC.apply_symm_apply w⟩
  rw [heq]
  exact (P.isOpen_coordOpen hHol).preimage planeToC.symm.continuous

lemma toPiece_contMDiffOn (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => P.toPiece (planeToC.symm w)) (planeToC '' P.coordOpen) := by
  have hopen := P.isOpen_planeToC_coordOpen hHol
  have hval_cd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => (P.toPiece (planeToC.symm w)).val) (planeToC '' P.coordOpen) := by
    have hsub : planeToC '' P.coordOpen ⊆ {w : ℂ | planeToC.symm w ∈ (B.S.chart P.chartIdx).target} := by
      rintro w ⟨y, hy, rfl⟩
      simpa only [mem_setOf_eq, planeToC.symm_apply_apply] using P.coordOpen_sub_target hy
    refine ((hHol P.chartIdx).2.2.mono hsub).congr fun w hw => ?_
    rcases hw with ⟨y, hy, rfl⟩
    rw [planeToC.symm_apply_apply, P.toPiece_val hy]
    congr 1
    ext i; fin_cases i <;> simp [planeToC]
  intro w hw
  have h1 := hval_cd w hw
  rw [contMDiffWithinAt_iff] at h1 ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr h1.1, ?_⟩
  have hnhds : planeToC '' P.coordOpen ∈ 𝓝 w := hopen.mem_nhds hw
  have hcongr : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w (fun z => P.toPiece (planeToC.symm z))
      =ᶠ[𝓝 w] writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w (fun z => (P.toPiece (planeToC.symm z)).val) := by
    filter_upwards [hnhds] with z _
    rfl
  have h2' : ContDiffAt ℂ ω
      (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w (fun z => (P.toPiece (planeToC.symm z)).val)) w :=
    h1.2.contDiffAt (by simpa [extChartAt] using hnhds)
  exact (h2'.congr_of_eventuallyEq hcongr).contDiffWithinAt

lemma coordFrame_contDiffOn (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ)
    (v : Fin n → ℂ) :
    ContDiffOn ℝ ∞ (fun y => P.coordFrame y v) P.coordOpen := by
  have htoPiece_r : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ => P.toPiece (planeToC.symm w)) (planeToC '' P.coordOpen) := by
    intro w hw
    have h := (P.toPiece_contMDiffOn hHol) w hw
    rw [contMDiffWithinAt_iff] at h ⊢
    exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  have hmaps : MapsTo (fun w : ℂ => P.toPiece (planeToC.symm w)) (planeToC '' P.coordOpen) P.U := by
    rintro w ⟨y, hy, rfl⟩
    dsimp only
    rw [planeToC.symm_apply_apply]
    exact P.toPiece_mem_U hy
  have hcomp_c : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
      (fun w : ℂ => P.coordFrame (planeToC.symm w) v) (planeToC '' P.coordOpen) :=
    (P.e_smooth v).comp htoPiece_r hmaps
  have hcd_c : ContDiffOn ℝ ∞
      (fun w : ℂ => P.coordFrame (planeToC.symm w) v) (planeToC '' P.coordOpen) :=
    contMDiffOn_iff_contDiffOn.mp hcomp_c
  have hcomp := hcd_c.comp planeToC.contDiff.contDiffOn (mapsTo_image planeToC P.coordOpen)
  refine hcomp.congr fun y _ => ?_
  simp only [Function.comp_apply, planeToC.symm_apply_apply]

lemma toCenter_contDiffOn_C (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ) :
    ContDiffOn ℂ ω (fun w : ℂ => P.toCenter (planeToC.symm w)) (planeToC '' P.coordOpen) := by
  have hchart : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ P.p) P.U :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := P.p)).mono P.U_sub_chartAt
  have hmaps : MapsTo (fun w : ℂ => P.toPiece (planeToC.symm w)) (planeToC '' P.coordOpen) P.U := by
    rintro w ⟨y, hy, rfl⟩
    dsimp only
    rw [planeToC.symm_apply_apply]
    exact P.toPiece_mem_U hy
  exact contMDiffOn_iff_contDiffOn.mp (hchart.comp (P.toPiece_contMDiffOn hHol) hmaps)

lemma toCenter_differentiableAt_C (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ)
    {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    DifferentiableAt ℂ (fun w : ℂ => P.toCenter (planeToC.symm w)) (planeToC y) := by
  have hcd := (P.toCenter_contDiffOn_C hHol).contDiffAt
    ((P.isOpen_planeToC_coordOpen hHol).mem_nhds (mem_image_of_mem planeToC hy))
  exact hcd.differentiableAt (by simp)

lemma toCenter_deriv_ne_zero (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ)
    {y : PlaneCoord} (hy : y ∈ P.coordOpen) :
    deriv (fun w : ℂ => P.toCenter (planeToC.symm w)) (planeToC y) ≠ 0 := by
  let ψ : ℂ → ℂ := fun w => P.toCenter (planeToC.symm w)
  let φ : ℂ → ℂ := fun z => planeToC (B.S.chart P.chartIdx ((chartAt ℂ P.p).symm z).val)
  have hψ_diff : DifferentiableAt ℂ ψ (planeToC y) := P.toCenter_differentiableAt_C hHol hy
  have hq : P.toPiece y ∈ P.U := P.toPiece_mem_U hy
  have hz_mem : ψ (planeToC y) ∈ (chartAt ℂ P.p).target := by
    simp only [ψ, planeToC.symm_apply_apply, toCenter]
    exact (chartAt ℂ P.p).map_source (P.U_sub_chartAt hq)
  have hφ_diff : DifferentiableAt ℂ φ (ψ (planeToC y)) := by
    have hinv : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ P.p).symm (ψ (planeToC y)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := P.p)).contMDiffAt
        ((chartAt ℂ P.p).open_target.mem_nhds hz_mem)
    have hval_src : ((chartAt ℂ P.p).symm (ψ (planeToC y))).val ∈ (B.S.chart P.chartIdx).source := by
      have heq : (chartAt ℂ P.p).symm (ψ (planeToC y)) = P.toPiece y := by
        simp only [ψ, planeToC.symm_apply_apply, toCenter]
        exact (chartAt ℂ P.p).left_inv (P.U_sub_chartAt hq)
      rw [heq]; exact P.U_sub_source _ hq
    have hch : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : Γ.N => planeToC (B.S.chart P.chartIdx z))
        ((chartAt ℂ P.p).symm (ψ (planeToC y))).val := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : Γ.N => planeToC (B.S.chart P.chartIdx z)) (B.S.chart P.chartIdx).source :=
        (hHol P.chartIdx).2.1.congr fun z _ => (chartToC_eq_planeToC P.chartIdx z).symm
      exact h1.contMDiffAt ((hHol P.chartIdx).1.mem_nhds hval_src)
    have hsub_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (Subtype.val : Piece ℂ P.K → Γ.N) ((chartAt ℂ P.p).symm (ψ (planeToC y))) :=
      contMDiff_subtype_val.contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ (ψ (planeToC y)) :=
      (hch.comp _ hsub_cm).comp _ hinv
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
  have hcomp_id : (φ ∘ ψ) =ᶠ[𝓝 (planeToC y)] id := by
    filter_upwards [(P.isOpen_planeToC_coordOpen hHol).mem_nhds (mem_image_of_mem planeToC hy)] with w hw
    rcases hw with ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, id_eq, φ, ψ, planeToC.symm_apply_apply, toCenter]
    rw [(chartAt ℂ P.p).left_inv (P.U_sub_chartAt (P.toPiece_mem_U hx)), P.chart_toPiece hx]
  have h1 : deriv (φ ∘ ψ) (planeToC y) = 1 := by
    rw [hcomp_id.deriv_eq, deriv_id (planeToC y)]
  rw [deriv_comp (planeToC y) hφ_diff hψ_diff] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end SplitPatch

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
