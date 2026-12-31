import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Divisor

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Filter Set ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.GW.NodalIndex

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

def xy : ℂ →L[ℝ] PlaneCoord :=
  ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]

def zz : PlaneCoord →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

theorem xy_eq (z : ℂ) : xy z = ![z.re,z.im] := by
  ext i
  fin_cases i <;> rfl

theorem zz_eq (y : PlaneCoord) : zz y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by
  change (y 0 : ℂ) + Complex.I * (y 1 : ℂ) = _
  rw [mul_comm Complex.I]

@[simp] theorem zz_xy (z : ℂ) : zz (xy z) = z := by
  rw [zz_eq, xy_eq]
  exact Complex.re_add_im z

@[simp] theorem xy_zz (y : PlaneCoord) : xy (zz y) = y := by
  rw [zz_eq, xy_eq]
  ext i
  fin_cases i <;> simp

@[simp] theorem xy_one : xy 1 = planeDir 0 := by
  ext i
  fin_cases i <;> simp [xy_eq, planeDir]

@[simp] theorem xy_I : xy Complex.I = planeDir 1 := by
  ext i
  fin_cases i <;> simp [xy_eq, planeDir]

variable {Γ : NodalCurve} {K : ConnectedComponents Γ.N}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι}

def atPiece (p : Piece ℂ K) (z : ℂ) : Γ.N := ((chartAt ℂ p).symm z).val

@[simp] theorem atPiece_center (p : Piece ℂ K) : atPiece p (chartAt ℂ p p) = p.val :=
  congrArg Subtype.val ((chartAt ℂ p).left_inv (mem_chart_source ℂ p))

theorem piece_limit (p : Piece ℂ K) :
    Tendsto (chartAt ℂ p).symm (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
  simpa only [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] using
    ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).tendsto

theorem piece_ambient (p : Piece ℂ K) :
    atPiece p =ᶠ[𝓝 (chartAt ℂ p p)] (chartAt ℂ p.val).symm := by
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
  exact extChartAt_piece_symm_val K p (y := z) (by
    simpa only [extChartAt, PartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      Set.preimage_id, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using hz)

theorem hol_in (hB : HolomorphicCharts Γ B) (p : Piece ℂ K)
    (a : A) (ha : p.val ∈ (B.S.chart a).source) :
    ContDiffAt ℂ ω (fun z => zz (B.S.chart a (atPiece p z))) (chartAt ℂ p p) := by
  have h := (contMDiffAt_iff.mp ((hB a).2.1.contMDiffAt ((hB a).1.mem_nhds ha))).2
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [piece_ambient p] with z hz
  rw [zz_eq, hz]
  rfl

theorem hol_out (hB : HolomorphicCharts Γ B) (x : Γ.N)
    (a : A) (ha : x ∈ (B.S.chart a).source) :
    ContDiffAt ℂ ω (fun w => chartAt ℂ x ((B.S.chart a).symm (xy w)))
      (zz (B.S.chart a x)) := by
  have hU : {w : ℂ | ![w.re,w.im] ∈ (B.S.chart a).target} ∈ 𝓝 (zz (B.S.chart a x)) := by
    simp_rw [← xy_eq]
    exact (xy.continuous.continuousAt.preimage_mem_nhds
      ((B.S.isOpen_target a).mem_nhds (by rw [xy_zz]; exact (B.S.chart a).map_source ha)))
  have h := (contMDiffAt_iff.mp ((hB a).2.2.contMDiffAt hU)).2
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  simp_rw [← xy_eq, xy_zz, (B.S.chart a).left_inv ha] at h
  exact h

theorem chart_in (hB : HolomorphicCharts Γ B) (p : Piece ℂ K)
    (a : A) (ha : p.val ∈ (B.S.chart a).source) :
    ContDiffAt ℝ 1 (fun z => B.S.chart a (atPiece p z)) (chartAt ℂ p p) := by
  have h := ((hol_in hB p a ha).restrict_scalars ℝ).of_le (show (1 : WithTop ℕ∞) ≤ ω by simp)
  simpa only [Function.comp_def, xy_zz] using xy.contDiff.contDiffAt.comp _ h

def inPiece (B : CompactNormalizedBundle Γ.N A ι) (p : Piece ℂ K) (a : A)
    (y : PlaneCoord) : Piece ℂ K :=
  (chartAt ℂ p).symm (chartAt ℂ p.val ((B.S.chart a).symm y))

theorem chart_out (hB : HolomorphicCharts Γ B) (x : Γ.N)
    (a : A) (ha : x ∈ (B.S.chart a).source) :
    ContDiffAt ℝ 1 (fun y => chartAt ℂ x ((B.S.chart a).symm y)) (B.S.chart a x) := by
  have h := ((hol_out hB x a ha).restrict_scalars ℝ).of_le (show (1 : WithTop ℕ∞) ≤ ω by simp)
  simpa only [Function.comp_def, xy_zz] using h.comp _ zz.contDiff.contDiffAt

theorem inPiece_limit (hB : HolomorphicCharts Γ B) (p : Piece ℂ K)
    (a : A) (ha : p.val ∈ (B.S.chart a).source) :
    Tendsto (inPiece B p a) (𝓝 (B.S.chart a p.val)) (𝓝 p) ∧
    ∀ᶠ y in 𝓝 (B.S.chart a p.val), (inPiece B p a y).val = (B.S.chart a).symm y := by
  have ht := (chart_out hB p.val a ha).continuousAt.tendsto
  rw [(B.S.chart a).left_inv ha] at ht
  refine ⟨(piece_limit p).comp ht, ?_⟩
  have hu : Tendsto (B.S.chart a).symm (𝓝 (B.S.chart a p.val)) (𝓝 p.val) := by
    have hv := ((hB a).2.2.continuousOn.continuousAt (x := zz (B.S.chart a p.val))
      (by simp_rw [← xy_eq]
          exact xy.continuous.continuousAt.preimage_mem_nhds
            ((B.S.isOpen_target a).mem_nhds (by rw [xy_zz]; exact (B.S.chart a).map_source ha))))
    simp_rw [← xy_eq] at hv
    simpa only [Function.comp_def, xy_zz, (B.S.chart a).left_inv ha] using
      (hv.comp zz.continuous.continuousAt).tendsto
  filter_upwards [ht.eventually (piece_ambient p), hu.eventually
    ((chartAt ℂ p.val).open_source.eventually_mem (mem_chart_source ℂ p.val))] with y hy hy'
  exact hy.trans ((chartAt ℂ p.val).left_inv hy')

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
