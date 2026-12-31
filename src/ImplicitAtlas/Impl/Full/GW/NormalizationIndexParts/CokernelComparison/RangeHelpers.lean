import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PairingLocal

/-!
# Helper lemmas for vanishing of the global pairing on `range D`

Proves the holomorphic chain rule for `dbarScalar`, `ℂ`-linearity of `B.T.trans` in `coordFrame`,
the `B.T.trans` overlap pairing identity with complex scalar weights, `sum_adjointTest_eq_formalAdjoint`,
and `formalAdjoint_pairingWeight`.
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

section RangeHelpers

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- Holomorphic chain rule for `dbarScalar`:
`∂̄(f ∘ ch)(x) = conj((changeC)'(x)) * (∂̄f)(ch x)`. -/
lemma dbarScalar_comp_change (a₁ a₂ : A) {x : PlaneCoord} (ho : x ∈ B.S.overlap a₁ a₂)
    {f : PlaneCoord → ℂ} (hf : DifferentiableAt ℝ f (B.S.change a₁ a₂ x)) :
    dbarScalar (fun z => f (B.S.change a₁ a₂ z)) x =
      starRingEnd ℂ (deriv (changeC B a₁ a₂) (planeToC x)) *
        dbarScalar f (B.S.change a₁ a₂ x) := by
  let ch := B.S.change a₁ a₂
  let c : ℂ := deriv (changeC B a₁ a₂) (planeToC x)
  have hch_d : DifferentiableAt ℝ ch x :=
    ((B.smoothAtlas 1 a₁ a₂).contDiffAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds ho)).differentiableAt le_rfl
  have hcomp : fderiv ℝ (fun z => f (ch z)) x = (fderiv ℝ f (ch x)).comp (fderiv ℝ ch x) :=
    (hf.hasFDerivAt.comp x hch_d.hasFDerivAt).fderiv
  have hc : c = planeToC (fderiv ℝ (B.S.change a₁ a₂) x (planeDir 0)) :=
    deriv_changeC_eq B a₁ a₂ ho
  have h0 : fderiv ℝ ch x (planeDir 0) = c.re • planeDir 0 + c.im • planeDir 1 := by
    apply planeToC.injective
    change planeToC (fderiv ℝ (B.S.change a₁ a₂) x (planeDir 0)) = _
    rw [← hc, map_add, _root_.map_smul, _root_.map_smul]
    apply Complex.ext <;> simp [planeToC_apply, planeDir, Complex.real_smul]
  have h1 : fderiv ℝ ch x (planeDir 1) = (-c.im) • planeDir 0 + c.re • planeDir 1 := by
    apply planeToC.injective
    change planeToC (fderiv ℝ (B.S.change a₁ a₂) x (planeDir 1)) = _
    rw [planeToC_fderiv_change B a₁ a₂ ho (planeDir 1), ← hc, map_add, _root_.map_smul,
      _root_.map_smul]
    apply Complex.ext <;> simp [planeToC_apply, planeDir, Complex.real_smul]
  unfold dbarScalar
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h0, h1,
    map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
  simp only [Complex.real_smul]
  have hconj : starRingEnd ℂ c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [c]
  rw [hconj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `B.T.trans` is `ℂ`-linear with respect to `coordFrame` on overlaps. -/
lemma trans_T_coordFrame_smul (P₁ P₂ : SplitPatch B d τ)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen) (c : ℂ) (u : Fin n → ℂ) :
    B.T.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ P₁.coordFrame y₁ (c • u) =
      P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁)
        (c • (P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁)).symm
          (B.T.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ P₁.coordFrame y₁ u)) := by
  let a₁ := P₁.chartIdx
  let a₂ := P₂.chartIdx
  let y₂ := B.S.change a₁ a₂ y₁
  let M := B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁)
  have hI : M *ᵥ P₁.coordFrame y₁ (Complex.I • u) =
      P₂.coordFrame y₂ (Complex.I • (P₂.coordFrame y₂).symm (M *ᵥ P₁.coordFrame y₁ u)) := by
    rw [P₁.coordFrame_complex hy₁ u, P₂.coordFrame_complex hy₂, LinearEquiv.apply_symm_apply]
    have hJe := B.J.commute a₁ a₂ y₁ ho
    have hmul := congrArg (fun N => N *ᵥ P₁.coordFrame y₁ u) hJe
    simpa only [Matrix.mulVec_mulVec] using hmul
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hcu : c • u = c.re • u + c.im • (Complex.I • u) := by
    ext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [hc]
    ring
  have hcv : c • (P₂.coordFrame y₂).symm (M *ᵥ P₁.coordFrame y₁ u) =
      c.re • (P₂.coordFrame y₂).symm (M *ᵥ P₁.coordFrame y₁ u) +
      c.im • (Complex.I • (P₂.coordFrame y₂).symm (M *ᵥ P₁.coordFrame y₁ u)) := by
    ext j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [hc]
    ring
  change M *ᵥ P₁.coordFrame y₁ (c • u) = P₂.coordFrame y₂ (c • (P₂.coordFrame y₂).symm (M *ᵥ P₁.coordFrame y₁ u))
  rw [hcu, hcv, map_add, LinearEquiv.map_smul (P₁.coordFrame y₁) c.re,
    LinearEquiv.map_smul (P₁.coordFrame y₁) c.im, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, map_add,
    LinearEquiv.map_smul (P₂.coordFrame y₂) c.re, LinearEquiv.map_smul (P₂.coordFrame y₂) c.im,
    LinearEquiv.apply_symm_apply, hI]

/-- Complex-scalar-weighted overlap pairing invariance with `B.T.trans`. -/
lemma dualFrame_pairing_overlap_T_smul (hHol : HolomorphicCharts Γ B)
    (P₁ P₂ : SplitPatch B d τ) (g : DualSpace d)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen) (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen) (η : ι → ℝ) (c : ℂ) :
    |(fderiv ℝ (B.S.change P₁.chartIdx P₂.chartIdx) y₁).det| *
        ∑ i : ι, (B.T.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η) i *
          dualFrame (P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁))
            (fun l => c * localDensity P₂ g (B.S.change P₁.chartIdx P₂.chartIdx y₁) l) i =
      ∑ i : ι, η i * dualFrame (P₁.coordFrame y₁)
        (fun l => (starRingEnd ℂ (deriv (changeC B P₁.chartIdx P₂.chartIdx) (planeToC y₁)) * c) *
          localDensity P₁ g y₁ l) i := by
  let a₁ := P₁.chartIdx
  let a₂ := P₂.chartIdx
  let y₂ := B.S.change a₁ a₂ y₁
  let dC : ℂ := deriv (changeC B a₁ a₂) (planeToC y₁)
  let w : ℂ := starRingEnd ℂ dC * c
  let η' : ι → ℝ := P₁.coordFrame y₁ (w • (P₁.coordFrame y₁).symm η)
  have hdC_ne : dC ≠ 0 := by
    have hdet : |(fderiv ℝ (B.S.change a₁ a₂) y₁).det| = ‖dC‖ ^ 2 := abs_det_fderiv_change B a₁ a₂ ho
    intro h0
    have hdet0 : (fderiv ℝ (B.S.change a₁ a₂) y₁).det = 0 := by
      have : |(fderiv ℝ (B.S.change a₁ a₂) y₁).det| = 0 := by rw [hdet, h0]; simp
      exact abs_eq_zero.1 this
    obtain ⟨hback, hch_ov, _⟩ := extChange_back B a₁ a₂ ho
    have hd1 : DifferentiableAt ℝ (B.S.change a₁ a₂) y₁ :=
      ((B.smoothAtlas 1 a₁ a₂).contDiffAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds ho)).differentiableAt le_rfl
    have hd2 : DifferentiableAt ℝ (B.S.change a₂ a₁) y₂ :=
      ((B.smoothAtlas 1 a₂ a₁).contDiffAt ((B.hasOpenOverlaps a₂ a₁).mem_nhds hch_ov)).differentiableAt le_rfl
    have hev : (B.S.change a₂ a₁ ∘ B.S.change a₁ a₂) =ᶠ[𝓝 y₁] id := by
      filter_upwards [(B.hasOpenOverlaps a₁ a₂).mem_nhds ho] with x hx
      exact (extChange_back B a₁ a₂ hx).1
    have hcomp := (hd2.hasFDerivAt.comp y₁ hd1.hasFDerivAt).fderiv
    have hid : fderiv ℝ (B.S.change a₂ a₁ ∘ B.S.change a₁ a₂) y₁ =
        ContinuousLinearMap.id ℝ PlaneCoord := by
      rw [hev.fderiv_eq, fderiv_id]
    have hdet_id : ((fderiv ℝ (B.S.change a₂ a₁) y₂).comp (fderiv ℝ (B.S.change a₁ a₂) y₁)).det = 1 := by
      rw [← hcomp, hid, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_comp, LinearMap.det_comp] at hdet_id
    change (fderiv ℝ (B.S.change a₂ a₁) y₂).det * (fderiv ℝ (B.S.change a₁ a₂) y₁).det = 1 at hdet_id
    rw [hdet0, mul_zero] at hdet_id
    exact zero_ne_one hdet_id
  have hF_smul : (P₂.coordFrame y₂).symm (B.F.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η') =
      w • (P₂.coordFrame y₂).symm (B.F.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η) := by
    have h1 := zeroOne_frame_apply P₂ a₁ ho hy₂ η'
    have h2 := zeroOne_frame_apply P₂ a₁ ho hy₂ η
    have hT := trans_T_coordFrame_smul P₁ P₂ hy₁ ho hy₂ w ((P₁.coordFrame y₁).symm η)
    rw [LinearEquiv.apply_symm_apply] at hT
    have hT' : (P₂.coordFrame y₂).symm (B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η') =
        w • (P₂.coordFrame y₂).symm (B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η) := by
      change (P₂.coordFrame y₂).symm (B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ
        P₁.coordFrame y₁ (w • (P₁.coordFrame y₁).symm η)) = _
      rw [hT, LinearEquiv.symm_apply_apply]
    rw [← h1, ← h2] at hT'
    have hconj_ne : starRingEnd ℂ dC ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hdC_ne
    ext l
    have hl := congrFun hT' l
    simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
    exact mul_left_cancel₀ hconj_ne (by linear_combination hl)
  have hov := dualFrame_pairing_overlap hHol P₁ P₂ g hy₁ ho hy₂ η'
  have hLHS : ∑ i : ι, (B.F.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η') i *
      dualFrame (P₂.coordFrame y₂) (localDensity P₂ g y₂) i =
      ∑ i : ι, (B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η) i *
        dualFrame (P₂.coordFrame y₂) (fun l => c * localDensity P₂ g y₂ l) i := by
    rw [← LinearEquiv.apply_symm_apply (P₂.coordFrame y₂) (B.F.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η'),
      ← LinearEquiv.apply_symm_apply (P₂.coordFrame y₂) (B.T.trans a₁ a₂ ((B.S.chart a₁).symm y₁) *ᵥ η),
      sum_mul_dualFrame, sum_mul_dualFrame, hF_smul, ← zeroOne_frame_apply P₂ a₁ ho hy₂ η]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, w]; ring
  have hRHS : ∑ i : ι, η' i * dualFrame (P₁.coordFrame y₁) (localDensity P₁ g y₁) i =
      ∑ i : ι, η i * dualFrame (P₁.coordFrame y₁) (fun l => w * localDensity P₁ g y₁ l) i := by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply (P₁.coordFrame y₁) η]
    rw [sum_mul_dualFrame, sum_mul_dualFrame]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [← hLHS, ← hRHS]
  exact hov

lemma sum_adjointTest_eq_formalAdjoint (D : ChartFirstOrder ι) {y : PlaneCoord}
    (hA : ∀ (d : Fin 2) (i j : ι), DifferentiableAt ℝ (fun x => D.A x d i j) y)
    {ψ : PlaneCoord → ι → ℝ} (hψ : ∀ i : ι, DifferentiableAt ℝ (fun x => ψ x i) y) (a : ι) :
    ∑ b : ι, D.adjointTest b (fun x => ψ x b) y a = D.formalAdjoint ψ y a := by
  simp only [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hterm : ∀ b : ι, (fun x => ∑ c : ι, D.A x d c a * (if c = b then ψ x b else 0)) =
        fun x => D.A x d b a * ψ x b := fun b => by
      funext x; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfd_sum := (HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) =>
      ((hA d b a).mul (hψ b)).hasFDerivAt).fderiv
    rw [hfd_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hterm b]

lemma formalAdjoint_pairingWeight (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ) (g : DualSpace d) (j : C.t) {y : PlaneCoord} :
    (B.localOperator (C.a j)).formalAdjoint (pairingWeight C g j) y =
      if y ∈ (C.P j).coordOpen then
        - dualFrame ((C.P j).coordFrame y)
            (fun l => dbarScalar (fun z => (C.χ_ext j z : ℂ)) y * localDensity (C.P j) g y l)
      else 0 := by
  let P := C.P j
  let aj := C.a j
  by_cases hyP : y ∈ P.coordOpen
  · rw [if_pos hyP]
    have hopen := P.isOpen_coordOpen hHol
    have hnhds : P.coordOpen ∈ 𝓝 y := hopen.mem_nhds hyP
    let E' : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) :=
      fun x => if x ∈ P.coordOpen then P.coordFrame x else P.coordFrame y
    let J' : PlaneCoord → Matrix ι ι ℝ :=
      fun x => if x ∈ P.coordOpen then B.J.J aj x else B.J.J aj y
    let D' : ChartFirstOrder ι :=
      { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else J' x)
        B := (B.localOperator aj).B }
    let w : PlaneCoord → Fin n → ℂ := fun x l => (C.χ_ext j x : ℂ) * localDensity P g x l
    have hA_ev : ∀ d : Fin 2, (fun x => (B.localOperator aj).A x d) =ᶠ[𝓝 y] fun x => D'.A x d := by
      intro d
      filter_upwards [hnhds] with x hx
      show (1 / 2 : ℝ) • (if d = 0 then (1 : Matrix ι ι ℝ) else B.J.J aj x) =
        (1 / 2 : ℝ) • (if d = 0 then 1 else if x ∈ P.coordOpen then B.J.J aj x else B.J.J aj y)
      simp only [if_pos hx]
    have hψ_ev : pairingWeight C g j =ᶠ[𝓝 y] fun x => dualFrame (E' x) (w x) := by
      filter_upwards [hnhds] with x hx
      rw [pairingWeight_eq_of_mem C g j hx]
      have hsm : w x = C.χ_ext j x • localDensity P g x := by
        ext l; simp only [w, Pi.smul_apply, Complex.real_smul]
      simp only [E', if_pos hx, hsm, _root_.map_smul]; rfl
    have hfa_eq : (B.localOperator aj).formalAdjoint (pairingWeight C g j) y =
        D'.formalAdjoint (fun x => dualFrame (E' x) (w x)) y := by
      ext a
      simp only [ChartFirstOrder.formalAdjoint, hψ_ev.self_of_nhds, D']
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      have hev_d : (fun x => ∑ b : ι, (B.localOperator aj).A x d b a * pairingWeight C g j x b) =ᶠ[𝓝 y]
          fun x => ∑ b : ι, D'.A x d b a * dualFrame (E' x) (w x) b := by
        filter_upwards [hA_ev d, hψ_ev] with x hAx hψx
        simp only [hAx, hψx]
      rw [hev_d.fderiv_eq]
    have hJ' : ∀ x v, E' x (Complex.I • v) = (J' x).mulVec (E' x v) := by
      intro x v
      simp only [E', J']
      split_ifs with hx
      · exact P.coordFrame_complex hx v
      · exact P.coordFrame_complex hyP v
    have hE_diff : ∀ v, DifferentiableAt ℝ (fun x => E' x v) y := by
      intro v
      have h1 : DifferentiableAt ℝ (fun x => P.coordFrame x v) y :=
        ((P.coordFrame_contDiffOn hHol v).contDiffAt hnhds).differentiableAt (by simp)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      simp only [E', if_pos hx]
    have hJ_diff : ∀ i k, DifferentiableAt ℝ (fun x => J' x i k) y := by
      intro i k
      have h1 : DifferentiableAt ℝ (fun x => B.J.J aj x i k) y :=
        (((contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth 1 aj) i) k).mono
          P.coordOpen_sub_target).contDiffAt hnhds).differentiableAt le_rfl
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      simp only [J', if_pos hx]
    have hDual_diff : ∀ i, DifferentiableAt ℝ (fun x => dualFrame (E' x) (w x) i) y := by
      intro i
      have h1 : DifferentiableAt ℝ (fun x => pairingWeight C g j x i) y :=
        ((contDiff_pi.1 (pairingWeight_contDiff hHol C g j)) i).contDiffAt.differentiableAt (by simp)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hψ_ev] with x hx
      exact (congrFun hx i).symm
    have hχ_diff : DifferentiableAt ℝ (fun x => (C.χ_ext j x : ℂ)) y :=
      Complex.ofRealCLM.differentiableAt.comp y
        ((C.χ_ext_contDiff j).contDiffAt.differentiableAt (by simp))
    have hloc_diff : DifferentiableAt ℝ (localDensity P g) y :=
      ((localDensity_contDiffOn hHol P g).contDiffAt hnhds).differentiableAt (by simp)
    have hw_diff : DifferentiableAt ℝ w y := by
      refine differentiableAt_pi.2 fun l => ?_
      exact hχ_diff.mul (differentiableAt_pi.1 hloc_diff l)
    have hKill' : ∀ v : Fin n → ℂ, D'.applySmooth (fun x => E' x v) y = 0 := by
      intro v
      have hev_v : (fun x => E' x v) =ᶠ[𝓝 y] fun x => P.coordFrame x v := by
        filter_upwards [hnhds] with x hx; simp only [E', if_pos hx]
      have hEq : D'.applySmooth (fun x => E' x v) y =
          (B.localOperator aj).applySmooth (fun x => P.coordFrame x v) y := by
        simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, D', hev_v.self_of_nhds,
          hev_v.fderiv_eq]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        have hA0 := (hA_ev d).self_of_nhds
        dsimp only at hA0
        show D'.A y d *ᵥ _ = _
        rw [← hA0]
      rw [hEq]
      exact hKill P y hyP v
    have hfa := formalAdjoint_in_frame J' (B.localOperator aj).B E' hJ' hE_diff hJ_diff
      hDual_diff hw_diff hKill'
    rw [hfa_eq, hfa]
    have hE'y : E' y = P.coordFrame y := if_pos hyP
    rw [hE'y]
    congr 2
    ext l
    unfold dbarVec
    have hd0 : dbarScalar (fun x => localDensity P g x l) y = 0 :=
      congrFun (localDensity_dbar hHol P g hyP) l
    rw [dbarScalar_mul hχ_diff (differentiableAt_pi.1 hloc_diff l), hd0, mul_zero, add_zero]
  · rw [if_neg hyP]
    have hy2 : y ∉ closedBall (C.c j) (2 * C.r j) := fun hm =>
      hyP ((C.hsub j) ((closedBall_subset_closedBall (by linarith [C.hr j])) hm))
    have hev0 : pairingWeight C g j =ᶠ[𝓝 y] fun _ => 0 := by
      have hcl : IsClosed (closedBall (C.c j) (2 * C.r j)) := isClosed_ball
      filter_upwards [hcl.isOpen_compl.mem_nhds hy2] with x hx
      exact pairingWeight_supp C g j hx
    ext a
    simp only [ChartFirstOrder.formalAdjoint, hev0.self_of_nhds, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hev_d : (fun x => ∑ b : ι, (B.localOperator aj).A x d b a * pairingWeight C g j x b) =ᶠ[𝓝 y]
        fun _ => 0 := by
      filter_upwards [hev0] with x hx; simp [hx]
    rw [hev_d.fderiv_eq, fderiv_const_apply]; rfl

end RangeHelpers

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
