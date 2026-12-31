import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.AnnihilatorOverlap

/-!
# Global dual differential `annihilatorDual : DualSpace d` from local holomorphic densities

Assembles the local holomorphic densities `localHolDensity` on all `SplitPatch`es into a global
element `annihilatorDual : DualSpace d` satisfying `localDensity P (annihilatorDual ...) x =
localHolDensity ... P x` on every `SplitPatch`.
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

local instance (priority := high) instT2PlaneCoordGlobal : T2Space PlaneCoord := planeCoord_t2

section AnnihilatorGlobal

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A chosen `SplitPatch` centered at `q : Piece ℂ K`. -/
def patchAt (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (K : ConnectedComponents Γ.N) (q : Piece ℂ K) : SplitPatch B d τ :=
  (exists_splitPatch_at hHol hSplit q.val).choose

lemma patchAt_p_val (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (K : ConnectedComponents Γ.N) (q : Piece ℂ K) :
    (patchAt hHol hSplit K q).p.val = q.val :=
  (exists_splitPatch_at hHol hSplit q.val).choose_spec

lemma patchAt_K (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (K : ConnectedComponents Γ.N) (q : Piece ℂ K) :
    (patchAt hHol hSplit K q).K = K := by
  have h1 : ConnectedComponents.mk (patchAt hHol hSplit K q).p.val =
      (patchAt hHol hSplit K q).K := (patchAt hHol hSplit K q).p.2
  have h2 : ConnectedComponents.mk q.val = K := q.2
  rw [← h1, patchAt_p_val, h2]

/-- Global meromorphic 1-form coefficient function constructed from `localHolDensity`. -/
def annihilatorFun (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (K : ConnectedComponents Γ.N) (j : Fin n) (q : Piece ℂ K) : ℂ :=
  if d K j q = 0 then
    let Q := patchAt hHol hSplit K q
    localHolDensity hHol hKill hk RW RY D hD Λ hΛ Q Q.centerCoord j /
      deriv (fun w => Q.toCenter (planeToC.symm w)) (planeToC Q.centerCoord)
  else 0

/-- Helper: punctured-neighborhood limit of `localHolDensity_overlap` when the target patch `Q`
is centered at `P.toPiece y₁` with `y₁ ≠ P.centerCoord`. -/
private lemma localHolDensity_eq_annihilatorFun_same_K (hHol : HolomorphicCharts Γ B)
    (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (P : SplitPatch B d τ) {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P.coordOpen) (hne₁ : y₁ ≠ P.centerCoord)
    (j : Fin n) :
    localHolDensity hHol hKill hk RW RY D hD Λ hΛ P y₁ j =
      annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ P.K j (P.toPiece y₁) *
        chartFactor (Piece ℂ P.K) P.p (P.toCenter y₁) *
        (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
        deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y₁) := by
  set q : Piece ℂ P.K := P.toPiece y₁
  have hqU : q ∈ P.U := P.toPiece_mem_U hy₁
  have hqp : q ≠ P.p := P.toPiece_ne_center hy₁ hne₁
  have hdq : d P.K j q = 0 := P.div_zero_off q hqU hqp j
  set Q₀ := patchAt hHol hSplit P.K q
  have hQ₀K : Q₀.K = P.K := patchAt_K hHol hSplit P.K q
  have hQ₀val : Q₀.p.val = q.val := patchAt_p_val hHol hSplit P.K q
  have hQ₀_d : d Q₀.K j Q₀.p = 0 := by
    rcases Q₀ with ⟨K₂, p₂, a₂, U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
    dsimp only at hQ₀K hQ₀val ⊢
    subst hQ₀K
    have hp_eq : p₂ = q := Subtype.ext hQ₀val
    subst hp_eq
    exact hdq
  let a₁ := P.chartIdx
  let a₂ := Q₀.chartIdx
  let ch := B.S.change a₁ a₂
  have hy₁_ov : y₁ ∈ B.S.overlap a₁ a₂ := by
    refine ⟨P.coordOpen_sub_target hy₁, ?_⟩
    change (B.S.chart P.chartIdx).symm y₁ ∈ (B.S.chart a₂).source
    rw [← P.toPiece_val hy₁]
    change q.val ∈ (B.S.chart a₂).source
    rw [← hQ₀val]
    exact Q₀.U_sub_source Q₀.p Q₀.mem_U
  have hch_y₁ : ch y₁ = Q₀.centerCoord := by
    show B.S.chart a₂ ((B.S.chart a₁).symm y₁) = B.S.chart a₂ Q₀.p.val
    rw [← P.toPiece_val hy₁, hQ₀val]
  have hch_cont : ContinuousAt ch y₁ :=
    (B.smoothAtlas 0 a₁ a₂).continuousOn.continuousAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds hy₁_ov)
  let H₁ := localHolDensity hHol hKill hk RW RY D hD Λ hΛ P
  let H₂ := localHolDensity hHol hKill hk RW RY D hD Λ hΛ Q₀
  have hev_ov : ∀ᶠ x in 𝓝[≠] y₁,
      H₁ x j = H₂ (ch x) j * deriv (changeC B a₁ a₂) (planeToC x) *
        (P.toCenter x - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by
    have h1 := nhdsWithin_le_nhds (s := {y₁}ᶜ) ((P.isOpen_coordOpen hHol).mem_nhds hy₁)
    have h2 := nhdsWithin_le_nhds (s := {y₁}ᶜ) (isOpen_ne.mem_nhds hne₁)
    have h3 := nhdsWithin_le_nhds (s := {y₁}ᶜ) ((B.hasOpenOverlaps a₁ a₂).mem_nhds hy₁_ov)
    have h4 := nhdsWithin_le_nhds (s := {y₁}ᶜ) (hch_cont.eventually
      ((Q₀.isOpen_coordOpen hHol).mem_nhds (hch_y₁ ▸ Q₀.centerCoord_mem)))
    filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin] with x hx1 hxne1 hxo hx2 hxne
    have hch_ne : ch x ≠ Q₀.centerCoord := by
      intro hEq
      apply hxne
      have hb1 := (extChange_back B a₁ a₂ hxo).1
      have hb2 := (extChange_back B a₁ a₂ hy₁_ov).1
      rw [← hb1, ← hb2]
      exact congrArg (B.S.change a₂ a₁) (hEq.trans hch_y₁.symm)
    have hov := localHolDensity_overlap hHol hKill hk RW RY D hD Λ hΛ P Q₀ hx1 hxne1 hxo hx2 hch_ne j
    have hfac : overlapFactor P Q₀ x (ch x) j =
        (P.toCenter x - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by
      simp only [overlapFactor, hQ₀_d, zpow_zero, one_div, zpow_neg]
    rwa [hfac] at hov
  have hL_cont : ContinuousAt (fun x => H₁ x j) y₁ :=
    (localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ P j).continuousAt
      ((P.isOpen_coordOpen hHol).mem_nhds hy₁)
  have hR_cont : ContinuousAt (fun x => H₂ (ch x) j * deriv (changeC B a₁ a₂) (planeToC x) *
      (P.toCenter x - chartAt ℂ P.p P.p) ^ (-d P.K j P.p)) y₁ := by
    have hcH2 : ContinuousAt (fun x => H₂ (ch x) j) y₁ :=
      ((localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ Q₀ j).continuousAt
        ((Q₀.isOpen_coordOpen hHol).mem_nhds (hch_y₁ ▸ Q₀.centerCoord_mem))).comp hch_cont
    have hcD : ContinuousAt (fun x => deriv (changeC B a₁ a₂) (planeToC x)) y₁ := by
      have hfd := ((B.smoothAtlas 1 a₁ a₂).continuousOn_fderiv_of_isOpen
        (B.hasOpenOverlaps a₁ a₂) (by simp)).continuousAt
        ((B.hasOpenOverlaps a₁ a₂).mem_nhds hy₁_ov)
      have hc0 : ContinuousAt (fun x => planeToC (fderiv ℝ ch x (planeDir 0))) y₁ :=
        planeToC.continuous.continuousAt.comp
          (((ContinuousLinearMap.apply ℝ PlaneCoord (planeDir 0)).continuous.continuousAt).comp hfd)
      refine hc0.congr ?_
      filter_upwards [(B.hasOpenOverlaps a₁ a₂).mem_nhds hy₁_ov] with x hxo
      exact (deriv_changeC_eq B a₁ a₂ hxo).symm
    have hcP : ContinuousAt (fun x => (P.toCenter x - chartAt ℂ P.p P.p) ^ (-d P.K j P.p)) y₁ := by
      have hψc : ContinuousAt P.toCenter y₁ := by
        have h1 := (P.toCenter_differentiableAt_C hHol hy₁).continuousAt.comp planeToC.continuous.continuousAt
        exact h1.congr (Eventually.of_forall fun x => by simp only [Function.comp_apply, planeToC.symm_apply_apply])
      exact (hψc.sub continuousAt_const).zpow₀ _ (Or.inl (sub_ne_zero.mpr (P.toCenter_ne_center hy₁ hne₁)))
    exact (hcH2.mul hcD).mul hcP
  have hlim : H₁ y₁ j = H₂ Q₀.centerCoord j * deriv (changeC B a₁ a₂) (planeToC y₁) *
      (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by
    have h1 := tendsto_nhds_unique (hL_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_ov.mono fun _ h => h.symm))
    simpa only [hch_y₁] using h1
  -- Chain rule relating `deriv ψ_Q`, `deriv changeC`, `chartFactor`, and `deriv ψ_P`
  have hchain : deriv (fun w => Q₀.toCenter (planeToC.symm w)) (planeToC Q₀.centerCoord) *
      deriv (changeC B a₁ a₂) (planeToC y₁) =
      chartFactor (Piece ℂ P.K) P.p (P.toCenter y₁) *
        deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y₁) := by
    rcases Q₀ with ⟨K₂, p₂, a₂', U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
    dsimp only at hQ₀K hQ₀val hch_y₁ hy₁_ov ⊢
    subst hQ₀K
    have hp_eq : p₂ = q := Subtype.ext hQ₀val
    subst hp_eq
    let Q' : SplitPatch B d τ := ⟨P.K, q, a₂', U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
    let ψ₁ : ℂ → ℂ := fun w => P.toCenter (planeToC.symm w)
    let ψ₂ : ℂ → ℂ := fun w => Q'.toCenter (planeToC.symm w)
    let tr : ℂ → ℂ := fun z => chartAt ℂ q ((chartAt ℂ P.p).symm z)
    have hch_diff : DifferentiableAt ℂ (changeC B a₁ a₂') (planeToC y₁) :=
      (hasDerivAt_changeC B a₁ a₂' hy₁_ov).differentiableAt
    have hch_at : changeC B a₁ a₂' (planeToC y₁) = planeToC Q'.centerCoord := by
      simp only [changeC, planeToC.symm_apply_apply]; exact congrArg planeToC hch_y₁
    have hev_comp : (ψ₂ ∘ changeC B a₁ a₂') =ᶠ[𝓝 (planeToC y₁)] (tr ∘ ψ₁) := by
      have h1_ev := (P.isOpen_planeToC_coordOpen hHol).mem_nhds (mem_image_of_mem planeToC hy₁)
      have h2_ev := hch_diff.continuousAt.eventually
        ((Q'.isOpen_planeToC_coordOpen hHol).mem_nhds
          (by rw [hch_at]; exact mem_image_of_mem planeToC Q'.centerCoord_mem))
      have ho_ev : ∀ᶠ w in 𝓝 (planeToC y₁), planeToC.symm w ∈ B.S.overlap a₁ a₂' :=
        planeToC.symm.continuous.continuousAt.eventually
          ((B.hasOpenOverlaps a₁ a₂').mem_nhds
            (by simpa only [planeToC.symm_apply_apply] using hy₁_ov))
      filter_upwards [h1_ev, h2_ev, ho_ev] with w hw1 hw2 hwo
      rcases hw1 with ⟨x, hx, rfl⟩
      simp only [planeToC.symm_apply_apply] at hwo
      have hx2 : B.S.change a₁ a₂' x ∈ Q'.coordOpen := by
        rcases hw2 with ⟨x', hx', heq⟩
        have : x' = B.S.change a₁ a₂' x := by
          apply planeToC.injective; simpa only [changeC, planeToC.symm_apply_apply] using heq
        rwa [← this]
      simp only [Function.comp_apply, ψ₂, ψ₁, tr, changeC, planeToC.symm_apply_apply, SplitPatch.toCenter]
      rw [(chartAt ℂ P.p).left_inv (P.U_sub_chartAt (P.toPiece_mem_U hx))]
      congr 1; apply Subtype.ext
      rw [Q'.toPiece_val hx2, P.toPiece_val hx]
      exact (B.S.chart a₂').left_inv hwo.2
    have htr_diff : DifferentiableAt ℂ tr (ψ₁ (planeToC y₁)) := by
      have hψ1 : ψ₁ (planeToC y₁) = chartAt ℂ P.p q := by
        simp only [ψ₁, planeToC.symm_apply_apply, SplitPatch.toCenter, q]
      rw [hψ1]
      exact (chart_transition_analyticAt P.p q (P.U_sub_chartAt hqU) (mem_chart_source ℂ q)).differentiableAt
    have hL := deriv_comp (planeToC y₁) (hch_at ▸ Q'.toCenter_differentiableAt_C hHol Q'.centerCoord_mem) hch_diff
    have hR := deriv_comp (planeToC y₁) htr_diff (P.toCenter_differentiableAt_C hHol hy₁)
    rw [hch_at] at hL
    have hψ1 : ψ₁ (planeToC y₁) = P.toCenter y₁ := by simp only [ψ₁, planeToC.symm_apply_apply]
    rw [hψ1] at hR
    have hcf := chartFactor_change P.p q (P.U_sub_chartAt hqU) (mem_chart_source ℂ q)
    rw [chartFactor_self, mul_one] at hcf
    change deriv ψ₂ (planeToC Q'.centerCoord) * deriv (changeC B a₁ a₂') (planeToC y₁) =
      chartFactor (Piece ℂ P.K) P.p (chartAt ℂ P.p q) * deriv ψ₁ (planeToC y₁)
    rw [hcf, ← hL]
    change deriv (ψ₂ ∘ changeC B a₁ a₂') (planeToC y₁) = deriv tr (P.toCenter y₁) * deriv ψ₁ (planeToC y₁)
    rw [← hR, hev_comp.deriv_eq]
  have hdQ_ne : deriv (fun w => Q₀.toCenter (planeToC.symm w)) (planeToC Q₀.centerCoord) ≠ 0 :=
    Q₀.toCenter_deriv_ne_zero hHol Q₀.centerCoord_mem
  change H₁ y₁ j = _
  rw [hlim]
  simp only [annihilatorFun, if_pos hdq]
  have halg : H₂ Q₀.centerCoord j / deriv (fun w => Q₀.toCenter (planeToC.symm w)) (planeToC Q₀.centerCoord) *
      chartFactor (Piece ℂ P.K) P.p (P.toCenter y₁) *
      (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
      deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y₁) =
      H₂ Q₀.centerCoord j * deriv (changeC B a₁ a₂) (planeToC y₁) *
      (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hdQ_ne]
    calc H₂ Q₀.centerCoord j * chartFactor (Piece ℂ P.K) P.p (P.toCenter y₁) *
            (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) *
            deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y₁)
        = H₂ Q₀.centerCoord j * (chartFactor (Piece ℂ P.K) P.p (P.toCenter y₁) *
            deriv (fun w => P.toCenter (planeToC.symm w)) (planeToC y₁)) *
            (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by ring
      _ = H₂ Q₀.centerCoord j * (deriv (fun w => Q₀.toCenter (planeToC.symm w)) (planeToC Q₀.centerCoord) *
            deriv (changeC B a₁ a₂) (planeToC y₁)) *
            (P.toCenter y₁ - chartAt ℂ P.p P.p) ^ (-d P.K j P.p) := by rw [← hchain]
      _ = _ := by ring
  exact halg.symm

/-- `annihilatorFun` satisfies `HasOrderBound (Piece ℂ K) 1 (-d K j) _ p` at every `p`. -/
lemma annihilatorFun_hasOrderBound (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (K : ConnectedComponents Γ.N) (j : Fin n) (p : Piece ℂ K) :
    HasOrderBound (Piece ℂ K) 1 (fun q => -d K j q)
      (annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ K j) p := by
  set Q₀ := patchAt hHol hSplit K p with hQ₀
  have hQ₀K : Q₀.K = K := patchAt_K hHol hSplit K p
  have hQ₀val : Q₀.p.val = p.val := patchAt_p_val hHol hSplit K p
  rcases Q₀ with ⟨K₂, p₂, a₂, U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
  dsimp only at hQ₀K hQ₀val
  subst hQ₀K
  have hp_eq : p₂ = p := Subtype.ext hQ₀val
  subst hp_eq
  let P : SplitPatch B d τ := ⟨K₂, p₂, a₂, U₂, h1, h2, h3, h4, h5, e₂, h6, h7, h8, h9⟩
  have hP_eq : patchAt hHol hSplit K₂ p₂ = P := hQ₀.symm
  let ψ : ℂ → ℂ := fun w => P.toCenter (planeToC.symm w)
  let φ : ℂ → ℂ := fun z => planeToC (B.S.chart P.chartIdx ((chartAt ℂ P.p).symm z).val)
  let H : ℂ → ℂ := fun w => localHolDensity hHol hKill hk RW RY D hD Λ hΛ P (planeToC.symm w) j
  let h : ℂ → ℂ := fun z => H (φ z) / deriv ψ (φ z)
  have hφ_center : φ (chartAt ℂ P.p P.p) = planeToC P.centerCoord := by
    simp only [φ, (chartAt ℂ P.p).left_inv (mem_chart_source ℂ P.p), SplitPatch.centerCoord]
  have hφ_an : AnalyticAt ℂ φ (chartAt ℂ P.p P.p) := by
    have hinv : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ P.p).symm (chartAt ℂ P.p P.p) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := P.p)).contMDiffAt
        ((chartAt ℂ P.p).open_target.mem_nhds (mem_chart_target ℂ P.p))
    have hval_src : ((chartAt ℂ P.p).symm (chartAt ℂ P.p P.p)).val ∈ (B.S.chart P.chartIdx).source := by
      rw [(chartAt ℂ P.p).left_inv (mem_chart_source ℂ P.p)]
      exact P.U_sub_source P.p P.mem_U
    have hch : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : Γ.N => planeToC (B.S.chart P.chartIdx z))
        ((chartAt ℂ P.p).symm (chartAt ℂ P.p P.p)).val := by
      have h1' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : Γ.N => planeToC (B.S.chart P.chartIdx z)) (B.S.chart P.chartIdx).source :=
        (hHol P.chartIdx).2.1.congr fun z _ => (chartToC_eq_planeToC P.chartIdx z).symm
      exact h1'.contMDiffAt ((hHol P.chartIdx).1.mem_nhds hval_src)
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ (chartAt ℂ P.p P.p) :=
      (hch.comp _ contMDiff_subtype_val.contMDiffAt).comp _ hinv
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).analyticAt
  have hH_an : AnalyticAt ℂ H (planeToC P.centerCoord) := by
    have hd : DifferentiableOn ℂ H (planeToC '' P.coordOpen) := by
      rintro w ⟨x, hx, rfl⟩
      exact (localHolDensity_differentiableAt hHol hKill hk RW RY D hD Λ hΛ P j hx).differentiableWithinAt
    exact hd.analyticAt ((P.isOpen_planeToC_coordOpen hHol).mem_nhds
      (mem_image_of_mem planeToC P.centerCoord_mem))
  have hdψ_an : AnalyticAt ℂ (deriv ψ) (planeToC P.centerCoord) := by
    have hcd : ContDiffOn ℂ ω (deriv ψ) (planeToC '' P.coordOpen) :=
      (P.toCenter_contDiffOn_C hHol).deriv_of_isOpen (P.isOpen_planeToC_coordOpen hHol) le_rfl
    exact (hcd.contDiffAt ((P.isOpen_planeToC_coordOpen hHol).mem_nhds
      (mem_image_of_mem planeToC P.centerCoord_mem))).analyticAt
  refine ⟨h, (hφ_center ▸ hH_an).comp hφ_an |>.div ((hφ_center ▸ hdψ_an).comp hφ_an)
    (by rw [hφ_center]; exact P.toCenter_deriv_ne_zero hHol P.centerCoord_mem), ?_⟩
  filter_upwards [eventually_chart_symm_mem P.p (mem_chart_source ℂ P.p) P.isOpen_U P.mem_U] with z hz
  by_cases hz_eq : z = chartAt ℂ P.p P.p
  · subst hz_eq
    rw [(chartAt ℂ P.p).left_inv (mem_chart_source ℂ P.p), chartFactor_self, one_pow, mul_one,
      sub_self, neg_neg]
    have hPp : P.p = p₂ := rfl
    by_cases hdp : d K₂ j p₂ = 0
    · rw [hPp] at hφ_center
      simp only [h, hφ_center, H, planeToC.symm_apply_apply, hPp, hdp, zpow_zero, one_mul,
        annihilatorFun, ite_true, hP_eq]
      rfl
    · simp only [hPp, annihilatorFun, if_neg hdp, zero_zpow _ hdp, zero_mul]
  · set q' : Piece ℂ P.K := (chartAt ℂ P.p).symm z
    set y₁ : PlaneCoord := B.S.chart P.chartIdx q'.val
    have hy₁ : y₁ ∈ P.coordOpen := ⟨q'.val, ⟨q', hz.2, rfl⟩, rfl⟩
    have htoPiece : P.toPiece y₁ = q' := by
      apply Subtype.ext
      rw [P.toPiece_val hy₁]
      exact (B.S.chart P.chartIdx).left_inv (P.U_sub_source q' hz.2)
    have htoCenter : P.toCenter y₁ = z := by
      simp only [SplitPatch.toCenter, htoPiece, q']
      exact (chartAt ℂ P.p).right_inv hz.1
    have hne₁ : y₁ ≠ P.centerCoord := by
      intro hEq
      apply hz_eq
      rw [← htoCenter, hEq, P.toCenter_center]
    have hloc := localHolDensity_eq_annihilatorFun_same_K hHol hSplit hKill hk RW RY D hD Λ hΛ
      P hy₁ hne₁ j
    have hφz : φ z = planeToC y₁ := rfl
    have hdψ_ne : deriv ψ (planeToC y₁) ≠ 0 := P.toCenter_deriv_ne_zero hHol hy₁
    have hsub_ne : z - chartAt ℂ P.p P.p ≠ 0 := sub_ne_zero.mpr hz_eq
    rw [htoPiece, htoCenter] at hloc
    rw [pow_one, neg_neg]
    change annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ P.K j q' *
        chartFactor (Piece ℂ P.K) P.p z =
      (z - chartAt ℂ P.p P.p) ^ d P.K j P.p * (H (φ z) / deriv ψ (φ z))
    rw [hφz]
    have hHz : H (planeToC y₁) = localHolDensity hHol hKill hk RW RY D hD Λ hΛ P y₁ j := by
      simp only [H, planeToC.symm_apply_apply]
    rw [hHz, hloc]
    rw [mul_div_cancel_right₀ _ hdψ_ne]
    calc annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ P.K j q' *
            chartFactor (Piece ℂ P.K) P.p z
        = annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ P.K j q' *
            chartFactor (Piece ℂ P.K) P.p z *
            ((z - chartAt ℂ P.p P.p) ^ d P.K j P.p * (z - chartAt ℂ P.p P.p) ^ (-d P.K j P.p)) := by
          rw [← zpow_add₀ hsub_ne, add_neg_cancel, zpow_zero, mul_one]
      _ = _ := by ring

/-- The global dual element `annihilatorDual : DualSpace d` representing an annihilator `Λ`. -/
def annihilatorDual (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0) : DualSpace d :=
  fun K j => ⟨annihilatorFun hHol hSplit hKill hk RW RY D hD Λ hΛ K j,
    annihilatorFun_hasOrderBound hHol hSplit hKill hk RW RY D hD Λ hΛ K j⟩

/-- On every `SplitPatch` `P`, `localDensity P (annihilatorDual ...)` agrees with `localHolDensity`. -/
lemma localDensity_annihilatorDual (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (P : SplitPatch B d τ) {x : PlaneCoord} (hx : x ∈ P.coordOpen) :
    localDensity P (annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ) x =
      localHolDensity hHol hKill hk RW RY D hD Λ hΛ P x := by
  ext j
  by_cases hne : x = P.centerCoord
  · subst hne
    have hL : ContinuousAt (fun y => localDensity P
        (annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ) y j) P.centerCoord :=
      ((contDiffOn_pi.1 (localDensity_contDiffOn hHol P _) j).continuousOn.continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem))
    have hR : ContinuousAt (fun y => localHolDensity hHol hKill hk RW RY D hD Λ hΛ P y j)
        P.centerCoord :=
      (localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ P j).continuousAt
        ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem)
    have hev : (fun y => localDensity P (annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ) y j)
        =ᶠ[𝓝[≠] P.centerCoord] fun y => localHolDensity hHol hKill hk RW RY D hD Λ hΛ P y j := by
      filter_upwards [nhdsWithin_le_nhds ((P.isOpen_coordOpen hHol).mem_nhds P.centerCoord_mem),
        self_mem_nhdsWithin] with y hy hyne
      rw [localDensity_eq_off_center P _ hyne j]
      exact (localHolDensity_eq_annihilatorFun_same_K hHol hSplit hKill hk RW RY D hD Λ hΛ
        P hy hyne j).symm
    exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · rw [localDensity_eq_off_center P _ hne j]
    exact (localHolDensity_eq_annihilatorFun_same_K hHol hSplit hKill hk RW RY D hD Λ hΛ
      P hx hne j).symm

end AnnihilatorGlobal

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
