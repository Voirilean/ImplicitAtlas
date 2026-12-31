import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.LocalTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Compat.Basic

/-!
# Gluing the local `(0,1)`-endomorphism tensor `splitZ`

Proves independence of `localZ` across overlapping `SplitFrames` neighborhoods via holomorphic
gauge invariance and continuity across the isolated punctures, defines the global tensor `splitZ`,
proves its smoothness, and proves its transformation law `Z_b · T_{ab} = F_{ab} · Z_a`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open Topology Filter Set Complex Matrix
open scoped Manifold ContDiff

section Gluing

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Γ.N A ι)

/-- Two continuous functions on an open set `W ⊆ PlaneCoord` that agree off `{y₁, y₂}` agree
everywhere on `W`. -/
private theorem eqOn_of_eqOn_diff_pair {E : Type*} [TopologicalSpace E] [T2Space E]
    {W : Set PlaneCoord} (hW : IsOpen W) (y₁ y₂ : PlaneCoord) {f g : PlaneCoord → E}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (heq : ∀ z ∈ W, z ≠ y₁ → z ≠ y₂ → f z = g z) :
    ∀ y ∈ W, f y = g y := by
  intro y hy
  obtain ⟨r, hrpos, hrW⟩ := Metric.isOpen_iff.mp hW y hy
  let seq : ℕ → PlaneCoord := fun k => y + (r / ((k + 2 : ℕ) : ℝ)) • planeDir 0
  have hnorm_e0 : ‖planeDir 0‖ = 1 := by simp [planeDir]
  have hmem : ∀ k, seq k ∈ W := fun k => by
    apply hrW
    rw [Metric.mem_ball, dist_eq_norm]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hsub : seq k - y = (r / ((k + 2 : ℕ) : ℝ)) • planeDir 0 := by simp [seq]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
    exact div_lt_self hrpos (by exact_mod_cast (show 1 < k + 2 by omega))
  have hinj : Function.Injective seq := by
    intro k₁ k₂ h
    have h0 := congrFun h 0
    simp only [seq, PiLp.add_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, add_right_inj] at h0
    have hpos1 : ((k₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : ((k₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrne : r ≠ 0 := ne_of_gt hrpos
    field_simp at h0
    rcases h0 with h0 | h0
    · exact h0.symm
    · exact absurd h0 hrne
  have hev_ne : ∀ᶠ k in atTop, seq k ≠ y₁ ∧ seq k ≠ y₂ := by
    have hne : ∀ c : PlaneCoord, ∀ᶠ k in atTop, seq k ≠ c := fun c => by
      by_cases h : ∃ k₀, seq k₀ = c
      · rcases h with ⟨k₀, rfl⟩
        exact Filter.eventually_atTop.mpr ⟨k₀ + 1, fun k hk heq' => by
          have := hinj heq'; omega⟩
      · exact Filter.Eventually.of_forall fun k hk => h ⟨k, hk⟩
    exact (hne y₁).and (hne y₂)
  have htend_seq : Tendsto seq atTop (𝓝[W] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall hmem)
    have hdiv : Tendsto (fun k : ℕ => r / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have := (tendsto_const_nhds (x := y)).add (hdiv.smul (tendsto_const_nhds (x := planeDir 0)))
    simpa [seq] using this
  have htf : Tendsto (fun k => f (seq k)) atTop (𝓝 (f y)) := (hf y hy).tendsto.comp htend_seq
  have htg : Tendsto (fun k => g (seq k)) atTop (𝓝 (g y)) := (hg y hy).tendsto.comp htend_seq
  have hfg : (fun k => f (seq k)) =ᶠ[atTop] (fun k => g (seq k)) :=
    hev_ne.mono fun k ⟨h1, h2⟩ => heq (seq k) (hmem k) h1 h2
  exact tendsto_nhds_unique htf (htg.congr' hfg.symm)

/-- Independence of `localZ` on overlapping `SplitFrames` neighborhoods in the same component. -/
theorem localZ_indep (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (b : A) {K : ConnectedComponents Γ.N}
    {p₁ p₂ : Piece ℂ K} {a₁ a₂ : A} {U₁ U₂ : Set (Piece ℂ K)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₁c : U₁ ⊆ (chartAt ℂ p₁).source) (hU₂c : U₂ ⊆ (chartAt ℂ p₂).source)
    (e₁ e₂ : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU₁ : ∀ q ∈ U₁, q.val ∈ (B.S.chart a₁).source)
    (haU₂ : ∀ q ∈ U₂, q.val ∈ (B.S.chart a₂).source)
    (heS₁ : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e₁ q v) U₁)
    (heS₂ : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e₂ q v) U₂)
    (heJ₁ : ∀ q ∈ U₁, ∀ v, e₁ q (I • v) = (B.J.J a₁ (B.S.chart a₁ q.val)).mulVec (e₁ q v))
    (hτ₁ : ∀ q ∈ U₁, (q ≠ p₁ ∨ ∀ j, d K j p₁ = 0) → ∀ c, q.val ∈ (B.S.chart c).source → ∀ v,
      τ c q.val v = (B.T.trans a₁ c q.val).mulVec
        (e₁ q (fun j => (chartAt ℂ p₁ q - chartAt ℂ p₁ p₁) ^ (d K j p₁) * v j)))
    (hτ₂ : ∀ q ∈ U₂, (q ≠ p₂ ∨ ∀ j, d K j p₂ = 0) → ∀ c, q.val ∈ (B.S.chart c).source → ∀ v,
      τ c q.val v = (B.T.trans a₂ c q.val).mulVec
        (e₂ q (fun j => (chartAt ℂ p₂ q - chartAt ℂ p₂ p₂) ^ (d K j p₂) * v j)))
    {y : PlaneCoord} (hy₁ : y ∈ chartDomain B b U₁) (hy₂ : y ∈ chartDomain B b U₂) :
    localZ B b a₁ p₁ e₁ haU₁ hy₁ = localZ B b a₂ p₂ e₂ haU₂ hy₂ := by
  classical
  let W : Set PlaneCoord := chartDomain B b (U₁ ∩ U₂)
  have hW_open : IsOpen W := isOpen_chartDomain hHol b (hU₁.inter hU₂)
  have hyW : y ∈ W := by
    rcases hy₁.2 with ⟨q₁, hq₁U, hq₁v⟩
    rcases hy₂.2 with ⟨q₂, hq₂U, hq₂v⟩
    have hq12 : q₁ = q₂ := Subtype.ext (hq₁v.trans hq₂v.symm)
    exact ⟨hy₁.1, q₁, ⟨hq₁U, hq12 ▸ hq₂U⟩, hq₁v⟩
  have mem₁ : ∀ {z}, z ∈ W → z ∈ chartDomain B b U₁ := fun hz =>
    ⟨hz.1, let ⟨q, hq, hv⟩ := hz.2; ⟨q, hq.1, hv⟩⟩
  have mem₂ : ∀ {z}, z ∈ W → z ∈ chartDomain B b U₂ := fun hz =>
    ⟨hz.1, let ⟨q, hq, hv⟩ := hz.2; ⟨q, hq.2, hv⟩⟩
  let Z₁ : PlaneCoord → Matrix ι ι ℝ := fun z =>
    if hz : z ∈ chartDomain B b U₁ then localZ B b a₁ p₁ e₁ haU₁ hz else 0
  let Z₂ : PlaneCoord → Matrix ι ι ℝ := fun z =>
    if hz : z ∈ chartDomain B b U₂ then localZ B b a₂ p₂ e₂ haU₂ hz else 0
  have hZ₁_cont : ContinuousOn Z₁ W :=
    ((localZ_contDiffOn B hHol b a₁ hU₁ p₁ e₁ haU₁ heS₁ Z₁
      (fun z hz => dif_pos hz) 0).continuousOn).mono fun _ hz => mem₁ hz
  have hZ₂_cont : ContinuousOn Z₂ W :=
    ((localZ_contDiffOn B hHol b a₂ hU₂ p₂ e₂ haU₂ heS₂ Z₂
      (fun z hz => dif_pos hz) 0).continuousOn).mono fun _ hz => mem₂ hz
  let y₁ : PlaneCoord := B.S.chart b p₁.val
  let y₂ : PlaneCoord := B.S.chart b p₂.val
  suffices h : Z₁ y = Z₂ y by simpa [Z₁, Z₂, hy₁, hy₂] using h
  refine eqOn_of_eqOn_diff_pair hW_open y₁ y₂ hZ₁_cont hZ₂_cont (fun z hz hne₁ hne₂ => ?_) y hyW
  have hz₁ : z ∈ chartDomain B b U₁ := mem₁ hz
  have hz₂ : z ∈ chartDomain B b U₂ := mem₂ hz
  have hq₁ : chartToPiece B b p₁ z ∈ U₁ := chartToPiece_mem p₁ hz₁
  have hq₂ : chartToPiece B b p₂ z ∈ U₂ := chartToPiece_mem p₂ hz₂
  have hq_eq : ∀ z' ∈ W, chartToPiece B b p₁ z' = chartToPiece B b p₂ z' := fun z' hz' => by
    apply Subtype.ext
    rw [chartToPiece_val p₁ (mem₁ hz'), chartToPiece_val p₂ (mem₂ hz')]
  have hqp₁ : chartToPiece B b p₁ z ≠ p₁ := fun heq => by
    apply hne₁
    have hv := congrArg Subtype.val heq
    rw [chartToPiece_val p₁ hz₁] at hv
    simpa [y₁, (B.S.chart b).right_inv hz.1] using congrArg (B.S.chart b) hv
  have hqp₂ : chartToPiece B b p₂ z ≠ p₂ := fun heq => by
    apply hne₂
    have hv := congrArg Subtype.val heq
    rw [chartToPiece_val p₂ hz₂] at hv
    simpa [y₂, (B.S.chart b).right_inv hz.1] using congrArg (B.S.chart b) hv
  let w₁ : ℂ → ℂ := fun w => chartAt ℂ p₁ (chartToPiece B b p₁ (planeToComplex.symm w)) - chartAt ℂ p₁ p₁
  let w₂ : ℂ → ℂ := fun w => chartAt ℂ p₂ (chartToPiece B b p₂ (planeToComplex.symm w)) - chartAt ℂ p₂ p₂
  have hw₁_ne : w₁ (planeToComplex z) ≠ 0 := by
    intro h0; apply hqp₁
    exact (chartAt ℂ p₁).injOn (hU₁c hq₁) (mem_chart_source ℂ p₁)
      (by simpa [w₁, sub_eq_zero] using h0)
  have hw₂_ne : w₂ (planeToComplex z) ≠ 0 := by
    intro h0; apply hqp₂
    exact (chartAt ℂ p₂).injOn (hU₂c hq₂) (mem_chart_source ℂ p₂)
      (by simpa [w₂, sub_eq_zero] using h0)
  have hw₁_diff : DifferentiableAt ℂ w₁ (planeToComplex z) := by
    have hc := ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := p₁)).comp
      (chartToPiece_contMDiffOn_complex hHol b p₁) fun w hw => by
        have hdom : planeToComplex.symm w ∈ chartDomain B b U₁ := by
          rcases hw with ⟨z', hz', rfl⟩; simpa using hz'
        exact hU₁c (chartToPiece_mem p₁ hdom))
    have hopen1 : IsOpen (planeToComplex '' chartDomain B b U₁) :=
      planeToComplex.toHomeomorph.isOpenMap _ (isOpen_chartDomain hHol b hU₁)
    exact (((contMDiffOn_iff_contDiffOn.mp hc).contDiffAt
      (hopen1.mem_nhds ⟨z, hz₁, rfl⟩)).differentiableAt (by simp)).sub (differentiableAt_const _)
  have hw₂_diff : DifferentiableAt ℂ w₂ (planeToComplex z) := by
    have hc := ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := p₂)).comp
      (chartToPiece_contMDiffOn_complex hHol b p₂) fun w hw => by
        have hdom : planeToComplex.symm w ∈ chartDomain B b U₂ := by
          rcases hw with ⟨z', hz', rfl⟩; simpa using hz'
        exact hU₂c (chartToPiece_mem p₂ hdom))
    have hopen2 : IsOpen (planeToComplex '' chartDomain B b U₂) :=
      planeToComplex.toHomeomorph.isOpenMap _ (isOpen_chartDomain hHol b hU₂)
    exact (((contMDiffOn_iff_contDiffOn.mp hc).contDiffAt
      (hopen2.mem_nhds ⟨z, hz₂, rfl⟩)).differentiableAt (by simp)).sub (differentiableAt_const _)
  let gC : Fin n → ℂ → ℂ := fun j w => (w₁ w) ^ (d K j p₁) / (w₂ w) ^ (d K j p₂)
  let g : Fin n → PlaneCoord → ℂ := fun j z' => gC j (planeToComplex z')
  have hg_cr : ∀ j, DifferentiableAt ℝ (g j) z ∧
      fderiv ℝ (g j) z (planeDir 1) = I * fderiv ℝ (g j) z (planeDir 0) := fun j =>
    cauchyRiemann_of_differentiableAt_complex
      ((hw₁_diff.zpow (Or.inl hw₁_ne)).div (hw₂_diff.zpow (Or.inl hw₂_ne))
        (zpow_ne_zero _ hw₂_ne))
  have hrel : ∀ v, (fun z' => localFrame B b a₂ p₂ e₂ z' v) =ᶠ[𝓝 z]
      fun z' => localFrame B b a₁ p₁ e₁ z' (fun j => g j z' * v j) := by
    intro v
    have hV_open : IsOpen ((W \ {y₁}) \ {y₂}) :=
      (hW_open.sdiff isClosed_singleton).sdiff isClosed_singleton
    refine Filter.eventually_of_mem (hV_open.mem_nhds ⟨⟨hz, hne₁⟩, hne₂⟩)
      fun z' ⟨⟨hz'W, hz'ne₁⟩, hz'ne₂⟩ => ?_
    have hz'₁ : z' ∈ chartDomain B b U₁ := mem₁ hz'W
    have hz'₂ : z' ∈ chartDomain B b U₂ := mem₂ hz'W
    have hq'₁ := chartToPiece_mem p₁ hz'₁
    have hq'₂ := chartToPiece_mem p₂ hz'₂
    have hq'eq : chartToPiece B b p₁ z' = chartToPiece B b p₂ z' := hq_eq z' hz'W
    have hval' : (chartToPiece B b p₂ z').val = (B.S.chart b).symm z' := chartToPiece_val p₂ hz'₂
    have hzb' : (chartToPiece B b p₂ z').val ∈ (B.S.chart b).source :=
      hval' ▸ (B.S.chart b).map_target hz'W.1
    have hqp'₁ : chartToPiece B b p₁ z' ≠ p₁ := fun heq => by
      apply hz'ne₁
      have hv := congrArg Subtype.val heq
      rw [chartToPiece_val p₁ hz'₁] at hv
      simpa [y₁, (B.S.chart b).right_inv hz'W.1] using congrArg (B.S.chart b) hv
    have hqp'₂ : chartToPiece B b p₂ z' ≠ p₂ := fun heq => by
      apply hz'ne₂
      have hv := congrArg Subtype.val heq
      rw [hval'] at hv
      simpa [y₂, (B.S.chart b).right_inv hz'W.1] using congrArg (B.S.chart b) hv
    have hw₂'ne : w₂ (planeToComplex z') ≠ 0 := by
      intro h0; apply hqp'₂
      exact (chartAt ℂ p₂).injOn (hU₂c hq'₂) (mem_chart_source ℂ p₂)
        (by simpa [w₂, sub_eq_zero] using h0)
    let v' : Fin n → ℂ := fun j => ((w₂ (planeToComplex z')) ^ (d K j p₂))⁻¹ * v j
    have h1 := hτ₁ (chartToPiece B b p₁ z') hq'₁ (Or.inl hqp'₁) b (hq'eq ▸ hzb') v'
    have h2 := hτ₂ (chartToPiece B b p₂ z') hq'₂ (Or.inl hqp'₂) b hzb' v'
    rw [hq'eq] at h1
    have h12 := h2.symm.trans h1
    have harg₂ : (fun j => (chartAt ℂ p₂ (chartToPiece B b p₂ z') - chartAt ℂ p₂ p₂) ^ (d K j p₂) * v' j) = v := by
      ext j
      have hne0 : (w₂ (planeToComplex z')) ^ (d K j p₂) ≠ 0 := zpow_ne_zero _ hw₂'ne
      have hw₂_eq : w₂ (planeToComplex z') = chartAt ℂ p₂ (chartToPiece B b p₂ z') - chartAt ℂ p₂ p₂ := by
        simp [w₂]
      rw [← hw₂_eq]; simp only [v']; rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
    have harg₁ : (fun j => (chartAt ℂ p₁ (chartToPiece B b p₂ z') - chartAt ℂ p₁ p₁) ^ (d K j p₁) * v' j) =
        fun j => g j z' * v j := by
      ext j
      simp only [g, gC, v', w₁, w₂, ContinuousLinearEquiv.symm_apply_apply, hq'eq, div_eq_mul_inv, mul_assoc]
    rw [harg₂, harg₁, hval'] at h12
    change B.T.trans a₂ b ((B.S.chart b).symm z') *ᵥ e₂ (chartToPiece B b p₂ z') v =
      B.T.trans a₁ b ((B.S.chart b).symm z') *ᵥ e₁ (chartToPiece B b p₁ z') (fun j => g j z' * v j)
    rwa [hq'eq]
  simp only [Z₁, Z₂, dif_pos hz₁, dif_pos hz₂]
  have hmv : ∀ w : ι → ℝ,
      (localZ B b a₁ p₁ e₁ haU₁ hz₁).mulVec w = (localZ B b a₂ p₂ e₂ haU₂ hz₂).mulVec w := by
    intro w
    set E₂ := localFrameEquiv B b a₂ p₂ e₂ haU₂ hz₂
    set v := E₂.symm w
    have hw_eq : w = localFrame B b a₂ p₂ e₂ z v := (E₂.apply_symm_apply w).symm
    rw [hw_eq, localZ_mulVec B hHol b a₂ hU₂ p₂ e₂ haU₂ heS₂ hz₂ v]
    have hrel_z : localFrame B b a₂ p₂ e₂ z v = localFrame B b a₁ p₁ e₁ z (fun j => g j z * v j) :=
      (hrel v).self_of_nhds
    have hop_eq : (B.localOperator b).applySmooth (fun z' => localFrame B b a₂ p₂ e₂ z' v) z =
        (B.localOperator b).applySmooth (fun z' => localFrame B b a₁ p₁ e₁ z' (fun j => g j z' * v j)) z := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet,
        (hrel v).fderiv_eq, (hrel v).self_of_nhds]
    have hhol_eq := localOperator_applySmooth_holomorphic_mul B b hz.1
      (fun z' u => localFrame B b a₁ p₁ e₁ z' u)
      (fun z' c u₁ u₂ => ⟨by simp [localFrame, map_add, Matrix.mulVec_add],
        by simp [localFrame, _root_.map_smul, Matrix.mulVec_smul]⟩)
      (fun u => localFrame_J_linear B b a₁ p₁ e₁ haU₁ heJ₁ hz₁ u)
      (fun u => ((localFrame_contDiffOn B hHol b a₁ p₁ e₁ haU₁ heS₁ u 1).contDiffAt
        ((isOpen_chartDomain hHol b hU₁).mem_nhds hz₁)).differentiableAt le_rfl)
      g (fun j => (hg_cr j).1) (fun j => (hg_cr j).2) v
    rw [hop_eq, hhol_eq, hrel_z, localZ_mulVec B hHol b a₁ hU₁ p₁ e₁ haU₁ heS₁ hz₁]
  ext i j
  have := congrFun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

open Classical in
/-- The globally glued `(0,1)`-endomorphism tensor `splitZ` on each chart target. -/
def splitZ {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n) (hSF : SplitFrames Γ B d τ)
    (b : A) (y : PlaneCoord) : Matrix ι ι ℝ :=
  if hy : y ∈ (B.S.chart b).target then
    let K : ConnectedComponents Γ.N := ConnectedComponents.mk ((B.S.chart b).symm y)
    let p : Piece ℂ K := ⟨(B.S.chart b).symm y, rfl⟩
    let a := (hSF K p).choose
    let U := (hSF K p).choose_spec.choose
    let e := (hSF K p).choose_spec.choose_spec.choose
    let hspec := (hSF K p).choose_spec.choose_spec.choose_spec
    have hy_dom : y ∈ chartDomain B b U := ⟨hy, p, hspec.2.1, rfl⟩
    localZ B b a p e hspec.2.2.2.1 hy_dom
  else 0

/-- `splitZ` agrees with `localZ` on every `SplitFrames` neighborhood. -/
theorem splitZ_eq_localZ (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (b a : A) {K : ConnectedComponents Γ.N} {U : Set (Piece ℂ K)}
    (hU : IsOpen U) (p : Piece ℂ K) (hUc : U ⊆ (chartAt ℂ p).source)
    (e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (haU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (heS : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U)
    (heJ : ∀ q ∈ U, ∀ v, e q (I • v) = (B.J.J a (B.S.chart a q.val)).mulVec (e q v))
    (hτ : ∀ q ∈ U, (q ≠ p ∨ ∀ j, d K j p = 0) → ∀ c, q.val ∈ (B.S.chart c).source → ∀ v,
      τ c q.val v = (B.T.trans a c q.val).mulVec
        (e q (fun j => (chartAt ℂ p q - chartAt ℂ p p) ^ (d K j p) * v j)))
    {y : PlaneCoord} (hy : y ∈ chartDomain B b U) :
    splitZ B d τ hSF b y = localZ B b a p e haU hy := by
  have hyt : y ∈ (B.S.chart b).target := hy.1
  rcases hy.2 with ⟨q, _, hqv⟩
  dsimp only at hqv
  have hK : ConnectedComponents.mk ((B.S.chart b).symm y) = K := by rw [← hqv]; exact q.2
  unfold splitZ; rw [dif_pos hyt]
  subst hK
  set p₀ : Piece ℂ (ConnectedComponents.mk ((B.S.chart b).symm y)) := ⟨(B.S.chart b).symm y, rfl⟩
  set hspec := (hSF _ p₀).choose_spec.choose_spec.choose_spec
  exact localZ_indep B hHol b hspec.1 hU hspec.2.2.1 hUc _ e hspec.2.2.2.1 haU
    hspec.2.2.2.2.1 heS hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2 hτ ⟨hyt, p₀, hspec.2.1, rfl⟩ hy

/-- Smoothness of `splitZ` on every chart target. -/
theorem splitZ_smooth (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (m : ℕ) (b : A) :
    ContDiffOn ℝ m (fun y i j => splitZ B d τ hSF b y i j) (B.S.chart b).target := by
  intro y hy
  let K := ConnectedComponents.mk ((B.S.chart b).symm y)
  let p : Piece ℂ K := ⟨(B.S.chart b).symm y, rfl⟩
  rcases hSF K p with ⟨a, U, e, hU, hpU, hUc, haU, heS, heJ, _, hτ⟩
  have hy_dom : y ∈ chartDomain B b U := ⟨hy, p, hpU, rfl⟩
  have hcd := localZ_contDiffOn B hHol b a hU p e haU heS (splitZ B d τ hSF b)
    (fun z hz => splitZ_eq_localZ B hHol hSF b a hU p hUc e haU heS heJ hτ hz) m
  exact (hcd.contDiffAt ((isOpen_chartDomain hHol b hU).mem_nhds hy_dom)).contDiffWithinAt

/-- Tensor transformation law: `Z_b(φ_{ab}(y)) · T_{ab}(x) = F_{ab}(x) · Z_a(y)`. -/
theorem splitZ_transform (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    splitZ B d τ hSF b (B.S.change a b y) * B.T.trans a b ((B.S.chart a).symm y) =
      B.F.trans a b ((B.S.chart a).symm y) * splitZ B d τ hSF a y := by
  set x : Γ.N := (B.S.chart a).symm y
  let K := ConnectedComponents.mk x
  let p : Piece ℂ K := ⟨x, rfl⟩
  rcases hSF K p with ⟨c, U, e, hU, hpU, hUc, hcU, heS, heJ, _, hτ⟩
  have hya : y ∈ chartDomain B a U := ⟨hy.1, p, hpU, rfl⟩
  have hyb_t : B.S.change a b y ∈ (B.S.chart b).target := (B.S.chart b).map_source hy.2
  have hsymm_b : (B.S.chart b).symm (B.S.change a b y) = x := (B.S.chart b).left_inv hy.2
  have hyb : B.S.change a b y ∈ chartDomain B b U := ⟨hyb_t, p, hpU, hsymm_b.symm⟩
  have hZa := splitZ_eq_localZ B hHol hSF a c hU p hUc e hcU heS heJ hτ hya
  have hZb := splitZ_eq_localZ B hHol hSF b c hU p hUc e hcU heS heJ hτ hyb
  have hmv : ∀ w : ι → ℝ,
      (splitZ B d τ hSF b (B.S.change a b y) * B.T.trans a b x).mulVec w =
        (B.F.trans a b x * splitZ B d τ hSF a y).mulVec w := by
    intro w
    set Ea := localFrameEquiv B a c p e hcU hya
    set v := Ea.symm w
    have hw_eq : w = localFrame B a c p e y v := (Ea.apply_symm_apply w).symm
    have hda : DifferentiableAt ℝ (fun z => localFrame B a c p e z v) y :=
      ((localFrame_contDiffOn B hHol a c p e hcU heS v 1).contDiffAt
        ((isOpen_chartDomain hHol a hU).mem_nhds hya)).differentiableAt le_rfl
    have hdb : DifferentiableAt ℝ (fun z => localFrame B b c p e z v) (B.S.change a b y) :=
      ((localFrame_contDiffOn B hHol b c p e hcU heS v 1).contDiffAt
        ((isOpen_chartDomain hHol b hU).mem_nhds hyb)).differentiableAt le_rfl
    have hev : ∀ᶠ z in 𝓝 y, localFrame B b c p e (B.S.change a b z) v =
        (B.T.trans a b ((B.S.chart a).symm z)).mulVec (localFrame B a c p e z v) := by
      have hopen : IsOpen (B.S.overlap a b ∩ chartDomain B a U) :=
        (B.hasOpenOverlaps a b).inter (isOpen_chartDomain hHol a hU)
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hy, hya⟩) fun z ⟨hz_ov, hz_a⟩ => ?_
      have hzx_b : (B.S.chart b).symm (B.S.change a b z) = (B.S.chart a).symm z :=
        (B.S.chart b).left_inv hz_ov.2
      have hzx_a : (B.S.chart a).symm z ∈ (B.S.chart a).source := (B.S.chart a).map_target hz_ov.1
      have hzx_c : (B.S.chart a).symm z ∈ (B.S.chart c).source :=
        (chartToPiece_val p hz_a) ▸ hcU _ (chartToPiece_mem p hz_a)
      have hq_eq : chartToPiece B b p (B.S.change a b z) = chartToPiece B a p z := by
        apply Subtype.ext
        have hz_b : B.S.change a b z ∈ chartDomain B b U :=
          ⟨(B.S.chart b).map_source hz_ov.2, let ⟨q, hq, hv⟩ := hz_a.2; ⟨q, hq, hv.trans hzx_b.symm⟩⟩
        rw [chartToPiece_val p hz_b, chartToPiece_val p hz_a, hzx_b]
      simp only [localFrame, hzx_b, hq_eq, Matrix.mulVec_mulVec,
        B.T.trans_comp c a b _ hzx_c hzx_a hz_ov.2]
    have htr := localOperator_transform B hy (fun z => localFrame B a c p e z v)
      (fun z => localFrame B b c p e z v) hda hdb hev
    rw [hw_eq, ← Matrix.mulVec_mulVec, ← hev.self_of_nhds, hZb,
      localZ_mulVec B hHol b c hU p e hcU heS hyb v, htr, ← Matrix.mulVec_mulVec, hZa,
      localZ_mulVec B hHol a c hU p e hcU heS hya v, Matrix.mulVec_neg]
  ext i j
  have := congrFun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

end Gluing

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence
end
